import ShortestVectorLIP.WordRAM.SW19.CoIntStart

/-!
# [SW19, Lemma 8] on the word RAM: the resumption of CL_Int and its transitions (M9, W3)

The resumption `IntResumeW` of CL_Int and the transitions `intTrans C : ProcTrans 2 (intCo O)`. It
proves no numbered statement of [SW19] or of the paper.

## `IntResumeW`

From the frame `[2, 0, N]` of the state `N` (`IntStateAt`) and the answer `a` (`CoAnsAt`): the coset
node of `Λ = a.get (N + N)` (`AnsGetW`); the induced representative `Λ.1↓V` (`InduceVW`) and the
induced generators `Λ.2.map (·↓V)` (`InduceMapW`); the coset node of `Λ↓V = inducedV Λ`; the done
record `[1, →node]`. With `s = |Λ.2|`:
`time N s = AnsGetW.time (N + N) + InduceVW.time N + InduceMapW.time N s + 40`,
`alloc N s = AnsGetW.alloc (N + N) + InduceVW.alloc N + InduceMapW.alloc N s + 5`, charged
together (`cost`).

## Main results

* `IntResumeW.exec`: the resumption writes `GYieldAt` of `(intCo O).resume N a`;
* `intTrans C : ProcTrans 2 (intCo O)`, with `startTime = IntStartW.cost C N |D.2| |T.2|` and
  `resumeTime = IntResumeW.cost N |(a.get (N + N)).2|`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace IntResumeW

open IntW

variable {O : MembershipOracle}

section Program

variable (C : MembershipCode O)

/-- `AnsGetW` in its bank. -/
def getCode : Code .standard (7 + (20 + bkI C)) := AnsGetW.program.rename (gbank C)
/-- `InduceVW` in its bank. -/
def induceCode : Code .standard (7 + (20 + bkI C)) := InduceVW.program.rename (vbank C)
/-- `InduceMapW` in its bank. -/
def mapCode : Code .standard (7 + (20 + bkI C)) := InduceMapW.program.rename (mbank C)

/-- **The resumption of CL_Int.** -/
def resumeCode : Code .standard (7 + (20 + bkI C)) := ram[
  one ← #1; t ← coPa + one; t ← t + one; n ← *t; n2 ← n + n;
  gPa ← coPb; gNd ← n2; gFr ← coFr; ⟪getCode C⟫; lam ← gRes; coFr ← gFr;
  t ← lam + one; t ← *t; vQ ← t; vN ← n; vFr ← coFr; ⟪induceCode C⟫; rep ← vRes; coFr ← vFr;
  t ← lam + one; t ← t + one; t ← *t; mPx ← t; mN ← n; mFr ← coFr; ⟪mapCode C⟫; gens ← mRes;
  coFr ← mFr;
  nd ← coFr; *nd ← one; t ← nd + one; *t ← rep; t ← t + one; *t ← gens; t ← t + one;
  coRes ← t; *coRes ← one; t ← coRes + one; *t ← nd; t ← t + one; coFr ← t ]

end Program

/-! #### Costs -/

/-- The instruction bound of the resumption (`s` generators of the answer read at `N + N`). -/
def time (N s : ℕ) : ℕ :=
  AnsGetW.time (N + N) + InduceVW.time N + InduceMapW.time N s + 40

/-- The cells used by the resumption. -/
def alloc (N s : ℕ) : ℕ :=
  AnsGetW.alloc (N + N) + InduceVW.alloc N + InduceMapW.alloc N s + 5

/-- The bound charged to the resumption (time and cells). -/
def cost (N s : ℕ) : ℕ := time N s + alloc N s

theorem time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : time N s ≤ time N' s' := by
  unfold time
  have := AnsGetW.time_mono (Nat.add_le_add hN hN)
  have := InduceVW.time_mono hN
  have := InduceMapW.time_mono hN hs
  omega

theorem alloc_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : alloc N s ≤ alloc N' s' := by
  unfold alloc
  have := AnsGetW.alloc_mono (Nat.add_le_add hN hN)
  have := InduceVW.alloc_mono hN
  have := InduceMapW.alloc_mono hN hs
  omega

theorem cost_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : cost N s ≤ cost N' s' :=
  Nat.add_le_add (time_mono hN hs) (alloc_mono hN hs)

/-! #### The resumption -/

set_option maxHeartbeats 16000000 in
/-- **The resumption of CL_Int on the word RAM.** With the state `N` at `coPa` (`IntStateAt`) and
an answer `a` at `coPb` (`CoAnsAt`) below the frontier `f`, and `f + cost N |(a.get (N + N)).2|`
fitting a word, the program writes the done record of `⟨N, (a.get (N + N))↓V⟩` at the address in
`coRes`, within `cost N |(a.get (N + N)).2|` instructions, as a contract in the shape of
`ProcTrans`. -/
theorem exec (C : MembershipCode O) {w : ℕ} (_hw : 2 ≤ w) (x : Data (7 + (20 + bkI C)))
    {f N : ℕ} {a : Ans} (hf : x.regs coFr = f) (_hbeta : x.regs coBeta = radix w)
    (_hhalf : x.regs coHalf = w / 2) (hs : (intStateRep O).At w x.mem (x.regs coPa) N f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + cost N (a.get (N + N)).2.length)) :
    CitedRun w (resumeCode C) x coFr [coEnv, coBeta, coHalf] f
      (cost N (a.get (N + N)).2.length)
      fun y => GYieldAt coRep (intStateRep O) w y.mem (y.regs coRes) ((intCo O).resume N a)
        (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs coPa = p := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ p, x.regs coPb = p := ⟨_, rfl⟩
  have hs' : IntStateAt w x.mem P N f := by rw [← hP]; exact hs
  obtain ⟨hPf, -, -, hN⟩ := hs'
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, a.get (N + N) = Λ := ⟨_, rfl⟩
  rw [hΛdef] at hfit ⊢
  have hcost : cost N Λ.2.length = time N Λ.2.length + alloc N Λ.2.length := rfl
  have hal : alloc N Λ.2.length = AnsGetW.alloc (N + N) + InduceVW.alloc N +
      InduceMapW.alloc N Λ.2.length + 5 := rfl
  have htm : time N Λ.2.length = AnsGetW.time (N + N) + InduceVW.time N +
      InduceMapW.time N Λ.2.length + 40 := rfl
  have hGA : AnsGetW.alloc (N + N) = N + N + 5 := rfl
  have hVA : InduceVW.alloc N = N + 1 := rfl
  have hMA : InduceMapW.alloc N Λ.2.length = 1 + Λ.2.length + Λ.2.length * (N + 1) := rfl
  have f1 : Fits w 1 := hfit.of_le (by rw [hcost, hal]; omega)
  have fP : Fits w (P + 2) := hfit.of_le (by omega)
  have fNN : Fits w (N + N) := hfit.of_le (by rw [hcost, hal]; omega)
  obtain ⟨dg1, dg2, dg3⟩ := groles C
  obtain ⟨dv1, dv2, dv3⟩ := vroles C
  obtain ⟨dm1, dm2, dm3⟩ := mroles C
  unfold resumeCode
  -- the answer at the degree `N + N`
  wram_exec [hP, hN, hA, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁fr : z₁.regs gFr = f := by subst hz₁; wram_simp
  have z₁nd : z₁.regs gNd = N + N := by subst hz₁; wram_simp
  have z₁a : CoAnsAt w z₁.mem (z₁.regs gPa) a f := by
    rw [em₁, show z₁.regs gPa = A by subst hz₁; wram_simp, ← hA]; exact ha
  wram_call (AnsGetW.exec (z₁.comap (gbank C)) (M := N + N) (a := a) (f := f) z₁fr z₁nd z₁a
      (hfit.of_le (by rw [hcost, hal]; omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (20 + bkI C)), r.val < 27 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => abank_ne C _ j r hr
  obtain ⟨L, hL⟩ : ∃ p, u₁.regs gRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs gFr = p := ⟨_, rfl⟩
  have hΛ₁ : LCosetAt w u₁.mem L Λ F₁ := by rw [← hL, ← hF₁, ← hΛdef]; exact hout₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + AnsGetW.alloc (N + N) := by rw [← hF₁]; exact hhi₁
  have hLF := hΛ₁.1
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁n : u₁.regs n = N := by rw [k₁ n (by simp)]; subst hz₁; wram_simp
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs coBeta = x.regs coBeta := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp
  have u₁half : u₁.regs coHalf = x.regs coHalf := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  obtain ⟨R, hR⟩ : ∃ p, u₁.mem (L + 1) = p := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ p, u₁.mem (L + 2) = p := ⟨_, rfl⟩
  have hρ₁ : PermAt w u₁.mem R Λ.1 F₁ := by rw [← hR]; exact hΛ₁.rep
  have hS₁ : PermListAt w u₁.mem G Λ.2 F₁ := by rw [← hG]; exact hΛ₁.gens
  have fL : Fits w (L + 2) := hfit.of_le (by rw [hcost, hal]; omega)
  -- the induced representative
  wram_exec [hL, hF₁, u₁one, hR, u₁n]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  have z₂fr : z₂.regs vFr = F₁ := by subst hz₂; wram_simp
  have z₂n : z₂.regs vN = N := by subst hz₂; wram_simp
  have z₂q : PermAt w z₂.mem (z₂.regs vQ) Λ.1 F₁ := by
    rw [em₂, show z₂.regs vQ = R by subst hz₂; wram_simp]; exact hρ₁
  wram_call (InduceVW.exec (z₂.comap (vbank C)) (N := N) (σ := Λ.1) (f := F₁) z₂fr z₂n z₂q
      (hfit.of_le (by rw [hcost, hal]; omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨hres₂, hrep₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin (7 + (20 + bkI C)), r.val < 27 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun j => abank_ne C _ j r hr
  have hres₂' : u₂.regs vRes = F₁ := hres₂
  have hfr₂' : u₂.regs vFr = F₁ + (N + 1) := by rw [← hVA]; exact hfr₂
  have hrep₂' : PermAt w u₂.mem F₁ (CLInt.induceV Λ.1) (F₁ + (N + 1)) := by
    rw [← hfr₂']; exact hrep₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂n : u₂.regs n = N := by rw [k₂ n (by simp)]; subst hz₂; wram_simp [u₁n]
  have u₂one : u₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hz₂; wram_simp [u₁one]
  have u₂lam : u₂.regs lam = L := by rw [k₂ lam (by simp)]; subst hz₂; wram_simp
  have u₂beta : u₂.regs coBeta = x.regs coBeta := by
    rw [k₂ coBeta (by simp)]; subst hz₂; wram_simp [u₁beta]
  have u₂half : u₂.regs coHalf = x.regs coHalf := by
    rw [k₂ coHalf (by simp)]; subst hz₂; wram_simp [u₁half]
  have u₂env : u₂.regs coEnv = x.regs coEnv := by
    rw [k₂ coEnv (by simp)]; subst hz₂; wram_simp [u₁env]
  have hG₂ : u₂.mem (L + 2) = G := by rw [u₂low _ (by omega), hG]
  have hS₂ : PermListAt w u₂.mem G Λ.2 (F₁ + (N + 1)) :=
    (hS₁.mono_mem u₂low).mono (by omega)
  -- the induced generators
  wram_exec [hres₂', hfr₂', u₂lam, u₂one, hG₂, u₂n]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  have z₃fr : z₃.regs mFr = F₁ + (N + 1) := by subst hz₃; wram_simp
  have z₃n : z₃.regs mN = N := by subst hz₃; wram_simp
  have z₃x : PermListAt w z₃.mem (z₃.regs mPx) Λ.2 (F₁ + (N + 1)) := by
    rw [em₃, show z₃.regs mPx = G by subst hz₃; wram_simp]; exact hS₂
  wram_call (InduceMapW.exec (z₃.comap (mbank C)) (N := N) (X := Λ.2) (f := F₁ + (N + 1))
      z₃fr z₃n z₃x (hfit.of_le (by rw [hcost, hal]; omega)))
    renamed (abank_injective C _) with u₃ ⟨⟨hres₃, hgens₃, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ r : Fin (7 + (20 + bkI C)), r.val < 27 → u₃.regs r = z₃.regs r :=
    fun r hr => hframe₃ r fun j => abank_ne C _ j r hr
  obtain ⟨F₃, hF₃⟩ : ∃ p, u₃.regs mFr = p := ⟨_, rfl⟩
  have hres₃' : u₃.regs mRes = F₁ + (N + 1) := hres₃
  have hfr₃' : F₃ = F₁ + (N + 1) + InduceMapW.alloc N Λ.2.length := by rw [← hF₃]; exact hfr₃
  have hgens₃' : PermListAt w u₃.mem (F₁ + (N + 1)) (Λ.2.map CLInt.induceV) F₃ := by
    rw [← hF₃]; exact hgens₃
  have u₃low : ∀ c < F₁ + (N + 1), u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃one : u₃.regs one = 1 := by rw [k₃ one (by simp)]; subst hz₃; wram_simp [u₂one]
  have u₃rep : u₃.regs rep = F₁ := by rw [k₃ rep (by simp)]; subst hz₃; wram_simp
  have u₃beta : u₃.regs coBeta = x.regs coBeta := by
    rw [k₃ coBeta (by simp)]; subst hz₃; wram_simp [u₂beta]
  have u₃half : u₃.regs coHalf = x.regs coHalf := by
    rw [k₃ coHalf (by simp)]; subst hz₃; wram_simp [u₂half]
  have u₃env : u₃.regs coEnv = x.regs coEnv := by
    rw [k₃ coEnv (by simp)]; subst hz₃; wram_simp [u₂env]
  have hrep₃ : PermAt w u₃.mem F₁ (CLInt.induceV Λ.1) F₃ :=
    (hrep₂'.mono_mem u₃low).mono (by omega)
  have hlow : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), u₂low c (by omega), u₁low c hc]
  have fE : Fits w (F₃ + 5) := hfit.of_le (by rw [hcost, hal]; omega)
  -- the coset node and the done record
  wram_exec [hres₃', hF₃, u₃one, u₃rep]
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hcost, hal]; omega,
    fun c hc => by wram_simp; exact hlow c hc, ?_⟩
  · show GYieldAt coRep (intStateRep O) w _ _ (.done ⟨N, CLInt.inducedV (a.get (N + N))⟩) _
    rw [hΛdef]
    refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ (CLInt.inducedV Λ) _
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show PermAt w _ _ (CLInt.induceV Λ.1) _
      wram_simp
      exact (hrep₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · show PermListAt w _ _ (Λ.2.map CLInt.induceV) _
      wram_simp
      exact (hgens₃'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · wram_simp [u₃env]
    · wram_simp [u₃beta]
    · wram_simp [u₃half]

end IntResumeW

/-! ### The transitions of CL_Int -/

/-- **The transitions of CL_Int** (procedure `2`), for the oracle `O` of the membership code `C`:
the start transition `IntStartW` and the resumption `IntResumeW`, on the states `[2, 0, N]`. -/
def intTrans {O : MembershipOracle} (C : MembershipCode O) : ProcTrans 2 (intCo O) where
  StateAt := intStateRep O
  state_tag := fun h => intStateRep_tag h
  rk := 20 + IntW.bkI C
  startCode := IntStartW.startCode C
  resumeCode := IntResumeW.resumeCode C
  startTime := fun _ q => match q with
    | .int N T D => IntStartW.cost C N D.2.length T.2.length
    | _ => 0
  resumeTime := fun _ (N : ℕ) a => IntResumeW.cost N (a.get (N + N)).2.length
  exec_start := fun {w} x {f} {q} hq hw hbeta hhalf hf hreq hfit => by
    cases q with
    | int N T D => exact IntStartW.exec C hw x hf hbeta hhalf hreq hfit
    | point N v D => simp [Req.rank] at hq
    | diag n A D => simp [Req.rank] at hq
    | hyper N x D => simp [Req.rank] at hq
    | set N x D => simp [Req.rank] at hq
    | obj N X D => simp [Req.rank] at hq
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf hs ha hfit =>
    IntResumeW.exec C hw x hf hbeta hhalf hs ha hfit

/-- **One fixed program**: the codes and the register count of CL_Int depend only on the
membership code `C` (no instance data). -/
theorem intTrans_codeData {O : MembershipOracle} (C : MembershipCode O) :
    (intTrans C).rk = 20 + IntW.bkI C ∧ (intTrans C).startCode = IntStartW.startCode C ∧
      (intTrans C).resumeCode = IntResumeW.resumeCode C :=
  ⟨rfl, rfl, rfl⟩

/-- The start time of CL_Int on its requests. -/
theorem intTrans_startTime {O : MembershipOracle} (C : MembershipCode O) (w N : ℕ)
    (T D : LCoset N) :
    (intTrans C).startTime w (.int N T D) = IntStartW.cost C N D.2.length T.2.length :=
  rfl

/-- The resumption time of CL_Int. -/
theorem intTrans_resumeTime {O : MembershipOracle} (C : MembershipCode O) (w N : ℕ) (a : Ans) :
    (intTrans C).resumeTime w N a = IntResumeW.cost N (a.get (N + N)).2.length :=
  rfl

end ShortestVectorLIP.WordRAM.SW19W
