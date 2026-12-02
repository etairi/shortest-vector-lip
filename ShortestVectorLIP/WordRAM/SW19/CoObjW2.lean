import ShortestVectorLIP.WordRAM.SW19.CoObjW

/-!
# [SW19, Theorem 17] on the word RAM: the simple resumptions of CL_Object (M9, W6)

The register bank of the resumption of CL_Object and its two simple parts: `ObjFinalW` (the state
`final N`: the answer read at `N` is returned) and `ObjIterW` (the states `iterInt N rest`,
`iterSet N rest`: the answer read at `N` is the allowed coset of the next instance of the iterated
instance, or the result). It proves no numbered statement of [SW19] or of the paper.

Registers `Fin (7 + (24 + bkO sf))`: the seven roles, the registers of `ObjW`, and one shared bank
`31 + j` (`obank`) for `AnsGetW` and the set-final program `sf.code` (`bkO sf = 34 + sf.rk`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

namespace ObjW

variable {O : MembershipOracle}

/-- The registers of the shared bank. -/
abbrev bkO (sf : ObjSetFin O) : ℕ := 34 + sf.rk

/-- The shared bank: register `j` of a routine with at most `bkO sf` registers is register
`31 + j`. -/
def obank (sf : ObjSetFin O) {kk : ℕ} (hk : kk ≤ bkO sf) (j : Fin kk) :
    Fin (7 + (24 + bkO sf)) :=
  ⟨31 + j.val, by have := j.2; omega⟩

theorem obank_injective (sf : ObjSetFin O) {kk : ℕ} (hk : kk ≤ bkO sf) :
    (obank sf hk).Injective := by
  intro a c e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

theorem obank_ne (sf : ObjSetFin O) {kk : ℕ} (hk : kk ≤ bkO sf) (j : Fin kk)
    (r : Fin (7 + (24 + bkO sf))) (hr : r.val < 31) : obank sf hk j ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

theorem le_get (sf : ObjSetFin O) : 28 ≤ bkO sf := by unfold bkO; omega
theorem le_fin (sf : ObjSetFin O) : 6 + sf.rk ≤ bkO sf := by unfold bkO; omega

/-- `AnsGetW` in the shared bank. -/
abbrev gbank (sf : ObjSetFin O) : Fin 28 → Fin (7 + (24 + bkO sf)) := obank sf (le_get sf)
/-- The set-final program in the shared bank. -/
abbrev sbank (sf : ObjSetFin O) : Fin (6 + sf.rk) → Fin (7 + (24 + bkO sf)) :=
  obank sf (le_fin sf)

section Roles

variable {sf : ObjSetFin O}

/-- Bank register `AnsGetW.pa`. -/
abbrev gPa : Fin (7 + (24 + bkO sf)) := gbank sf AnsGetW.pa
/-- Bank register `AnsGetW.nd`. -/
abbrev gNd : Fin (7 + (24 + bkO sf)) := gbank sf AnsGetW.nd
/-- Bank register `AnsGetW.frontier`. -/
abbrev gFr : Fin (7 + (24 + bkO sf)) := gbank sf AnsGetW.frontier
/-- Bank register `AnsGetW.res`. -/
abbrev gRes : Fin (7 + (24 + bkO sf)) := gbank sf AnsGetW.res
/-- Bank register `sfQ`. -/
abbrev sQ : Fin (7 + (24 + bkO sf)) := sbank sf sfQ
/-- Bank register `sfArr`. -/
abbrev sArr : Fin (7 + (24 + bkO sf)) := sbank sf sfArr
/-- Bank register `sfBeta`. -/
abbrev sBeta : Fin (7 + (24 + bkO sf)) := sbank sf sfBeta
/-- Bank register `sfHalf`. -/
abbrev sHalf : Fin (7 + (24 + bkO sf)) := sbank sf sfHalf
/-- Bank register `sfFr`. -/
abbrev sFr : Fin (7 + (24 + bkO sf)) := sbank sf sfFr
/-- Bank register `sfRes`. -/
abbrev sRes : Fin (7 + (24 + bkO sf)) := sbank sf sfRes

/-- The bank registers of `AnsGetW` are distinct (they are read after later writes). -/
theorem groles : (gPa : Fin (7 + (24 + bkO sf))) ≠ gNd ∧ (gPa : Fin (7 + (24 + bkO sf))) ≠ gFr ∧
    (gNd : Fin (7 + (24 + bkO sf))) ≠ gFr ∧ (gRes : Fin (7 + (24 + bkO sf))) ≠ gFr := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [obank] at this

/-- The bank registers of the set-final program are distinct. -/
theorem sroles : (sQ : Fin (7 + (24 + bkO sf))) ≠ sArr ∧ (sQ : Fin (7 + (24 + bkO sf))) ≠ sBeta ∧
    (sQ : Fin (7 + (24 + bkO sf))) ≠ sHalf ∧ (sQ : Fin (7 + (24 + bkO sf))) ≠ sFr ∧
    (sArr : Fin (7 + (24 + bkO sf))) ≠ sBeta ∧ (sArr : Fin (7 + (24 + bkO sf))) ≠ sHalf ∧
    (sArr : Fin (7 + (24 + bkO sf))) ≠ sFr ∧ (sBeta : Fin (7 + (24 + bkO sf))) ≠ sHalf ∧
    (sBeta : Fin (7 + (24 + bkO sf))) ≠ sFr ∧ (sHalf : Fin (7 + (24 + bkO sf))) ≠ sFr ∧
    (sRes : Fin (7 + (24 + bkO sf))) ≠ sFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [obank] at this

end Roles

/-- The cost (instructions and cells) of reading an answer at `N`. -/
def getCost (N : ℕ) : ℕ := AnsGetW.time N + AnsGetW.alloc N

theorem getCost_alloc (N : ℕ) : AnsGetW.alloc N = N + 5 := rfl

end ObjW

/-! ### The state `final N` -/

namespace ObjFinalW

open ObjW

variable {O : MembershipOracle} (sf : ObjSetFin O)

/-- `AnsGetW` in its bank. -/
def getCode : Code .standard (7 + (24 + bkO sf)) := AnsGetW.program.rename (gbank sf)

/-- **The resumption of `final N`** (`N` in `v`): the answer read at `N`, returned. -/
def code : Code .standard (7 + (24 + bkO sf)) := ram[
  gPa ← coPb; gNd ← v; gFr ← coFr; ⟪getCode sf⟫; lam ← gRes; coFr ← gFr;
  coRes ← coFr; *coRes ← one; t ← coRes + one; *t ← lam; coFr ← t + one ]

/-- The bound on its instructions and cells. -/
def time (N : ℕ) : ℕ := getCost N + 20

set_option maxHeartbeats 4000000 in
/-- **The resumption of `final N` on the word RAM**: the done record of `⟨N, a.get N⟩`. -/
theorem exec {w : ℕ} (x : Data (7 + (24 + bkO sf))) {f N : ℕ} {a : Ans} (hf : x.regs coFr = f)
    (hv : x.regs v = N) (hone : x.regs one = 1) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + time N)) :
    ∃ y, ExecWithin w (code sf) x y (time N) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes) (.done ⟨N, a.get N⟩) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + time N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨A, hA⟩ : ∃ p, x.regs coPb = p := ⟨_, rfl⟩
  have ht : time N = AnsGetW.time N + (N + 5) + 20 := rfl
  rw [ht] at hfit ⊢
  obtain ⟨dg1, dg2, dg3, dg4⟩ := groles (sf := sf)
  unfold code
  wram_exec [hA, hv, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁fr : z₁.regs gFr = f := by subst hz₁; wram_simp
  have z₁nd : z₁.regs gNd = N := by subst hz₁; wram_simp
  have z₁a : CoAnsAt w z₁.mem (z₁.regs gPa) a f := by
    rw [em₁, show z₁.regs gPa = A by subst hz₁; wram_simp, ← hA]; exact ha
  wram_call (AnsGetW.exec (z₁.comap (gbank sf)) (M := N) (a := a) (f := f) z₁fr z₁nd z₁a
      (hfit.of_le (by rw [getCost_alloc]; omega)))
    renamed (obank_injective sf _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (24 + bkO sf)), r.val < 31 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => obank_ne sf _ j r hr
  obtain ⟨L, hL⟩ : ∃ p, u₁.regs gRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs gFr = p := ⟨_, rfl⟩
  have hΛ₁ : LCosetAt w u₁.mem L (a.get N) F₁ := by rw [← hL, ← hF₁]; exact hout₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + (N + 5) := by rw [← hF₁, ← getCost_alloc]; exact hhi₁
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp [hone]
  have u₁beta : u₁.regs coBeta = x.regs coBeta := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp
  have u₁half : u₁.regs coHalf = x.regs coHalf := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  have hlow : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have fE : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hL, hF₁, u₁one]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact hlow c hc,
    by wram_simp [u₁env], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
  refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
  show LCosetAt w _ _ (a.get N) _
  wram_simp
  exact (hΛ₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)

end ObjFinalW

/-! ### The states of the iterated instances -/

namespace ObjIterW

open ObjW

variable {O : MembershipOracle} (sf : ObjSetFin O)

/-- `AnsGetW` in its bank. -/
def getCode : Code .standard (7 + (24 + bkO sf)) := AnsGetW.program.rename (gbank sf)

/-- **The resumption of `iterInt N rest` and `iterSet N rest`** (`N` in `v`, the kind in `kd`, the
tag of the requests in `rtg`): the answer read at `N`; the next instance `xs[j]` with it as allowed
coset and the frame `[5, kd, N, →xs, j + 1]`, or the answer returned. -/
def code : Code .standard (7 + (24 + bkO sf)) := ram[
  n ← v; t ← coPa + three; arr ← *t; t ← t + one; ix ← *t;
  gPa ← coPb; gNd ← n; gFr ← coFr; ⟪getCode sf⟫; lam ← gRes; coFr ← gFr;
  len ← *arr;
  if ix = len then [ coRes ← coFr; *coRes ← one; t ← coRes + one; *t ← lam; coFr ← t + one ]
  else [ t ← arr + one; t ← t + ix; v ← *t;
    rq ← coFr; *rq ← rtg; t ← rq + one; *t ← n; t ← t + one; *t ← v; t ← t + one; *t ← lam;
    fr ← t + one; *fr ← five; t ← fr + one; *t ← kd; t ← t + one; *t ← n; t ← t + one; *t ← arr;
    t ← t + one; u ← ix + one; *t ← u;
    coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
    coFr ← t + one ] ]

/-- The bound on its instructions and cells. -/
def time (N : ℕ) : ℕ := getCost N + 45

set_option maxHeartbeats 8000000 in
/-- **The resumption of `iterInt N rest` on the word RAM**: the outcome record of
`objIntIter N rest (a.get N)`. -/
theorem exec_int {w : ℕ} (x : Data (7 + (24 + bkO sf))) {f N P : ℕ} {rest : List (LCoset N)}
    {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hv : x.regs v = N)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hthree : x.regs three = 3)
    (hfive : x.regs five = 5) (hkd : x.regs kd = 2) (hrtg : x.regs rtg = 2)
    (hs : ObjStateAt w x.mem P (.iterInt N rest) f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + time N)) :
    ∃ y, ExecWithin w (code sf) x y (time N) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes) (objIntIter N rest (a.get N))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + time N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨A, hA⟩ : ∃ p, x.regs coPb = p := ⟨_, rfl⟩
  obtain ⟨hPf, -, -, -, xs, hxs, hjle, hrest⟩ := hs
  obtain ⟨AR, hAR⟩ : ∃ p, x.mem (P + 3) = p := ⟨_, rfl⟩
  obtain ⟨j, hJ⟩ : ∃ p, x.mem (P + 3 + 1) = p := ⟨_, rfl⟩
  rw [hAR] at hxs
  rw [show P + 4 = P + 3 + 1 by omega, hJ] at hjle hrest
  have ht : time N = AnsGetW.time N + (N + 5) + 45 := rfl
  rw [ht] at hfit ⊢
  obtain ⟨dg1, dg2, dg3, dg4⟩ := groles (sf := sf)
  have fP : Fits w (P + 3 + 1) := hfit.of_le (by omega)
  have fP3 : Fits w (P + 3) := hfit.of_le (by omega)
  unfold code
  wram_exec [hA, hv, hf, hP, hthree, hone, hAR, hJ]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁fr : z₁.regs gFr = f := by subst hz₁; wram_simp
  have z₁nd : z₁.regs gNd = N := by subst hz₁; wram_simp
  have z₁a : CoAnsAt w z₁.mem (z₁.regs gPa) a f := by
    rw [em₁, show z₁.regs gPa = A by subst hz₁; wram_simp, ← hA]; exact ha
  wram_call (AnsGetW.exec (z₁.comap (gbank sf)) (M := N) (a := a) (f := f) z₁fr z₁nd z₁a
      (hfit.of_le (by rw [getCost_alloc]; omega)))
    renamed (obank_injective sf _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (24 + bkO sf)), r.val < 31 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => obank_ne sf _ j r hr
  obtain ⟨L, hL⟩ : ∃ p, u₁.regs gRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs gFr = p := ⟨_, rfl⟩
  have hΛ₁ : LCosetAt w u₁.mem L (a.get N) F₁ := by rw [← hL, ← hF₁]; exact hout₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + (N + 5) := by rw [← hF₁, ← getCost_alloc]; exact hhi₁
  have hlow : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp [hone]
  have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁five : u₁.regs five = 5 := by rw [k₁ five (by simp)]; subst hz₁; wram_simp [hfive]
  have u₁kd : u₁.regs kd = 2 := by rw [k₁ kd (by simp)]; subst hz₁; wram_simp [hkd]
  have u₁rtg : u₁.regs rtg = 2 := by rw [k₁ rtg (by simp)]; subst hz₁; wram_simp [hrtg]
  have u₁n : u₁.regs n = N := by rw [k₁ n (by simp)]; subst hz₁; wram_simp
  have u₁arr : u₁.regs arr = AR := by rw [k₁ arr (by simp)]; subst hz₁; wram_simp
  have u₁ix : u₁.regs ix = j := by rw [k₁ ix (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs coBeta = x.regs coBeta := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp
  have u₁half : u₁.regs coHalf = x.regs coHalf := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  have hxs₁ : LCosetListAt w u₁.mem AR xs f := hxs.mono_mem hlow
  have hlen : u₁.mem AR = xs.length := hxs₁.2.1
  have hARf : AR + 1 + xs.length ≤ f := hxs₁.1
  by_cases hj : j = xs.length
  · have e : rest = [] := by rw [hrest, hj, List.drop_length]
    subst e
    have fE : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hL, hF₁, u₁one, u₁arr, u₁ix, hlen, hj]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hlow c hc,
      by wram_simp [u₁env], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ (a.get N) _
    wram_simp
    exact (hΛ₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · have hjlt : j < xs.length := by omega
    have e : rest = xs[j] :: xs.drop (j + 1) := by rw [hrest, List.drop_eq_getElem_cons hjlt]
    subst e
    obtain ⟨IT, hIT⟩ : ∃ p, u₁.mem (AR + 1 + j) = p := ⟨_, rfl⟩
    have hit : LCosetAt w u₁.mem IT xs[j] f := by
      have := hxs₁.2.2 j hjlt
      rwa [hIT] at this
    have fA : Fits w (AR + 1 + j) := hfit.of_le (by omega)
    have fA1 : Fits w (AR + 1) := hfit.of_le (by omega)
    have fj : Fits w (j + 1) := hfit.of_le (by omega)
    have fE : ∀ i ≤ 14, Fits w (F₁ + i) := fun i hi => hfit.of_le (by omega)
    have g₁ : Fits w (F₁ + 1) := fE 1 (by omega)
    have g₂ : Fits w (F₁ + 1 + 1) := fE 2 (by omega)
    have g₃ : Fits w (F₁ + 1 + 1 + 1) := fE 3 (by omega)
    have g₄ : Fits w (F₁ + 1 + 1 + 1 + 1) := fE 4 (by omega)
    have g₅ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1) := fE 5 (by omega)
    have g₆ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1) := fE 6 (by omega)
    have g₇ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 7 (by omega)
    have g₈ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 8 (by omega)
    have g₉ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 9 (by omega)
    have g₁₀ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 10 (by omega)
    have g₁₁ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 11 (by omega)
    have g₁₂ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 12 (by omega)
    have g₁₃ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
      fE 13 (by omega)
    wram_exec [hL, hF₁, u₁one, u₁zero, u₁five, u₁kd, u₁rtg, u₁n, u₁arr, u₁ix, hlen, hj, hIT]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hlow c hc,
      by wram_simp [u₁env], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show CoReqAt w _ _ (.int N xs[j] (a.get N)) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show CoReqField w _ _ (.int N xs[j] (a.get N)) _
        wram_simp
        exact ((show CoReqField w u₁.mem IT (.int N xs[j] (a.get N)) f from hit).mono_mem
          fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ (a.get N) _
        wram_simp
        exact (hΛ₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · show ObjStateAt w _ _ (.iterInt N (xs.drop (j + 1))) _
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, xs, ?_, ?_, ?_⟩
      · wram_simp
        exact ((hxs₁.mono_mem fun c hc => by sw19co_upd).mono (by omega))
      · wram_simp
        omega
      · wram_simp

set_option maxHeartbeats 8000000 in
/-- **The resumption of `iterSet N rest` on the word RAM**: the outcome record of
`objSetIter N rest (a.get N)`. -/
theorem exec_set {w : ℕ} (x : Data (7 + (24 + bkO sf))) {f N P : ℕ} {rest : List (SetInst N)}
    {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hv : x.regs v = N)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hthree : x.regs three = 3)
    (hfive : x.regs five = 5) (hkd : x.regs kd = 3) (hrtg : x.regs rtg = 4)
    (hs : ObjStateAt w x.mem P (.iterSet N rest) f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + time N)) :
    ∃ y, ExecWithin w (code sf) x y (time N) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes) (objSetIter N rest (a.get N))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + time N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨A, hA⟩ : ∃ p, x.regs coPb = p := ⟨_, rfl⟩
  obtain ⟨hPf, -, -, -, xs, hxs, hjle, hrest⟩ := hs
  obtain ⟨AR, hAR⟩ : ∃ p, x.mem (P + 3) = p := ⟨_, rfl⟩
  obtain ⟨j, hJ⟩ : ∃ p, x.mem (P + 3 + 1) = p := ⟨_, rfl⟩
  rw [hAR] at hxs
  rw [show P + 4 = P + 3 + 1 by omega, hJ] at hjle hrest
  have ht : time N = AnsGetW.time N + (N + 5) + 45 := rfl
  rw [ht] at hfit ⊢
  obtain ⟨dg1, dg2, dg3, dg4⟩ := groles (sf := sf)
  have fP : Fits w (P + 3 + 1) := hfit.of_le (by omega)
  have fP3 : Fits w (P + 3) := hfit.of_le (by omega)
  unfold code
  wram_exec [hA, hv, hf, hP, hthree, hone, hAR, hJ]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁fr : z₁.regs gFr = f := by subst hz₁; wram_simp
  have z₁nd : z₁.regs gNd = N := by subst hz₁; wram_simp
  have z₁a : CoAnsAt w z₁.mem (z₁.regs gPa) a f := by
    rw [em₁, show z₁.regs gPa = A by subst hz₁; wram_simp, ← hA]; exact ha
  wram_call (AnsGetW.exec (z₁.comap (gbank sf)) (M := N) (a := a) (f := f) z₁fr z₁nd z₁a
      (hfit.of_le (by rw [getCost_alloc]; omega)))
    renamed (obank_injective sf _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (24 + bkO sf)), r.val < 31 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => obank_ne sf _ j r hr
  obtain ⟨L, hL⟩ : ∃ p, u₁.regs gRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs gFr = p := ⟨_, rfl⟩
  have hΛ₁ : LCosetAt w u₁.mem L (a.get N) F₁ := by rw [← hL, ← hF₁]; exact hout₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + (N + 5) := by rw [← hF₁, ← getCost_alloc]; exact hhi₁
  have hlow : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp [hone]
  have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁five : u₁.regs five = 5 := by rw [k₁ five (by simp)]; subst hz₁; wram_simp [hfive]
  have u₁kd : u₁.regs kd = 3 := by rw [k₁ kd (by simp)]; subst hz₁; wram_simp [hkd]
  have u₁rtg : u₁.regs rtg = 4 := by rw [k₁ rtg (by simp)]; subst hz₁; wram_simp [hrtg]
  have u₁n : u₁.regs n = N := by rw [k₁ n (by simp)]; subst hz₁; wram_simp
  have u₁arr : u₁.regs arr = AR := by rw [k₁ arr (by simp)]; subst hz₁; wram_simp
  have u₁ix : u₁.regs ix = j := by rw [k₁ ix (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs coBeta = x.regs coBeta := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp
  have u₁half : u₁.regs coHalf = x.regs coHalf := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  have hxs₁ : ObjInstListAt w u₁.mem AR xs f := hxs.mono_mem hlow
  have hlen : u₁.mem AR = xs.length := hxs₁.2.1
  have hARf : AR + 1 + xs.length ≤ f := hxs₁.1
  by_cases hj : j = xs.length
  · have e : rest = [] := by rw [hrest, hj, List.drop_length]
    subst e
    have fE : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hL, hF₁, u₁one, u₁arr, u₁ix, hlen, hj]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hlow c hc,
      by wram_simp [u₁env], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ (a.get N) _
    wram_simp
    exact (hΛ₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · have hjlt : j < xs.length := by omega
    have e : rest = xs[j] :: xs.drop (j + 1) := by rw [hrest, List.drop_eq_getElem_cons hjlt]
    subst e
    obtain ⟨IT, hIT⟩ : ∃ p, u₁.mem (AR + 1 + j) = p := ⟨_, rfl⟩
    have hit : SetInstAt w u₁.mem IT xs[j] f := by
      have := hxs₁.2.2 j hjlt
      rwa [hIT] at this
    have fA : Fits w (AR + 1 + j) := hfit.of_le (by omega)
    have fA1 : Fits w (AR + 1) := hfit.of_le (by omega)
    have fj : Fits w (j + 1) := hfit.of_le (by omega)
    have fE : ∀ i ≤ 14, Fits w (F₁ + i) := fun i hi => hfit.of_le (by omega)
    have g₁ : Fits w (F₁ + 1) := fE 1 (by omega)
    have g₂ : Fits w (F₁ + 1 + 1) := fE 2 (by omega)
    have g₃ : Fits w (F₁ + 1 + 1 + 1) := fE 3 (by omega)
    have g₄ : Fits w (F₁ + 1 + 1 + 1 + 1) := fE 4 (by omega)
    have g₅ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1) := fE 5 (by omega)
    have g₆ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1) := fE 6 (by omega)
    have g₇ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 7 (by omega)
    have g₈ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 8 (by omega)
    have g₉ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 9 (by omega)
    have g₁₀ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 10 (by omega)
    have g₁₁ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 11 (by omega)
    have g₁₂ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fE 12 (by omega)
    have g₁₃ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
      fE 13 (by omega)
    wram_exec [hL, hF₁, u₁one, u₁zero, u₁five, u₁kd, u₁rtg, u₁n, u₁arr, u₁ix, hlen, hj, hIT]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hlow c hc,
      by wram_simp [u₁env], by wram_simp [u₁beta], by wram_simp [u₁half]⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show CoReqAt w _ _ (.set N xs[j] (a.get N)) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show CoReqField w _ _ (.set N xs[j] (a.get N)) _
        wram_simp
        exact ((show CoReqField w u₁.mem IT (.set N xs[j] (a.get N)) f from hit).mono_mem
          fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ (a.get N) _
        wram_simp
        exact (hΛ₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · show ObjStateAt w _ _ (.iterSet N (xs.drop (j + 1))) _
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, xs, ?_, ?_, ?_⟩
      · wram_simp
        exact ((hxs₁.mono_mem fun c hc => by sw19co_upd).mono (by omega))
      · wram_simp
        omega
      · wram_simp

end ObjIterW

end ShortestVectorLIP.WordRAM.SW19W
