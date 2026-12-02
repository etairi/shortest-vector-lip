import ShortestVectorLIP.WordRAM.SW19.CoIntInduce
import ShortestVectorLIP.WordRAM.SW19.CoApiBranch

/-!
# [SW19, Lemma 8] on the word RAM: the start transition of CL_Int (M9, W3)

The registers of the transitions of CL_Int (`7 + (20 + bkI C)`: the seven roles of `ProcTrans`,
twenty own registers, and one shared bank `27 + j` for `DoubleW C`, `AnsGetW`, `InduceVW` and
`InduceMapW`), and the start transition `IntStartW`. It proves no numbered statement of [SW19] or
of the paper.

## `IntStartW`

From the request `[2, N, →Θτ, →Δρ]` (`CoReqAt` of `.int N T D`): the coset node of
`Δ_Uρ_U = double O T D` (`DoubleW C`); the set `V = Finset.univ` of `Fin N` (`VSetAt`, a loop
writing `N` flags `1`); the request `[1, N, →V, →Δ_Uρ_U]` of CL_Diag; the frame `[2, 0, N]` of the state
`N` (`IntStateAt`); the call record `[0, →request, →frame]`.
`time C N s₁ s₂ = DoubleW.time C N s₁ s₂ + 5 N + 60`, `alloc C N s₁ s₂ = DoubleW.alloc C N s₁ s₂ +
N + 11` (`s₁ = |D.2|`, `s₂ = |T.2|`), charged together (`cost`).

## Main results

* `IntStartW.exec`: the start transition writes `GYieldAt` of `(intCo O).start (.int N T D)`
  within `cost C N |D.2| |T.2|` instructions, in the shape of `ProcTrans`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace IntW

variable {O : MembershipOracle}

/-- The registers of the shared bank. -/
abbrev bkI (C : MembershipCode O) : ℕ := 46 + DoubleW.bk C

/-- The degree `N`. -/
abbrev n {M : ℕ} : Fin (7 + (20 + M)) := ⟨7, by omega⟩
/-- The coset node of `Θτ`. -/
abbrev pT {M : ℕ} : Fin (7 + (20 + M)) := ⟨8, by omega⟩
/-- The coset node of `Δρ`. -/
abbrev pD {M : ℕ} : Fin (7 + (20 + M)) := ⟨9, by omega⟩
/-- Address scratch. -/
abbrev t {M : ℕ} : Fin (7 + (20 + M)) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (7 + (20 + M)) := ⟨11, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (7 + (20 + M)) := ⟨12, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (7 + (20 + M)) := ⟨13, by omega⟩
/-- The coset node of `Δ_Uρ_U`. -/
abbrev dbl {M : ℕ} : Fin (7 + (20 + M)) := ⟨14, by omega⟩
/-- The set `V`. -/
abbrev vs {M : ℕ} : Fin (7 + (20 + M)) := ⟨15, by omega⟩
/-- The address of its first flag. -/
abbrev dst {M : ℕ} : Fin (7 + (20 + M)) := ⟨16, by omega⟩
/-- Loop index. -/
abbrev i {M : ℕ} : Fin (7 + (20 + M)) := ⟨17, by omega⟩
/-- The request record. -/
abbrev rq {M : ℕ} : Fin (7 + (20 + M)) := ⟨18, by omega⟩
/-- The frame. -/
abbrev fr {M : ℕ} : Fin (7 + (20 + M)) := ⟨19, by omega⟩
/-- Address scratch. -/
abbrev addr {M : ℕ} : Fin (7 + (20 + M)) := ⟨20, by omega⟩
/-- The coset node of the answer read at `N + N`. -/
abbrev lam {M : ℕ} : Fin (7 + (20 + M)) := ⟨21, by omega⟩
/-- The induced representative. -/
abbrev rep {M : ℕ} : Fin (7 + (20 + M)) := ⟨22, by omega⟩
/-- The induced generators. -/
abbrev gens {M : ℕ} : Fin (7 + (20 + M)) := ⟨23, by omega⟩
/-- The output node. -/
abbrev nd {M : ℕ} : Fin (7 + (20 + M)) := ⟨24, by omega⟩
/-- The degree `N + N`. -/
abbrev n2 {M : ℕ} : Fin (7 + (20 + M)) := ⟨25, by omega⟩

/-- The shared bank: register `j` of a routine with at most `bkI C` registers is register
`27 + j`. -/
def abank (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkI C) (j : Fin kk) :
    Fin (7 + (20 + bkI C)) :=
  ⟨27 + j.val, by have := j.2; omega⟩

theorem abank_injective (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkI C) :
    (abank C hk).Injective := by
  intro a c e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkI C) (j : Fin kk)
    (r : Fin (7 + (20 + bkI C))) (hr : r.val < 27) : abank C hk j ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [abank] at this
  omega

theorem le_get (C : MembershipCode O) : 28 ≤ bkI C := by unfold bkI; omega
theorem le_ind (C : MembershipCode O) : 16 ≤ bkI C := by unfold bkI; omega
theorem le_map (C : MembershipCode O) : 32 ≤ bkI C := by unfold bkI; omega

section Roles

variable {C : MembershipCode O}

/-- `DoubleW C` in the shared bank. -/
abbrev dbank (C : MembershipCode O) : Fin (46 + DoubleW.bk C) → Fin (7 + (20 + bkI C)) :=
  abank C le_rfl
/-- `AnsGetW` in the shared bank. -/
abbrev gbank (C : MembershipCode O) : Fin 28 → Fin (7 + (20 + bkI C)) := abank C (le_get C)
/-- `InduceVW` in the shared bank. -/
abbrev vbank (C : MembershipCode O) : Fin 16 → Fin (7 + (20 + bkI C)) := abank C (le_ind C)
/-- `InduceMapW` in the shared bank. -/
abbrev mbank (C : MembershipCode O) : Fin 32 → Fin (7 + (20 + bkI C)) := abank C (le_map C)

/-- Bank register `DoubleW.pT`. -/
abbrev dT : Fin (7 + (20 + bkI C)) := dbank C DoubleW.pT
/-- Bank register `DoubleW.pD`. -/
abbrev dD : Fin (7 + (20 + bkI C)) := dbank C DoubleW.pD
/-- Bank register `DoubleW.beta`. -/
abbrev dBeta : Fin (7 + (20 + bkI C)) := dbank C DoubleW.beta
/-- Bank register `DoubleW.half`. -/
abbrev dHalf : Fin (7 + (20 + bkI C)) := dbank C DoubleW.half
/-- Bank register `DoubleW.frontier`. -/
abbrev dFr : Fin (7 + (20 + bkI C)) := dbank C DoubleW.frontier
/-- Bank register `DoubleW.res`. -/
abbrev dRes : Fin (7 + (20 + bkI C)) := dbank C DoubleW.res
/-- Bank register `AnsGetW.pa`. -/
abbrev gPa : Fin (7 + (20 + bkI C)) := gbank C AnsGetW.pa
/-- Bank register `AnsGetW.nd`. -/
abbrev gNd : Fin (7 + (20 + bkI C)) := gbank C AnsGetW.nd
/-- Bank register `AnsGetW.frontier`. -/
abbrev gFr : Fin (7 + (20 + bkI C)) := gbank C AnsGetW.frontier
/-- Bank register `AnsGetW.res`. -/
abbrev gRes : Fin (7 + (20 + bkI C)) := gbank C AnsGetW.res
/-- Bank register `InduceVW.q`. -/
abbrev vQ : Fin (7 + (20 + bkI C)) := vbank C InduceVW.q
/-- Bank register `InduceVW.nn`. -/
abbrev vN : Fin (7 + (20 + bkI C)) := vbank C InduceVW.nn
/-- Bank register `InduceVW.frontier`. -/
abbrev vFr : Fin (7 + (20 + bkI C)) := vbank C InduceVW.frontier
/-- Bank register `InduceVW.res`. -/
abbrev vRes : Fin (7 + (20 + bkI C)) := vbank C InduceVW.res
/-- Bank register `InduceMapW.px`. -/
abbrev mPx : Fin (7 + (20 + bkI C)) := mbank C InduceMapW.px
/-- Bank register `InduceMapW.nn`. -/
abbrev mN : Fin (7 + (20 + bkI C)) := mbank C InduceMapW.nn
/-- Bank register `InduceMapW.frontier`. -/
abbrev mFr : Fin (7 + (20 + bkI C)) := mbank C InduceMapW.frontier
/-- Bank register `InduceMapW.res`. -/
abbrev mRes : Fin (7 + (20 + bkI C)) := mbank C InduceMapW.res

end Roles

/-- The bank registers of `DoubleW` set by the start transition are distinct. -/
theorem droles (C : MembershipCode O) :
    (dT (C := C)) ≠ dD ∧ (dT (C := C)) ≠ dBeta ∧ (dT (C := C)) ≠ dHalf ∧
    (dT (C := C)) ≠ dFr ∧ (dD (C := C)) ≠ dBeta ∧ (dD (C := C)) ≠ dHalf ∧
    (dD (C := C)) ≠ dFr ∧ (dBeta (C := C)) ≠ dHalf ∧ (dBeta (C := C)) ≠ dFr ∧
    (dHalf (C := C)) ≠ dFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of `AnsGetW` set by the resumption are distinct. -/
theorem groles (C : MembershipCode O) :
    (gPa (C := C)) ≠ gNd ∧ (gPa (C := C)) ≠ gFr ∧ (gNd (C := C)) ≠ gFr := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of `InduceVW` set by the resumption are distinct. -/
theorem vroles (C : MembershipCode O) :
    (vQ (C := C)) ≠ vN ∧ (vQ (C := C)) ≠ vFr ∧ (vN (C := C)) ≠ vFr := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of `InduceMapW` set by the resumption are distinct. -/
theorem mroles (C : MembershipCode O) :
    (mPx (C := C)) ≠ mN ∧ (mPx (C := C)) ≠ mFr ∧ (mN (C := C)) ≠ mFr := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

end IntW

/-! ### `IntStartW` -/

namespace IntStartW

open IntW

variable {O : MembershipOracle}

section Program

variable (C : MembershipCode O)

/-- `DoubleW C` in its bank. -/
def doubleCode : Code .standard (7 + (20 + bkI C)) := (DoubleW.program C).rename (dbank C)

/-- One flag of `V`. -/
def univBody : Code .standard (7 + (20 + bkI C)) := ram[
  addr ← dst + i; *addr ← one; i ← i + one ]

/-- All flags of `V`. -/
def univLoop : Code .standard (7 + (20 + bkI C)) := .loop (.lt i n) (univBody C)

/-- **The start transition of CL_Int.** -/
def startCode : Code .standard (7 + (20 + bkI C)) := ram[
  one ← #1; two ← #2; zero ← #0;
  t ← coPa + one; n ← *t; t ← t + one; pT ← *t; t ← t + one; pD ← *t;
  dT ← pT; dD ← pD; dBeta ← coBeta; dHalf ← coHalf; dFr ← coFr; ⟪doubleCode C⟫; dbl ← dRes;
  coFr ← dFr;
  vs ← coFr; *vs ← n; dst ← vs + one; i ← #0; ⟪univLoop C⟫; t ← dst + n; coFr ← t;
  rq ← coFr; *rq ← one; t ← rq + one; *t ← n; t ← t + one; *t ← vs; t ← t + one; *t ← dbl;
  fr ← t + one; *fr ← two; t ← fr + one; *t ← zero; t ← t + one; *t ← n;
  coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
  t ← t + one; coFr ← t ]

end Program

/-! #### Costs -/

/-- The instruction bound of the start transition (`s₁ = |D.2|`, `s₂ = |T.2|`). -/
def time (C : MembershipCode O) (N s₁ s₂ : ℕ) : ℕ := DoubleW.time C N s₁ s₂ + N * 5 + 60

/-- The cells used by the start transition. -/
def alloc (C : MembershipCode O) (N s₁ s₂ : ℕ) : ℕ := DoubleW.alloc C N s₁ s₂ + N + 11

/-- The bound charged to the start transition (time and cells). -/
def cost (C : MembershipCode O) (N s₁ s₂ : ℕ) : ℕ := time C N s₁ s₂ + alloc C N s₁ s₂

theorem time_mono (C : MembershipCode O) {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a')
    (hb : b ≤ b') : time C N a b ≤ time C N' a' b' := by
  unfold time
  have := DoubleW.time_mono C hN ha hb
  omega

theorem alloc_mono (C : MembershipCode O) {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a')
    (hb : b ≤ b') : alloc C N a b ≤ alloc C N' a' b' := by
  unfold alloc
  have := DoubleW.alloc_mono C hN ha hb
  omega

theorem cost_mono (C : MembershipCode O) {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a')
    (hb : b ≤ b') : cost C N a b ≤ cost C N' a' b' :=
  Nat.add_le_add (time_mono C hN ha hb) (alloc_mono C hN ha hb)

/-! #### The flags of `V` -/

/-- The invariant of the flag loop after `j` flags (`z` the state before the loop, `F` the
address of `V`). -/
def UInv (C : MembershipCode O) (z : Data (7 + (20 + bkI C))) (F : ℕ) (j : ℕ)
    (y : Data (7 + (20 + bkI C))) : Prop :=
  (∀ k < j, y.mem (F + 1 + k) = 1) ∧ (∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + j) → y.mem a = z.mem a) ∧
    ∀ r : Fin (7 + (20 + bkI C)), r ≠ i → r ≠ addr → y.regs r = z.regs r

theorem univ_step (C : MembershipCode O) {w N F : ℕ} {z : Data (7 + (20 + bkI C))}
    (hdst : z.regs dst = F + 1) (hone : z.regs one = 1) (hfit : Fits w (F + 1 + N))
    (y : Data (7 + (20 + bkI C))) (hy : UInv C z F (y.regs i) y) (hlt : y.regs i < N) :
    ∃ y', ExecWithin w (univBody C) y y' 3 ∧ UInv C z F (y.regs i + 1) y' ∧
      y'.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hpre, hrest, hregs⟩ := hy
  have ydst : y.regs dst = F + 1 := by rw [hregs dst (by simp) (by simp), hdst]
  have yone : y.regs one = 1 := by rw [hregs one (by simp) (by simp), hone]
  have f1 : Fits w (F + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => 1) (m₀ := z.mem) (m := y.mem)
    (d := F + 1) (j := j) hpre hrest rfl
  unfold univBody
  wram_exec [hj, ydst, yone]
  refine ⟨⟨fun k hk => by wram_simp; exact hc' k hk, fun a ha => ?_,
    fun r h₁ h₂ => by wram_simp; exact hregs r h₁ h₂⟩, by wram_simp⟩
  have h := hr' a ha
  rw [Function.update_of_ne (by omega)] at h
  wram_simp
  exact h

/-! #### The start transition -/

set_option maxHeartbeats 16000000 in
/-- **The start transition of CL_Int on the word RAM.** With a request `.int N T D` at `coPa`
(`CoReqAt`) below the frontier `f`, `radix w` in `coBeta`, `w / 2` in `coHalf`, and
`f + cost C N |D.2| |T.2|` fitting a word, the program writes the call record of the request
`.diag N univ (double O T D)` of CL_Diag and of the state `N` at the address in `coRes`, within
`cost C N |D.2| |T.2|` instructions, as a contract in the shape of `ProcTrans`. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (20 + bkI C)))
    {f N : ℕ} {T D : LCoset N} (hf : x.regs coFr = f) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hq : CoReqAt w x.mem (x.regs coPa) (.int N T D) f)
    (hfit : Fits w (f + cost C N D.2.length T.2.length)) :
    CitedRun w (startCode C) x coFr [coEnv, coBeta, coHalf] f (cost C N D.2.length T.2.length)
      fun y => GYieldAt coRep (intStateRep O) w y.mem (y.regs coRes)
        ((intCo O).start (.int N T D)) (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs coPa = p := ⟨_, rfl⟩
  rw [hP] at hq
  obtain ⟨hPf, -, hN, hT, hD⟩ := hq
  have hN' : x.mem (P + 1) = N := hN
  obtain ⟨Pt, hPt⟩ : ∃ p, x.mem (P + 2) = p := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ p, x.mem (P + 3) = p := ⟨_, rfl⟩
  have hT' : LCosetAt w x.mem Pt T f := by rw [← hPt]; exact hT
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hD
  have hcost : cost C N D.2.length T.2.length =
      time C N D.2.length T.2.length + alloc C N D.2.length T.2.length := rfl
  have hal : alloc C N D.2.length T.2.length = DoubleW.alloc C N D.2.length T.2.length + N + 11 :=
    rfl
  have htm : time C N D.2.length T.2.length = DoubleW.time C N D.2.length T.2.length + N * 5 + 60 :=
    rfl
  have f2 : Fits w 2 := hfit.of_le (by rw [hcost, hal]; omega)
  have fP : Fits w (P + 3) := hfit.of_le (by omega)
  obtain ⟨dd1, dd2, dd3, dd4, dd5, dd6, dd7, dd8, dd9, dd10⟩ := droles C
  unfold startCode
  -- the doubled coset
  wram_exec [hP, hN', hPt, hPd, hf, hbeta, hhalf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁fr : z₁.regs dFr = f := by subst hz₁; wram_simp
  have z₁beta : z₁.regs dBeta = radix w := by subst hz₁; wram_simp
  have z₁half : z₁.regs dHalf = w / 2 := by subst hz₁; wram_simp
  have z₁T : LCosetAt w z₁.mem (z₁.regs dT) T f := by
    rw [em₁, show z₁.regs dT = Pt by subst hz₁; wram_simp]; exact hT'
  have z₁D : LCosetAt w z₁.mem (z₁.regs dD) D f := by
    rw [em₁, show z₁.regs dD = Pd by subst hz₁; wram_simp]; exact hD'
  wram_call (DoubleW.exec C hw (z₁.comap (dbank C)) (N := N) (T := T) (D := D) (f := f)
      z₁fr z₁beta z₁half z₁T z₁D (hfit.of_le (by rw [hcost, hal]; omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hres₁, hdbl₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (20 + bkI C)), r.val < 27 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => abank_ne C _ j r hr
  obtain ⟨Db, hDb⟩ : ∃ p, u₁.regs dRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs dFr = p := ⟨_, rfl⟩
  have hdbl₁' : LCosetAt w u₁.mem Db (double O T D) F₁ := by rw [← hDb, ← hF₁]; exact hdbl₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + DoubleW.alloc C N D.2.length T.2.length := by rw [← hF₁]; exact hhi₁
  have hDbF := hdbl₁'.1
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁n : u₁.regs n = N := by rw [k₁ n (by simp)]; subst hz₁; wram_simp
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp
  have u₁two : u₁.regs two = 2 := by rw [k₁ two (by simp)]; subst hz₁; wram_simp
  have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs coBeta = x.regs coBeta := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp
  have u₁half : u₁.regs coHalf = x.regs coHalf := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  have fF₁ : Fits w (F₁ + 1 + N) := hfit.of_le (by rw [hcost, hal]; omega)
  -- the set `V`
  wram_exec [hDb, hF₁, u₁n, u₁one]
  refine WP.name fun z₂ hz₂ => ?_
  have z₂i : z₂.regs i = 0 := by subst hz₂; wram_simp
  have z₂dst : z₂.regs dst = F₁ + 1 := by subst hz₂; wram_simp
  have z₂one : z₂.regs one = 1 := by subst hz₂; wram_simp [u₁one]
  have hU₂ : UInv C z₂ F₁ (z₂.regs i) z₂ := by
    rw [z₂i]
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl, fun r _ _ => rfl⟩
  obtain ⟨z₃, hz₃, ⟨z₃pre, z₃rest, z₃regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := univBody C) (N := N) (T := 3)
      (UInv C z₂ F₁)
      (fun y hy => by
        rw [hy.2.2 n (by simp) (by simp)]
        subst hz₂; wram_simp [u₁n])
      (univ_step C z₂dst z₂one fF₁) (by rw [z₂i]; omega) hU₂
  rw [z₂i, Nat.sub_zero] at hz₃
  have z₂reg : ∀ r : Fin (7 + (20 + bkI C)), r ≠ dbl → r ≠ coFr → r ≠ vs → r ≠ dst → r ≠ i →
      z₂.regs r = u₁.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅; subst hz₂; wram_simp
  have z₃dst : z₃.regs dst = F₁ + 1 := by rw [z₃regs dst (by simp) (by simp), z₂dst]
  have z₃n : z₃.regs n = N := by
    rw [z₃regs n (by simp) (by simp), z₂reg n (by simp) (by simp) (by simp) (by simp) (by simp),
      u₁n]
  have z₃one : z₃.regs one = 1 := by
    rw [z₃regs one (by simp) (by simp), z₂one]
  have z₃two : z₃.regs two = 2 := by
    rw [z₃regs two (by simp) (by simp),
      z₂reg two (by simp) (by simp) (by simp) (by simp) (by simp), u₁two]
  have z₃zero : z₃.regs zero = 0 := by
    rw [z₃regs zero (by simp) (by simp),
      z₂reg zero (by simp) (by simp) (by simp) (by simp) (by simp), u₁zero]
  have z₃vs : z₃.regs vs = F₁ := by
    rw [z₃regs vs (by simp) (by simp)]; subst hz₂; wram_simp
  have z₃dbl : z₃.regs dbl = Db := by
    rw [z₃regs dbl (by simp) (by simp)]; subst hz₂; wram_simp
  have z₃beta : z₃.regs coBeta = x.regs coBeta := by
    rw [z₃regs coBeta (by simp) (by simp),
      z₂reg coBeta (by simp) (by simp) (by simp) (by simp) (by simp), u₁beta]
  have z₃half : z₃.regs coHalf = x.regs coHalf := by
    rw [z₃regs coHalf (by simp) (by simp),
      z₂reg coHalf (by simp) (by simp) (by simp) (by simp) (by simp), u₁half]
  have z₃env : z₃.regs coEnv = x.regs coEnv := by
    rw [z₃regs coEnv (by simp) (by simp),
      z₂reg coEnv (by simp) (by simp) (by simp) (by simp) (by simp), u₁env]
  have z₂mem : ∀ c, c ≠ F₁ → z₂.mem c = u₁.mem c := fun c hc => by
    subst hz₂; wram_simp
  have z₂F : z₂.mem F₁ = N := by subst hz₂; wram_simp
  have z₃low : ∀ c < F₁, z₃.mem c = u₁.mem c := fun c hc => by
    rw [z₃rest c (by omega), z₂mem c (by omega)]
  have z₃F : z₃.mem F₁ = N := by rw [z₃rest F₁ (by omega), z₂F]
  have hlow : ∀ c < f, z₃.mem c = x.mem c := fun c hc => by
    rw [z₃low c (by omega), u₁low c hc]
  have hdbl₃ : LCosetAt w z₃.mem Db (double O T D) F₁ := hdbl₁'.mono_mem z₃low
  have fE : Fits w (F₁ + 1 + N + 10) := hfit.of_le (by rw [hcost, hal]; omega)
  -- the request, the frame and the call record
  refine WP.of_execWithin hz₃ ?_
  wram_exec [z₃dst, z₃n, z₃one, z₃two, z₃zero, z₃vs, z₃dbl]
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hcost, hal]; omega,
    fun c hc => by wram_simp; exact hlow c hc, ?_⟩
  · show GYieldAt coRep (intStateRep O) w _ _ (.call (.diag N Finset.univ (double O T D)) N) _
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · -- the request of CL_Diag
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show VSetAt w _ _ (Finset.univ : Finset (Fin N)) _
        wram_simp
        refine ⟨by omega, by sw19co_upd; exact z₃F, fun j => ?_⟩
        have := j.2
        rw [ite_eq_left (Finset.mem_univ j)]
        sw19co_upd
        exact z₃pre j j.2
      · show LCosetAt w _ _ (double O T D) _
        wram_simp
        exact (hdbl₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · -- the frame `[2, 0, N]`
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · wram_simp [z₃env]
    · wram_simp [z₃beta]
    · wram_simp [z₃half]

end IntStartW

end ShortestVectorLIP.WordRAM.SW19W
