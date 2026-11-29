import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW2

/-!
# Schreier–Sims on the word RAM, part 3: the search for a violating pair

Each iteration of the Schreier–Sims algorithm ([Knu91, Sec. 2]; `Algorithm/SchreierSims.lean`)
looks for the first level `k`, the first filled slot `σ` of level `k` and the first `τ ∈ T(k)`
such that `τ * σ ∉ Γ(k)`, that is, such that sifting `τ * σ` through `k + 1` levels fails
(`SchreierSims.findPair`, `SchreierSims.findAt`). This file is the word-RAM (Level W) counterpart,
refining `findPair` exactly. It proves no numbered lemma of the paper.

## The program

`findPairCode` (in the register file of `Groups/SchreierSimsW1.lean`): three nested counted loops,
over the levels `k < N` (`levelLoop`, index `fk`), the slots `j < N` (`slotLoop`, index `fj`) and
the elements of `T(k)` (`tauLoop`, index `ft`), each body skipped once a pair is found
(`found = 1`). A test (`pairCode`) multiplies `τ * σ` (`PermMul`) and sifts it (`siftCode`) in
scratch at the frontier `F`, which is restored afterwards; on a failure it records the pair in
`rk, rtp, rtx, rsp, rsx`. Memory below `F` is unchanged.

## Main results

* `pairTest`, `slotTest`, `findAt_eq`: the tests of the search at Level F.
* `FoundAt`: the result registers represent an `Option (ℕ × (Perm × ℕ) × (Perm × ℕ))`.
* `pairCode_exec`, `slotCode_exec`, `levelCode_exec`: one pair, one slot, one level.
* `findPairCode_exec`: the program refines `findPair` within `findPairTime N s` instructions
  (`findPairTime_eq`: `N (N ((N² + s) (16 N² + 57 N + 42) + 17) + 12) + 4`), using
  `pairAlloc N = N + 1 + siftAlloc N` cells above the frontier.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace SchreierSimsW

open Algorithm Algorithm.SchreierSims

/-! ### Level F: the tests of the search -/

section LevelF

variable {N : ℕ}

/-- The test of the pair `(τ, σ)` at level `k`: the pair if the sift of `τ * σ` through `k + 1`
levels fails. -/
def pairTest (st : SchreierSims.State N) (k : ℕ) (σ τ : Equiv.Perm (Fin N) × ℕ) :
    Option ((Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ)) :=
  match sift st.slot (k + 1) (τ.1 * σ.1) with
  | none => some (τ, σ)
  | some _ => none

/-- The tests of the slot `j` of level `k`: the first failing pair with `σ_{kj}`. -/
def slotTest (st : SchreierSims.State N) (k j : ℕ) :
    Option ((Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ)) :=
  match st.slot k j with
  | none => none
  | some σ => (st.gens k).findSome? (pairTest st k σ)

/-- `findAt` is the search over the slots of `slotTest`. -/
theorem findAt_eq (st : SchreierSims.State N) (k : ℕ) :
    findAt st k = (List.range N).findSome? (slotTest st k) := rfl

/-- `Option.map` distributes over `Option.or`. -/
theorem map_or_eq {α β : Type*} (g : α → β) (a b : Option α) :
    (a.or b).map g = (a.map g).or (b.map g) := by
  cases a <;> rfl

end LevelF

/-! ### The program -/

/-- Test the pair `(τ, σ)` (`τ` at `tp`, index `tx`; `σ` at `sp`, index `sx`) at the level `fk`:
`τ * σ` (`PermMul`) and its sift through `fk + 1` levels in scratch at the frontier, which is
restored from `F0`; on a failure, record the pair. -/
def pairCode : Code .standard 72 := ram[
  bPa ← tp; bPb ← sp; bFr ← frontier; ⟪PermMul.program.rename bank⟫; frontier ← bFr;
  cur ← bRes; mlev ← fk + one; ⟪siftCode⟫; frontier ← F0;
  if ok = zero then [ found ← one; rk ← fk; rtp ← tp; rtx ← tx; rsp ← sp; rsx ← sx ]
  else [ ok ← ok ] ]

/-- The element `ft` of `T(k)` (at `tAk`), unless a pair is found. -/
def tauBody : Code .standard 72 := ram[
  if found = zero then [
    ra ← ft + ft; ra ← tAk + ra; ra ← ra + one; tp ← *ra; ra ← ra + one; tx ← *ra;
    F0 ← frontier; ⟪pairCode⟫ ]
  else [ found ← found ];
  ft ← ft + one ]

/-- All elements of `T(k)`. -/
def tauLoop : Code .standard 72 := .loop (.lt ft tlen) tauBody

/-- The slot `fj` of the level `fk`: nothing if it is empty, and otherwise the pairs with it. -/
def slotCode : Code .standard 72 := ram[
  ra ← fk * nn; ra ← ra + fj; rt ← slotP + ra; sp ← *rt;
  if sp = zero then [ sp ← sp ] else [ rt ← slotI + ra; sx ← *rt; ft ← #0; ⟪tauLoop⟫ ] ]

/-- The slot `fj`, unless a pair is found. -/
def slotBody : Code .standard 72 := ram[
  if found = zero then [ ⟪slotCode⟫ ] else [ found ← found ]; fj ← fj + one ]

/-- All slots of the level. -/
def slotLoop : Code .standard 72 := .loop (.lt fj nn) slotBody

/-- The level `fk`: the address and the length of `T(k)`, then its slots. -/
def levelCode : Code .standard 72 := ram[
  tAk ← fk * tSt; tAk ← tB + tAk; tlen ← *tAk; fj ← #0; ⟪slotLoop⟫ ]

/-- The level `fk`, unless a pair is found. -/
def levelBody : Code .standard 72 := ram[
  if found = zero then [ ⟪levelCode⟫ ] else [ found ← found ]; fk ← fk + one ]

/-- All levels. -/
def levelLoop : Code .standard 72 := .loop (.lt fk nn) levelBody

/-- **The search** for the first violating pair. -/
def findPairCode : Code .standard 72 := ram[ found ← #0; fk ← #0; ⟪levelLoop⟫ ]

/-- The instruction bound of a test, for degree `N`. -/
def pairTime (N : ℕ) : ℕ := 9 * N + 25 + siftTime N

/-- The instruction bound of an element of `T(k)`. -/
def tauBodyTime (N : ℕ) : ℕ := pairTime N + 9

/-- The instruction bound of a slot, for degree `N` and `s` generators. -/
def slotCodeTime (N s : ℕ) : ℕ := (N * N + s) * (tauBodyTime N + 2) + 11

/-- The instruction bound of a slot in the loop. -/
def slotBodyTime (N s : ℕ) : ℕ := slotCodeTime N s + 4

/-- The instruction bound of a level. -/
def levelCodeTime (N s : ℕ) : ℕ := N * (slotBodyTime N s + 2) + 6

/-- The instruction bound of a level in the loop. -/
def levelBodyTime (N s : ℕ) : ℕ := levelCodeTime N s + 4

/-- The instruction bound of the search. -/
def findPairTime (N s : ℕ) : ℕ := N * (levelBodyTime N s + 2) + 4

/-- The cells used by a test above the frontier: the product and the sift. -/
def pairAlloc (N : ℕ) : ℕ := N + 1 + siftAlloc N

/-! ### The result registers -/

/-- **The result registers of the search represent `r`**: `found = 0` for `none`, and otherwise
`found = 1` with the level `rk`, the pointer `rtp` and the index `rtx` of `τ`, and the pointer
`rsp` and the index `rsx` of `σ` (permutations of the run below `F`). -/
structure FoundAt (w : ℕ) (f s F : ℕ) {N : ℕ}
    (r : Option (ℕ × (Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ))) (y : Data 72) :
    Prop where
  on_none : r = none → y.regs found = 0
  on_some : ∀ k τ σ, r = some (k, τ, σ) → y.regs found = 1 ∧ y.regs rk = k ∧
    PermIn w y.mem f (permBase f N s) (y.regs rtp) τ.1 F ∧ y.regs rtx = τ.2 ∧
    PermIn w y.mem f (permBase f N s) (y.regs rsp) σ.1 F ∧ y.regs rsx = σ.2

/-- The result registers. -/
def foundRegs : List (Fin 72) := [found, rk, rtp, rtx, rsp, rsx]

/-- **Frame.** The result survives when its registers and memory below `F` are unchanged. -/
theorem FoundAt.frame {w f s F N : ℕ}
    {r : Option (ℕ × (Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ))} {y z : Data 72}
    (h : FoundAt w f s F r y) (hr : ∀ i ∈ foundRegs, z.regs i = y.regs i)
    (hm : ∀ c < F, z.mem c = y.mem c) : FoundAt w f s F r z := by
  simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  refine ⟨fun hn => by rw [h1]; exact h.on_none hn, fun k τ σ hs => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.on_some k τ σ hs
  rw [h1, h2, h3, h4, h5, h6]
  exact ⟨e1, e2, e3.mono_mem hm, e4, e5.mono_mem hm, e6⟩

/-- The flag is `0` or `1`, as the result is `none` or not. -/
theorem FoundAt.found_cases {w f s F N : ℕ}
    {r : Option (ℕ × (Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ))} {y : Data 72}
    (h : FoundAt w f s F r y) : (r = none ∧ y.regs found = 0) ∨ (r ≠ none ∧ y.regs found = 1) := by
  cases r with
  | none => exact Or.inl ⟨rfl, h.on_none rfl⟩
  | some p =>
    obtain ⟨k, τ, σ⟩ := p
    exact Or.inr ⟨Option.some_ne_none _, (h.on_some k τ σ rfl).1⟩

/-! ### One test -/

/-- The registers a test does not write. -/
theorem pairCode_preserves :
    ∀ r ∈ layRegs ++ [fk, fj, ft, tAk, tlen, sp, sx, tp, tx, F0, plen, pwr, go],
      pairCode.Preserves r := by
  decide

/-- **One test.** With a state `st` at `y` (`StateAt`, below the frontier `F`), the level
`k < N` in `fk`, the element `τ = T(k)[t]` at `tp` (index in `tx`), a permutation `σ` of the run
at `sp` (index in `sx`), `F` in `F0` and `found = 0`, the program records `pairTest st k σ τ`
(`FoundAt`) within `pairTime N` instructions, using `pairAlloc N` cells above `F`; the frontier
ends at `F` and memory below `F` is unchanged. -/
theorem pairCode_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72)
    {st : SchreierSims.State N} {F k : ℕ} {σ τ : Equiv.Perm (Fin N) × ℕ}
    (hlay : Lay x N s f y) (hst : StateAt w y.mem f s st F) (hk : k < N)
    (hfk : y.regs fk = k) (htp : PermIn w y.mem f (permBase f N s) (y.regs tp) τ.1 F)
    (htx : y.regs tx = τ.2) (hsp : PermIn w y.mem f (permBase f N s) (y.regs sp) σ.1 F)
    (hsx : y.regs sx = σ.2) (hF : y.regs frontier = F) (hF0 : y.regs F0 = F)
    (hfound : y.regs found = 0) (hfit : Fits w (F + pairAlloc N)) :
    ∃ z, ExecWithin w pairCode y z (pairTime N) ∧ z.regs frontier = F ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      FoundAt w f s F ((pairTest st k σ τ).map fun p => (k, p)) z := by
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hpa : pairAlloc N = N + 1 + siftAlloc N := rfl
  obtain ⟨Tp, hTp⟩ : ∃ Tp, y.regs tp = Tp := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ Sp, y.regs sp = Sp := ⟨_, rfl⟩
  rw [hTp] at htp
  rw [hSp] at hsp
  unfold pairCode
  wram_exec [hTp, hSp, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFr = F := by subst hy₁; wram_simp
  have e₂ : y₁.regs bPa = Tp := by subst hy₁; wram_simp
  have e₃ : y₁.regs bPb = Sp := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hfMul : Fits w (F + PermMul.alloc N) := hfit.of_le (by unfold PermMul.alloc; omega)
  have hτA : PermAt w y₁.mem (y₁.regs bPa) τ.1 F := by rw [e₂, em₁]; exact htp.1
  have hσA : PermAt w y₁.mem (y₁.regs bPb) σ.1 F := by rw [e₃, em₁]; exact hsp.1
  wram_call (PermMul.exec (y₁.comap bank) (f := F) (σ := τ.1) (τ := σ.1) e₁ hτA hσA hfMul)
    renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F (τ.1 * σ.1) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + (N + 1) := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 1 + N ≤ F₂ := hP₂'.1
  have hlay₁ : Lay x N s f y₁ := by subst hy₁; lay_step
  have hlay₂ : Lay x N s f y₂ := hlay₁.bank hout₂
  have g₂ : ∀ r : Fin 72, 12 ≤ r.val → y₂.regs r = y.regs r := by
    intro r hr
    rw [hout₂ r (bank_ne hr)]
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  have fk₂ : y₂.regs fk = k := (g₂ fk (by decide)).trans hfk
  wram_exec [r₂, hF₂, fk₂, hlay₂.r_one]
  refine WP.name fun y₃ hy₃ => ?_
  have hlay₃ : Lay x N s f y₃ := by subst hy₃; lay_step
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₃ : ∀ c < F, y₃.mem c = y.mem c := fun c hc => by rw [em₃, hmem₂ c hc, em₁]
  have hslots₃ : SlotsAt w y₃.mem f s st.slot F₂ :=
    (hst.slots.mono_mem (by omega) fun c hc => m₃ c hc).mono (by omega)
  have hπ₃ : PermAt w y₃.mem (y₃.regs cur) (τ.1 * σ.1) F₂ := by
    rw [em₃]; subst hy₃; wram_simp; exact hP₂'
  have hfSift : Fits w (F₂ + siftAlloc N) := hfit.of_le (by omega)
  obtain ⟨y₄, hy₄, -, hlo₄, hhi₄, hmem₄, hnone₄, hsome₄⟩ :=
    siftCode_exec y₃ (slot := st.slot) (π := τ.1 * σ.1) (m := k + 1) (F := F₂) hslots₃
      (by omega) hπ₃ (by subst hy₃; wram_simp) (by omega) (by subst hy₃; wram_simp)
      hlay₃.r_nn hlay₃.r_slotP hlay₃.r_slotI hlay₃.r_zero hlay₃.r_one hfSift
  refine WP.of_execWithin hy₄ ?_
  have hlay₄ : Lay x N s f y₄ := hlay₃.exec hy₄ (by decide)
  have k₄ : ∀ r : Fin 72, 12 ≤ r.val → r ≠ frontier → r ≠ cur → r ≠ mlev →
      siftCode.Preserves r → y₄.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ hp
    rw [hy₄.regs_eq hp, ← g₂ r hr]
    subst hy₃
    wram_simp
  have f0₄ : y₄.regs F0 = F :=
    (k₄ F0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF0
  have fd₄ : y₄.regs found = 0 :=
    (k₄ found (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfound
  have m₄ : ∀ c < F, y₄.mem c = y.mem c := fun c hc => by rw [hmem₄ c (by omega), m₃ c hc]
  cases hsift : sift st.slot (k + 1) (τ.1 * σ.1) with
  | none =>
    have hok := hnone₄ hsift
    have hpt : pairTest st k σ τ = some (τ, σ) := by simp only [pairTest, hsift]
    rw [hpt]
    have tp₄ : y₄.regs tp = Tp :=
      (k₄ tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hTp
    have tx₄ : y₄.regs tx = τ.2 :=
      (k₄ tx (by decide) (by decide) (by decide) (by decide) (by decide)).trans htx
    have sp₄ : y₄.regs sp = Sp :=
      (k₄ sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSp
    have sx₄ : y₄.regs sx = σ.2 :=
      (k₄ sx (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsx
    have fk₄ : y₄.regs fk = k :=
      (k₄ fk (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfk
    wram_exec [f0₄, hok, hlay₄.r_zero, hlay₄.r_one, tp₄, tx₄, sp₄, sx₄, fk₄]
    refine ⟨by unfold pairTime PermMul.time; omega, by wram_simp, fun c hc => by
      wram_simp; exact m₄ c hc, ⟨fun h => by simp at h, fun k' τ' σ' h => ?_⟩⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by wram_simp, by wram_simp, ?_, by wram_simp, ?_, by wram_simp⟩
    · wram_simp
      exact htp.mono_mem fun c hc => m₄ c hc
    · wram_simp
      exact hsp.mono_mem fun c hc => m₄ c hc
  | some l =>
    have hok := (hsome₄ l hsift).1
    have hpt : pairTest st k σ τ = none := by simp only [pairTest, hsift]
    rw [hpt]
    wram_exec [f0₄, hok, hlay₄.r_zero]
    refine ⟨by unfold pairTime PermMul.time; omega, by wram_simp, fun c hc => by
      wram_simp; exact m₄ c hc, ⟨fun _ => by wram_simp [fd₄], fun k' τ' σ' h => by simp at h⟩⟩

/-! ### The loop over `T(k)` -/

/-- **The invariant of the loop over `T(k)`** after `t` elements, for the level `k`, the slot `σ`
(at `Sp`), from the data `y₀` with the frontier `F`: the registers, memory below `F`, and the result
of the first `t` tests. -/
structure TauInv (w : ℕ) (x : Data 72) (N s f : ℕ) (st : SchreierSims.State N) (k : ℕ)
    (σ : Equiv.Perm (Fin N) × ℕ) (Sp F : ℕ) (y₀ : Data 72) (t : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_fk : y.regs fk = k
  r_tAk : y.regs tAk = tAd f N s k
  r_tlen : y.regs tlen = (st.gens k).length
  r_sp : y.regs sp = Sp
  r_sx : y.regs sx = σ.2
  r_fr : y.regs frontier = F
  mem : ∀ c < F, y.mem c = y₀.mem c
  out : FoundAt w f s F
    ((((st.gens k).take t).findSome? (pairTest st k σ)).map fun p => (k, p)) y

/-- The registers of the loop over `T(k)` that a test does not write. -/
theorem pairCode_preserves_lay : ∀ r ∈ layRegs, pairCode.Preserves r := fun r hr =>
  pairCode_preserves r (List.mem_append_left _ hr)

/-- **One element of `T(k)`.** -/
theorem tauBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {st : SchreierSims.State N} {k : ℕ}
    {σ : Equiv.Perm (Fin N) × ℕ} {Sp F : ℕ} {y₀ : Data 72}
    (hst : StateAt w y₀.mem f s st F) (hk : k < N)
    (hsp : PermIn w y₀.mem f (permBase f N s) Sp σ.1 F) (hfit : Fits w (F + pairAlloc N))
    (y : Data 72) (hy : TauInv w x N s f st k σ Sp F y₀ (y.regs ft) y)
    (hlt : y.regs ft < (st.gens k).length) :
    ∃ z, ExecWithin w tauBody y z (tauBodyTime N) ∧
      TauInv w x N s f st k σ Sp F y₀ (y.regs ft + 1) z ∧ z.regs ft = y.regs ft + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, y.regs ft = t := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  have hst' : StateAt w y.mem f s st F := hst.mono_mem fun c hc => hy.mem c hc
  have hsucc := findSome?_take_succ (pairTest st k σ) (st.gens k) hlt
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hcell := hst'.gens_cell_lt hk hlt
  have hfi : Fits w (t + 1) := hfit.of_le (by omega)
  cases hr : ((st.gens k).take t).findSome? (pairTest st k σ) with
  | some p =>
    obtain ⟨τ', σ'⟩ := p
    have hfd : y.regs found = 1 := (hy.out.on_some k τ' σ' (by rw [hr]; rfl)).1
    rw [hr, Option.some_or] at hsucc
    unfold tauBody
    wram_exec [hfd, hy.lay.r_zero, ht, hy.lay.r_one]
    refine ⟨by unfold tauBodyTime pairTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · have := hy.lay; lay_step
    · wram_simp [hy.r_fk]
    · wram_simp [hy.r_tAk]
    · wram_simp [hy.r_tlen]
    · wram_simp [hy.r_sp]
    · wram_simp [hy.r_sx]
    · wram_simp [hy.r_fr]
    · intro c hc
      wram_simp
      exact hy.mem c hc
    · rw [hsucc]
      have hout := hy.out
      rw [hr] at hout
      refine hout.frame (fun i hi => ?_) fun c _ => by wram_simp
      simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [hfd]
  | none =>
    have hfd : y.regs found = 0 := hy.out.on_none (by rw [hr]; rfl)
    rw [hr, Option.none_or] at hsucc
    obtain ⟨hτ, hτx⟩ := hst'.gens_ent k hk t hlt
    obtain ⟨Tp, hTp⟩ : ∃ Tp, y.mem (tAd f N s k + 1 + 2 * t) = Tp := ⟨_, rfl⟩
    rw [hTp] at hτ
    have hr1 : y.mem (tAd f N s k + (t + t) + 1) = Tp := by
      rw [← hTp]; congr 1; omega
    have hr2 : y.mem (tAd f N s k + (t + t) + 1 + 1) = (st.gens k)[t].2 := by
      rw [← hτx]; congr 1; omega
    have hf1 : Fits w (tAd f N s k + (t + t) + 1 + 1) := hfit.of_le (by omega)
    unfold tauBody
    wram_exec [hfd, hy.lay.r_zero, ht, hy.r_tAk, hy.lay.r_one, hr1, hr2, hy.r_fr]
    refine WP.name fun y₁ hy₁ => ?_
    have hlay₁ : Lay x N s f y₁ := by
      subst hy₁; have := hy.lay; lay_step
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have hsp₁ : PermIn w y₁.mem f (permBase f N s) (y₁.regs sp) σ.1 F := by
      rw [em₁]
      have : y₁.regs sp = Sp := by subst hy₁; wram_simp [hy.r_sp]
      rw [this]
      exact hsp.mono_mem fun c hc => hy.mem c hc
    obtain ⟨z₁, hz₁, hzF, hzm, hzout⟩ := pairCode_exec y₁ (st := st) (F := F) (k := k)
      (σ := σ) (τ := (st.gens k)[t]) hlay₁ (by rw [em₁]; exact hst')
      hk (by subst hy₁; wram_simp [hy.r_fk])
      (by rw [em₁]; subst hy₁; wram_simp; exact hτ) (by subst hy₁; wram_simp)
      hsp₁ (by subst hy₁; wram_simp [hy.r_sx]) (by subst hy₁; wram_simp [hy.r_fr])
      (by subst hy₁; wram_simp [hy.r_fr]) (by subst hy₁; wram_simp [hfd]) hfit
    refine WP.of_execWithin hz₁ ?_
    have kp : ∀ r ∈ [fk, tAk, tlen, sp, sx, ft], z₁.regs r = y₁.regs r := by
      intro r hr
      exact hz₁.regs_eq (pairCode_preserves r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kp
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kp
    have ft₁ : z₁.regs ft = t := by rw [k6]; subst hy₁; wram_simp [ht]
    have hlay₂ : Lay x N s f z₁ := hlay₁.exec hz₁ pairCode_preserves_lay
    wram_exec [ft₁, hlay₂.r_one]
    refine ⟨by unfold tauBodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · lay_step
    · wram_simp [k1]; subst hy₁; wram_simp [hy.r_fk]
    · wram_simp [k2]; subst hy₁; wram_simp [hy.r_tAk]
    · wram_simp [k3]; subst hy₁; wram_simp [hy.r_tlen]
    · wram_simp [k4]; subst hy₁; wram_simp [hy.r_sp]
    · wram_simp [k5]; subst hy₁; wram_simp [hy.r_sx]
    · wram_simp [hzF]
    · intro c hc
      wram_simp
      rw [hzm c hc, em₁]
      exact hy.mem c hc
    · rw [hsucc]
      refine hzout.frame (fun i hi => ?_) fun c _ => by wram_simp
      simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-! ### One slot -/

/-- The length of `T(k)` is at most `N² + s`. -/
theorem StateAt.length_gens_le {w f s F N : ℕ} {m : ℕ → ℕ} {st : SchreierSims.State N}
    (h : StateAt w m f s st F) (k : ℕ) (hk : k < N) : (st.gens k).length ≤ N * N + s := by
  by_cases h' : k + 1 < N
  · have := h.room_low k h'; omega
  · have := h.room_top k (by omega); omega

/-- **One slot.** With a state `st` at `y` (`StateAt`, below the frontier `F`), the level
`k < N` in `fk` with `T(k)` at `tAk` and its length in `tlen`, the slot `j < N` in `fj` and
`found = 0`, the program records `slotTest st k j` (`FoundAt`) within `slotCodeTime N s`
instructions; the frontier ends at `F` and memory below `F` is unchanged. -/
theorem slotCode_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72)
    {st : SchreierSims.State N} {F k j : ℕ} (hlay : Lay x N s f y)
    (hst : StateAt w y.mem f s st F) (hk : k < N) (hj : j < N) (hfk : y.regs fk = k)
    (hfj : y.regs fj = j) (htAk : y.regs tAk = tAd f N s k)
    (htlen : y.regs tlen = (st.gens k).length) (hF : y.regs frontier = F)
    (hfound : y.regs found = 0) (hfit : Fits w (F + pairAlloc N)) :
    ∃ z, ExecWithin w slotCode y z (slotCodeTime N s) ∧ z.regs frontier = F ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      FoundAt w f s F ((slotTest st k j).map fun p => (k, p)) z := by
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hcl := cell_lt hk hj
  have hcP := slotPA_cell_lt (f := f) (s := s) hk hj
  have hcI := slotIA_cell_lt (f := f) (s := s) hk hj
  have hlen := hst.length_gens_le k hk
  have hfa : Fits w (k * N + j) := hfit.of_le (by omega)
  have hfb : Fits w (slotPA f N s + (k * N + j)) := hfit.of_le (by omega)
  cases hs : st.slot k j with
  | none =>
    have hcell := hst.slots.none_cell k hk j hj hs
    have htest : slotTest st k j = none := by simp only [slotTest, hs]
    rw [htest]
    unfold slotCode
    wram_exec [hfk, hlay.r_nn, hfj, hlay.r_slotP, hcell, hlay.r_zero]
    refine ⟨by unfold slotCodeTime; omega, by wram_simp [hF], fun c _ => by wram_simp,
      ⟨fun _ => by wram_simp [hfound], fun k' τ' σ' h => by simp at h⟩⟩
  | some σ =>
    obtain ⟨hpos, hpe, hidx⟩ := hst.slots.some_cell k hk j hj σ hs
    have hne : y.mem (slotPA f N s + (k * N + j)) ≠ 0 := by omega
    have hfc : Fits w (slotIA f N s + (k * N + j)) := hfit.of_le (by omega)
    obtain ⟨Sp, hSp⟩ : ∃ Sp, y.mem (slotPA f N s + (k * N + j)) = Sp := ⟨_, rfl⟩
    rw [hSp] at hpe hne
    unfold slotCode
    wram_exec [hfk, hlay.r_nn, hfj, hlay.r_slotP, hne, hlay.r_zero, hlay.r_slotI, hidx, hSp]
    refine WP.name fun y₁ hy₁ => ?_
    have hft₁ : y₁.regs ft = 0 := by subst hy₁; wram_simp
    have hI₁ : TauInv w x N s f st k σ Sp F y 0 y₁ := by
      subst hy₁
      refine ⟨by lay_step, by wram_simp [hfk],
        by wram_simp [htAk], by wram_simp [htlen], by wram_simp, by wram_simp,
        by wram_simp [hF], fun c _ => by wram_simp, ⟨fun _ => by wram_simp [hfound], ?_⟩⟩
      intro k' τ' σ' h
      simp at h
    obtain ⟨z, hz, hzI, -⟩ :=
      ExecWithin.loop_count (index := ft) (limit := tlen) (body := tauBody)
        (TauInv w x N s f st k σ Sp F y) (fun y' hy' => hy'.r_tlen)
        (fun y' hy' hlt => tauBody_step hst hk hpe hfit y' hy' hlt)
        (by rw [hft₁]; exact Nat.zero_le _) (by rw [hft₁]; exact hI₁)
    rw [hft₁, Nat.sub_zero] at hz
    refine WP.of_execWithin hz ?_
    have hfull : ((st.gens k).take (st.gens k).length).findSome? (pairTest st k σ) =
        slotTest st k j := by
      simp only [slotTest, hs, List.take_length]
    have htime := Nat.mul_le_mul_right (tauBodyTime N + 2) hlen
    refine ⟨by unfold slotCodeTime; omega, hzI.r_fr, fun c hc => hzI.mem c hc, ?_⟩
    rw [← hfull]
    exact hzI.out

/-! ### The loop over the slots -/

/-- **The invariant of the loop over the slots** of level `k` after `j` slots, from the data `y₀`
with the frontier `F`. -/
structure SlotInv (w : ℕ) (x : Data 72) (N s f : ℕ) (st : SchreierSims.State N) (k F : ℕ)
    (y₀ : Data 72) (j : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_fk : y.regs fk = k
  r_tAk : y.regs tAk = tAd f N s k
  r_tlen : y.regs tlen = (st.gens k).length
  r_fr : y.regs frontier = F
  mem : ∀ c < F, y.mem c = y₀.mem c
  out : FoundAt w f s F ((((List.range j).findSome? (slotTest st k))).map fun p => (k, p)) y

/-- The registers that a slot does not write. -/
theorem slotCode_preserves :
    ∀ r ∈ layRegs ++ [fk, fj, tAk, tlen, plen, pwr, go], slotCode.Preserves r := by
  decide

/-- **One slot of the loop.** -/
theorem slotBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {st : SchreierSims.State N} {k F : ℕ}
    {y₀ : Data 72} (hst : StateAt w y₀.mem f s st F) (hk : k < N)
    (hfit : Fits w (F + pairAlloc N)) (y : Data 72)
    (hy : SlotInv w x N s f st k F y₀ (y.regs fj) y) (hlt : y.regs fj < N) :
    ∃ z, ExecWithin w slotBody y z (slotBodyTime N s) ∧
      SlotInv w x N s f st k F y₀ (y.regs fj + 1) z ∧ z.regs fj = y.regs fj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs fj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hst' : StateAt w y.mem f s st F := hst.mono_mem fun c hc => hy.mem c hc
  have hsucc := findSome?_range_succ (slotTest st k) j
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hfi : Fits w (j + 1) := hfit.of_le (by
    have : N ≤ N * N + 1 := by nlinarith
    unfold slotPA at hlo; omega)
  cases hr : (List.range j).findSome? (slotTest st k) with
  | some p =>
    obtain ⟨τ', σ'⟩ := p
    have hfd : y.regs found = 1 := (hy.out.on_some k τ' σ' (by rw [hr]; rfl)).1
    rw [hr, Option.some_or] at hsucc
    unfold slotBody
    wram_exec [hfd, hy.lay.r_zero, hj, hy.lay.r_one]
    refine ⟨by unfold slotBodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · have := hy.lay; lay_step
    · wram_simp [hy.r_fk]
    · wram_simp [hy.r_tAk]
    · wram_simp [hy.r_tlen]
    · wram_simp [hy.r_fr]
    · intro c hc
      wram_simp
      exact hy.mem c hc
    · rw [hsucc]
      have hout := hy.out
      rw [hr] at hout
      refine hout.frame (fun i hi => ?_) fun c _ => by wram_simp
      simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [hfd]
  | none =>
    have hfd : y.regs found = 0 := hy.out.on_none (by rw [hr]; rfl)
    rw [hr, Option.none_or] at hsucc
    unfold slotBody
    wram_exec [hfd, hy.lay.r_zero]
    obtain ⟨z₁, hz₁, hzF, hzm, hzout⟩ := slotCode_exec y (st := st) (F := F) (k := k) (j := j)
      hy.lay hst' hk hlt hy.r_fk hj hy.r_tAk hy.r_tlen hy.r_fr hfd hfit
    refine WP.of_execWithin hz₁ ?_
    have kp : ∀ r ∈ [fk, fj, tAk, tlen], z₁.regs r = y.regs r := by
      intro r hr
      exact hz₁.regs_eq (slotCode_preserves r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kp
    obtain ⟨k1, k2, k3, k4⟩ := kp
    have hlay₂ : Lay x N s f z₁ :=
      hy.lay.exec hz₁ fun r hr => slotCode_preserves r (List.mem_append_left _ hr)
    wram_exec [k2, hj, hlay₂.r_one]
    refine ⟨by unfold slotBodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · lay_step
    · wram_simp [k1, hy.r_fk]
    · wram_simp [k3, hy.r_tAk]
    · wram_simp [k4, hy.r_tlen]
    · wram_simp [hzF]
    · intro c hc
      wram_simp
      rw [hzm c hc]
      exact hy.mem c hc
    · rw [hsucc]
      refine hzout.frame (fun i hi => ?_) fun c _ => by wram_simp
      simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-! ### One level -/

/-- **One level.** With a state `st` at `y` (`StateAt`, below the frontier `F`), the level
`k < N` in `fk` and `found = 0`, the program records `findAt st k` (`FoundAt`) within
`levelCodeTime N s` instructions; the frontier ends at `F` and memory below `F` is unchanged. -/
theorem levelCode_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72)
    {st : SchreierSims.State N} {F k : ℕ} (hlay : Lay x N s f y)
    (hst : StateAt w y.mem f s st F) (hk : k < N) (hfk : y.regs fk = k)
    (hF : y.regs frontier = F) (hfound : y.regs found = 0) (hfit : Fits w (F + pairAlloc N)) :
    ∃ z, ExecWithin w levelCode y z (levelCodeTime N s) ∧ z.regs frontier = F ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      FoundAt w f s F ((findAt st k).map fun p => (k, p)) z := by
  have hfr := hst.fr
  have htA := tAd_lt_permBase (f := f) (s := s) hk
  have htAd : tBA f N s + k * tStr N = tAd f N s k := rfl
  have hfa : Fits w (k * tStr N) := hfit.of_le (by unfold tAd at htA; omega)
  have hfb : Fits w (tAd f N s k) := hfit.of_le (by omega)
  unfold levelCode
  wram_exec [hfk, hlay.r_tSt, hlay.r_tB, htAd, hst.gens_len k hk]
  refine WP.name fun y₁ hy₁ => ?_
  have hfj₁ : y₁.regs fj = 0 := by subst hy₁; wram_simp
  have hI₁ : SlotInv w x N s f st k F y 0 y₁ := by
    subst hy₁
    refine ⟨by lay_step, by wram_simp [hfk], by wram_simp, by wram_simp, by wram_simp [hF],
      fun c _ => by wram_simp, ⟨fun _ => by wram_simp [hfound], fun k' τ' σ' h => by simp at h⟩⟩
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (index := fj) (limit := nn) (body := slotBody)
      (SlotInv w x N s f st k F y) (fun y' hy' => hy'.lay.r_nn)
      (fun y' hy' hlt => slotBody_step hst hk hfit y' hy' hlt)
      (by rw [hfj₁]; exact Nat.zero_le _) (by rw [hfj₁]; exact hI₁)
  rw [hfj₁, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  refine ⟨by unfold levelCodeTime; omega, hzI.r_fr, fun c hc => hzI.mem c hc, ?_⟩
  rw [findAt_eq]
  exact hzI.out

/-! ### The loop over the levels -/

/-- **The invariant of the loop over the levels** after `k` levels, from the data `y₀` with the
frontier `F`. -/
structure LevelInv (w : ℕ) (x : Data 72) (N s f : ℕ) (st : SchreierSims.State N) (F : ℕ)
    (y₀ : Data 72) (k : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_fr : y.regs frontier = F
  mem : ∀ c < F, y.mem c = y₀.mem c
  out : FoundAt w f s F
    ((List.range k).findSome? fun k' => (findAt st k').map fun p => (k', p)) y

/-- The registers that a level does not write. -/
theorem levelCode_preserves :
    ∀ r ∈ layRegs ++ [fk, plen, pwr, go], levelCode.Preserves r := by
  decide

/-- **One level of the loop.** -/
theorem levelBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {st : SchreierSims.State N} {F : ℕ}
    {y₀ : Data 72} (hst : StateAt w y₀.mem f s st F) (hfit : Fits w (F + pairAlloc N))
    (y : Data 72) (hy : LevelInv w x N s f st F y₀ (y.regs fk) y) (hlt : y.regs fk < N) :
    ∃ z, ExecWithin w levelBody y z (levelBodyTime N s) ∧
      LevelInv w x N s f st F y₀ (y.regs fk + 1) z ∧ z.regs fk = y.regs fk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs fk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hst' : StateAt w y.mem f s st F := hst.mono_mem fun c hc => hy.mem c hc
  have hsucc := findSome?_range_succ (fun k' => (findAt st k').map fun p => (k', p)) k
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hfi : Fits w (k + 1) := hfit.of_le (by
    have : N ≤ N * N + 1 := by nlinarith
    unfold slotPA at hlo; omega)
  cases hr : (List.range k).findSome? fun k' => (findAt st k').map fun p => (k', p) with
  | some p =>
    obtain ⟨k', τ', σ'⟩ := p
    have hfd : y.regs found = 1 := (hy.out.on_some k' τ' σ' (by rw [hr])).1
    rw [hr, Option.some_or] at hsucc
    unfold levelBody
    wram_exec [hfd, hy.lay.r_zero, hk, hy.lay.r_one]
    refine ⟨by unfold levelBodyTime; omega, ⟨?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · have := hy.lay; lay_step
    · wram_simp [hy.r_fr]
    · intro c hc
      wram_simp
      exact hy.mem c hc
    · rw [hsucc]
      have hout := hy.out
      rw [hr] at hout
      refine hout.frame (fun i hi => ?_) fun c _ => by wram_simp
      simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp [hfd]
  | none =>
    have hfd : y.regs found = 0 := hy.out.on_none hr
    rw [hr, Option.none_or] at hsucc
    unfold levelBody
    wram_exec [hfd, hy.lay.r_zero]
    obtain ⟨z₁, hz₁, hzF, hzm, hzout⟩ := levelCode_exec y (st := st) (F := F) (k := k)
      hy.lay hst' hlt hk hy.r_fr hfd hfit
    refine WP.of_execWithin hz₁ ?_
    have k1 : z₁.regs fk = y.regs fk := hz₁.regs_eq (levelCode_preserves fk (by decide))
    have hlay₂ : Lay x N s f z₁ :=
      hy.lay.exec hz₁ fun r hr => levelCode_preserves r (List.mem_append_left _ hr)
    wram_exec [k1, hk, hlay₂.r_one]
    refine ⟨by unfold levelBodyTime; omega, ⟨?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · lay_step
    · wram_simp [hzF]
    · intro c hc
      wram_simp
      rw [hzm c hc]
      exact hy.mem c hc
    · rw [hsucc]
      refine hzout.frame (fun i hi => ?_) fun c _ => by wram_simp
      simp only [foundRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-- The registers that the search does not write. -/
theorem findPairCode_preserves :
    ∀ r ∈ layRegs ++ [plen, pwr, go], findPairCode.Preserves r := by
  decide

/-- **The search** (refines `findPair`). With a state `st` at `y` (`StateAt`, below the frontier
`F`) and `F + pairAlloc N` fitting a word, the program records `findPair st` (`FoundAt`: `found`,
and for a found pair its level and the pointers and indices of `τ` and `σ`) within
`findPairTime N s` instructions; the frontier ends at `F` and memory below `F` is unchanged. -/
theorem findPairCode_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72)
    {st : SchreierSims.State N} {F : ℕ} (hlay : Lay x N s f y)
    (hst : StateAt w y.mem f s st F) (hF : y.regs frontier = F)
    (hfit : Fits w (F + pairAlloc N)) :
    ∃ z, ExecWithin w findPairCode y z (findPairTime N s) ∧ z.regs frontier = F ∧
      (∀ c < F, z.mem c = y.mem c) ∧ FoundAt w f s F (findPair st) z := by
  unfold findPairCode
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hfk₁ : y₁.regs fk = 0 := by subst hy₁; wram_simp
  have hI₁ : LevelInv w x N s f st F y 0 y₁ := by
    subst hy₁
    refine ⟨by lay_step, by wram_simp [hF], fun c _ => by wram_simp,
      ⟨fun _ => by wram_simp, fun k' τ' σ' h => by simp at h⟩⟩
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (index := fk) (limit := nn) (body := levelBody)
      (LevelInv w x N s f st F y) (fun y' hy' => hy'.lay.r_nn)
      (fun y' hy' hlt => levelBody_step hst hfit y' hy' hlt)
      (by rw [hfk₁]; exact Nat.zero_le _) (by rw [hfk₁]; exact hI₁)
  rw [hfk₁, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  exact ⟨by unfold findPairTime; omega, hzI.r_fr, fun c hc => hzI.mem c hc, hzI.out⟩

/-- The search time in closed form. -/
theorem findPairTime_eq (N s : ℕ) :
    findPairTime N s =
      N * (N * ((N * N + s) * (16 * N * N + 57 * N + 42) + 17) + 12) + 4 := by
  unfold findPairTime levelBodyTime levelCodeTime slotBodyTime slotCodeTime tauBodyTime pairTime
    siftTime siftBodyTime
  ring

end SchreierSimsW

end ShortestVectorLIP.WordRAM
