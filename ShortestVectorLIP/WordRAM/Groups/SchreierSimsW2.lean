import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW1

/-!
# Schreier–Sims on the word RAM, part 2: sifting

The membership test of the Schreier–Sims algorithm ([Knu91, Sec. 1]; `Algorithm/SchreierSims.lean`)
sifts a permutation `π` through the levels `m - 1, …, 0`: at level `k`, with `j = π k`, it fails at
an empty slot `σ_{kj}` and otherwise continues with `σ_{kj}⁻¹ * π`. This file is its word-RAM
(Level W) counterpart, refining `SchreierSims.sift` exactly. It proves no numbered lemma of the
paper.

## The program

`siftCode` (in the register file of `Groups/SchreierSimsW1.lean`): the permutation `π` at `cur`
(`PermAt`), the number of levels `m ≤ N` in `mlev`, the slot tables at `slotP`, `slotI`
(`SlotsAt`). It reserves the used array (`N` cells) at the frontier `F` (`usedA = F`), then runs
`m` levels (`siftBody`, one per value of `sl`), each computing the inverse of the slot
(`PermInv`) and the residue (`PermMul`) at the frontier. It sets `ok` to `1` exactly when the
sift succeeds, and then the cell `F + k` holds the index of the slot used at level `k`.

## Main results

* `siftBody_step`: one level refines `siftStep` (the loop invariant `SiftInv`, in terms of
  `siftPart`).
* `siftCode_exec`: the program refines `sift` (`sift_eq_siftPart`), within
  `siftTime N = N (16 N + 48) + 6` instructions and `siftAlloc N = N + 2 (N + 1) N` cells;
  memory below `F` is unchanged.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace SchreierSimsW

open Algorithm Algorithm.SchreierSims

/-! ### The program -/

/-- One level `mlev - 1 - sl` of sifting, while `ok = 1`: with `j = cur (level)`, clear `ok` at
an empty slot, and otherwise record the index of the slot and replace `cur` by the residue. -/
def siftBody : Code .standard 72 := ram[
  if ok = one then [
    rlev ← mlev - sl; rlev ← rlev - one; ra ← cur + one; ra ← ra + rlev; rj ← *ra;
    ra ← rlev * nn; ra ← ra + rj; rt ← slotP + ra; rq ← *rt;
    if rq = zero then [ ok ← zero ] else [
      rt ← slotI + ra; rt ← *rt; ra ← usedA + rlev; *ra ← rt;
      bPa ← rq; bFr ← frontier; ⟪PermInv.program.rename bank⟫; frontier ← bFr;
      bPa ← bRes; bPb ← cur; bFr ← frontier; ⟪PermMul.program.rename bank⟫;
      frontier ← bFr; cur ← bRes ] ]
  else [ ok ← ok ];
  sl ← sl + one ]

/-- All levels. -/
def siftLoop : Code .standard 72 := .loop (.lt sl mlev) siftBody

/-- Reserve the used array at the frontier and sift. -/
def siftCode : Code .standard 72 := ram[
  usedA ← frontier; frontier ← frontier + nn; ok ← one; sl ← #0; ⟪siftLoop⟫ ]

/-- The instruction bound of one level, for degree `N`. -/
def siftBodyTime (N : ℕ) : ℕ := 16 * N + 46

/-- The instruction bound of a sift, for degree `N`. -/
def siftTime (N : ℕ) : ℕ := N * (siftBodyTime N + 2) + 6

/-- The cells used by a sift above its frontier, for degree `N`. -/
def siftAlloc (N : ℕ) : ℕ := N + 2 * (N + 1) * N

/-- The sift time in closed form. -/
theorem siftTime_eq (N : ℕ) : siftTime N = N * (16 * N + 48) + 6 := by
  unfold siftTime siftBodyTime
  ring

/-! ### The loop invariant -/

/-- The registers that sifting reads and never writes: the number of levels `m`, the used array
at `F`, the degree and the slot tables of `y₀`, and the constants. -/
structure SiftRegs (y₀ : Data 72) (N m F : ℕ) (y : Data 72) : Prop where
  r_mlev : y.regs mlev = m
  r_used : y.regs usedA = F
  r_nn : y.regs nn = N
  r_slotP : y.regs slotP = y₀.regs slotP
  r_slotI : y.regs slotI = y₀.regs slotI
  r_zero : y.regs zero = 0
  r_one : y.regs one = 1

/-- The registers of `SiftRegs`. -/
def siftRegs : List (Fin 72) := [mlev, usedA, nn, slotP, slotI, zero, one]

/-- `SiftRegs` survives a program that does not write its registers. -/
theorem SiftRegs.exec {w T : ℕ} {c : Code .standard 72} {y₀ y z : Data 72} {N m F : ℕ}
    (h : SiftRegs y₀ N m F y) (he : ExecWithin w c y z T)
    (hc : ∀ r ∈ siftRegs, c.Preserves r) : SiftRegs y₀ N m F z := by
  simp only [siftRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  exact ⟨(he.regs_eq h1).trans h.r_mlev, (he.regs_eq h2).trans h.r_used,
    (he.regs_eq h3).trans h.r_nn, (he.regs_eq h4).trans h.r_slotP,
    (he.regs_eq h5).trans h.r_slotI, (he.regs_eq h6).trans h.r_zero,
    (he.regs_eq h7).trans h.r_one⟩

/-- A level does not write the registers of `SiftRegs`. -/
theorem siftBody_preserves : ∀ r ∈ siftRegs, siftBody.Preserves r := by decide

/-- **The state of the sifting loop** after `i` levels, from the data `y₀`, for the slots `slot`,
the permutation `π`, `m` levels and the start frontier `F` (the used array at `F`): the frontier,
memory below `F`, the footprint of `cur` (below `F` or above the used array), and the state
`siftPart slot m π i`: `ok = 0` after a failure, and otherwise `ok = 1`, the residue at `cur` and
the indices of the slots used at the cells of their levels. -/
structure SiftState (w : ℕ) (y₀ : Data 72) {N : ℕ}
    (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (π : Equiv.Perm (Fin N)) (m F : ℕ)
    (i : ℕ) (y : Data 72) : Prop where
  fr_lo : F + N ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ F + N + 2 * (N + 1) * i
  mem : ∀ c < F, y.mem c = y₀.mem c
  cur_fp : y.regs cur + 1 + N ≤ F ∨ F + N ≤ y.regs cur
  on_none : siftPart slot m π i = none → y.regs ok = 0
  on_some : ∀ ρ l, siftPart slot m π i = some (ρ, l) →
    y.regs ok = 1 ∧ PermAt w y.mem (y.regs cur) ρ (y.regs frontier) ∧
      ∀ t (ht : t < l.length), y.mem (F + (m - i) + t) = l[t].2

/-- **One level**, on the state of the loop. -/
theorem siftBody_state {w : ℕ} {y₀ : Data 72} {N f s : ℕ}
    {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)} {π : Equiv.Perm (Fin N)} {m F : ℕ}
    (hslots : SlotsAt w y₀.mem f s slot F) (hFb : permBase f N s ≤ F)
    (hP : y₀.regs slotP = slotPA f N s) (hI : y₀.regs slotI = slotIA f N s) (hmN : m ≤ N)
    (hfit : Fits w (F + siftAlloc N)) (y : Data 72) {i : ℕ} (hi : y.regs sl = i)
    (hr : SiftRegs y₀ N m F y) (hy : SiftState w y₀ slot π m F i y) (hlt : i < m) :
    ∃ z, ExecWithin w siftBody y z (siftBodyTime N) ∧ SiftState w y₀ slot π m F (i + 1) z ∧
      z.regs sl = i + 1 := by
  have hm := hr.r_mlev
  have hU := hr.r_used
  have hnn := hr.r_nn
  have hsP : y.regs slotP = slotPA f N s := hr.r_slotP.trans hP
  have hsI : y.regs slotI = slotIA f N s := hr.r_slotI.trans hI
  have hz := hr.r_zero
  have ho := hr.r_one
  have hF1 := hy.fr_lo
  have hF2 := hy.fr_hi
  have hDi : 2 * (N + 1) * (i + 1) = 2 * (N + 1) * i + 2 * (N + 1) := Nat.mul_succ _ _
  have hDN : 2 * (N + 1) * (i + 1) ≤ 2 * (N + 1) * N := Nat.mul_le_mul_left _ (by omega)
  have hsa : siftAlloc N = N + 2 * (N + 1) * N := rfl
  have hlay := layout_order f N s
  have hslots' : SlotsAt w y.mem f s slot F := hslots.mono_mem hFb fun c hc => hy.mem c hc
  have hfi1 : Fits w (i + 1) := hfit.of_le (by omega)
  cases hpart : siftPart slot m π i with
  | none =>
    have hok := hy.on_none hpart
    unfold siftBody
    wram_exec [hok, ho, hi]
    refine ⟨by unfold siftBodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp; omega
    · wram_simp; omega
    · intro c hc
      wram_simp
      exact hy.mem c hc
    · wram_simp
      exact hy.cur_fp
    · intro _
      wram_simp [hok]
    · intro ρ l h
      simp only [siftPart, hpart, siftStep_none] at h
      cases h
  | some p =>
    obtain ⟨ρ, l⟩ := p
    obtain ⟨hok, hρ, hused⟩ := hy.on_some ρ l hpart
    have hll := length_of_siftPart_eq_some hpart
    obtain ⟨C, hC⟩ : ∃ C, y.regs cur = C := ⟨_, rfl⟩
    obtain ⟨Fc, hFc⟩ : ∃ Fc, y.regs frontier = Fc := ⟨_, rfl⟩
    rw [hC, hFc] at hρ
    rw [hFc] at hF1 hF2
    have hcurfp := hy.cur_fp
    rw [hC] at hcurfp
    have hρ1 := hρ.1
    have hlevN : m - 1 - i < N := by omega
    have hlev : m - i - 1 = m - 1 - i := by omega
    have hread : y.mem (C + 1 + (m - 1 - i)) = (ρ ⟨m - 1 - i, hlevN⟩ : ℕ) :=
      hρ.2.2 ⟨m - 1 - i, hlevN⟩
    have hjN : (ρ ⟨m - 1 - i, hlevN⟩ : ℕ) < N := (ρ ⟨m - 1 - i, hlevN⟩).2
    have happ : app ρ (m - 1 - i) = (ρ ⟨m - 1 - i, hlevN⟩ : ℕ) := app_of_lt ρ hlevN
    have hcl := cell_lt hlevN hjN
    have hcP := slotPA_cell_lt (f := f) (s := s) hlevN hjN
    have hcI := slotIA_cell_lt (f := f) (s := s) hlevN hjN
    have hCf : Fits w (C + 1 + (m - 1 - i)) := hfit.of_le (by omega)
    have hfa : Fits w ((m - 1 - i) * N + (ρ ⟨m - 1 - i, hlevN⟩ : ℕ)) := hfit.of_le (by omega)
    have hfb : Fits w (slotPA f N s + ((m - 1 - i) * N + (ρ ⟨m - 1 - i, hlevN⟩ : ℕ))) :=
      hfit.of_le (by omega)
    cases hs : slot (m - 1 - i) (ρ ⟨m - 1 - i, hlevN⟩ : ℕ) with
    | none =>
      have hcell := hslots'.none_cell _ hlevN _ hjN hs
      unfold siftBody
      wram_exec [hok, ho, hi, hm, hC, hlev, hread, hnn, hsP, hcell, hz]
      refine ⟨by unfold siftBodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp [hFc]; omega
      · wram_simp [hFc]; omega
      · intro c hc
        wram_simp
        exact hy.mem c hc
      · wram_simp [hC]
        exact hcurfp
      · intro _
        wram_simp
      · intro ρ' l' h
        simp only [siftPart, hpart, siftStep_some_of_none (happ ▸ hs)] at h
        cases h
    | some e =>
      obtain ⟨hpos, hpe, hidx⟩ := hslots'.some_cell _ hlevN _ hjN e hs
      have hne : y.mem (slotPA f N s + ((m - 1 - i) * N + (ρ ⟨m - 1 - i, hlevN⟩ : ℕ))) ≠ 0 := by
        omega
      have hfU : Fits w (F + (m - 1 - i)) := hfit.of_le (by omega)
      have hfI : Fits w (slotIA f N s + ((m - 1 - i) * N + (ρ ⟨m - 1 - i, hlevN⟩ : ℕ))) :=
        hfit.of_le (by omega)
      unfold siftBody
      wram_exec [hok, ho, hi, hm, hC, hlev, hread, hnn, hsP, hsI, hz, hne, hidx, hU, hFc]
      refine WP.name fun y₁ hy₁ => ?_
      obtain ⟨Pq, hPq⟩ : ∃ Pq,
          y.mem (slotPA f N s + ((m - 1 - i) * N + (ρ ⟨m - 1 - i, hlevN⟩ : ℕ))) = Pq :=
        ⟨_, rfl⟩
      rw [hPq] at hpe hpos hne
      have hpe1 := hpe.1.1
      have e₁ : y₁.regs bFr = Fc := by subst hy₁; wram_simp
      have e₂ : y₁.regs bPa = Pq := by subst hy₁; wram_simp [hPq]
      have em₁ : y₁.mem = Function.update y.mem (F + (m - 1 - i)) e.2 := by
        subst hy₁; wram_simp
      have hm₁ : ∀ c < Fc, c ≠ F + (m - 1 - i) → y₁.mem c = y.mem c := by
        intro c _ hc
        rw [em₁, Function.update_of_ne hc]
      have hinvA : PermAt w y₁.mem (y₁.regs bPa) e.1 Fc := by
        rw [e₂]
        exact (hpe.1.frame fun c hc₁ hc₂ => hm₁ c (by omega) (by omega)).mono (by omega)
      have hfInv : Fits w (Fc + PermInv.alloc N) := hfit.of_le (by unfold PermInv.alloc; omega)
      wram_call (PermInv.exec (y₁.comap bank) (f := Fc) (σ := e.1) e₁ hinvA hfInv)
        renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -⟩, hout₂⟩
      have r₂ : y₂.regs bRes = Fc := hres₂
      obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
      have hP₂' : PermAt w y₂.mem Fc e.1⁻¹ F₂ := by rw [← hF₂]; exact hP₂
      have hhi₂' : F₂ ≤ Fc + (N + 1) := by rw [← hF₂]; exact hhi₂
      have hlo₂ : Fc + 1 + N ≤ F₂ := hP₂'.1
      have c₂ : y₂.regs cur = C := by
        rw [hout₂ cur (bank_ne (by decide))]; subst hy₁; wram_simp [hC]
      have o₂ : y₂.regs ok = 1 := by
        rw [hout₂ ok (bank_ne (by decide))]; subst hy₁; wram_simp [hok]
      wram_exec [r₂, hF₂, c₂]
      refine WP.name fun y₃ hy₃ => ?_
      have e₃ : y₃.regs bFr = F₂ := by subst hy₃; wram_simp
      have e₄ : y₃.regs bPa = Fc := by subst hy₃; wram_simp [r₂]
      have e₅ : y₃.regs bPb = C := by subst hy₃; wram_simp [c₂]
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      have o₃ : y₃.regs ok = 1 := by subst hy₃; wram_simp [o₂]
      have s₃ : y₃.regs sl = i := by
        subst hy₃; wram_simp; rw [hout₂ sl (bank_ne (by decide))]; subst hy₁; wram_simp [hi]
      have hcurA : PermAt w y₃.mem (y₃.regs bPb) ρ F₂ := by
        rw [e₅, em₃]
        refine (hρ.frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [hmem₂ c (by omega)]
        exact hm₁ c (by omega) (by rcases hcurfp with h | h <;> omega)
      have hinvB : PermAt w y₃.mem (y₃.regs bPa) e.1⁻¹ F₂ := by
        rw [e₄, em₃]; exact hP₂'
      have hfMul : Fits w (F₂ + PermMul.alloc N) := hfit.of_le (by unfold PermMul.alloc; omega)
      wram_call (PermMul.exec (y₃.comap bank) (f := F₂) (σ := e.1⁻¹) (τ := ρ) e₃ hinvB hcurA
          hfMul)
        renamed bank_injective with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
      have r₄ : y₄.regs bRes = F₂ := hres₄
      obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
      have hP₄' : PermAt w y₄.mem F₂ (e.1⁻¹ * ρ) F₄ := by rw [← hF₄]; exact hP₄
      have hhi₄' : F₄ ≤ F₂ + (N + 1) := by rw [← hF₄]; exact hhi₄
      have hlo₄ : F₂ + 1 + N ≤ F₄ := hP₄'.1
      have o₄ : y₄.regs ok = 1 := by rw [hout₄ ok (bank_ne (by decide)), o₃]
      have s₄ : y₄.regs sl = i := by rw [hout₄ sl (bank_ne (by decide)), s₃]
      have one₄ : y₄.regs one = 1 := by
        rw [hout₄ one (bank_ne (by decide))]
        subst hy₃
        wram_simp
        rw [hout₂ one (bank_ne (by decide))]
        subst hy₁
        wram_simp [ho]
      have m₄ : ∀ c < Fc, c ≠ F + (m - 1 - i) → y₄.mem c = y.mem c := by
        intro c hc hc'
        rw [hmem₄ c (by omega), em₃, hmem₂ c hc, hm₁ c hc hc']
      have m₄U : y₄.mem (F + (m - 1 - i)) = e.2 := by
        rw [hmem₄ _ (by omega), em₃, hmem₂ _ (by omega), em₁, Function.update_self]
      wram_exec [r₄, hF₄, s₄, one₄]
      refine ⟨by unfold siftBodyTime PermInv.time PermMul.time; omega,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp; omega
      · wram_simp; omega
      · intro c hc
        wram_simp
        rw [m₄ c (by omega) (by omega)]
        exact hy.mem c hc
      · wram_simp; omega
      · intro h
        simp only [siftPart, hpart, siftStep_some_of_some (happ ▸ hs)] at h
        cases h
      · intro ρ' l' h
        simp only [siftPart, hpart, siftStep_some_of_some (happ ▸ hs), Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by wram_simp [o₄], by wram_simp; exact hP₄', fun t ht => ?_⟩
        wram_simp
        rcases t with _ | t
        · rw [show F + (m - (i + 1)) + 0 = F + (m - 1 - i) by omega, m₄U]
          rfl
        · rw [List.length_cons] at ht
          have := hused t (by omega)
          rw [show F + (m - (i + 1)) + (t + 1) = F + (m - i) + t by omega,
            m₄ _ (by omega) (by omega), this]
          rfl

/-- **One level**, on the invariant `SiftRegs ∧ SiftState` of the loop. -/
theorem siftBody_step {w : ℕ} {y₀ : Data 72} {N f s : ℕ}
    {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)} {π : Equiv.Perm (Fin N)} {m F : ℕ}
    (hslots : SlotsAt w y₀.mem f s slot F) (hFb : permBase f N s ≤ F)
    (hP : y₀.regs slotP = slotPA f N s) (hI : y₀.regs slotI = slotIA f N s) (hmN : m ≤ N)
    (hfit : Fits w (F + siftAlloc N)) (y : Data 72)
    (hy : SiftRegs y₀ N m F y ∧ SiftState w y₀ slot π m F (y.regs sl) y) (hlt : y.regs sl < m) :
    ∃ z, ExecWithin w siftBody y z (siftBodyTime N) ∧
      (SiftRegs y₀ N m F z ∧ SiftState w y₀ slot π m F (y.regs sl + 1) z) ∧
        z.regs sl = y.regs sl + 1 := by
  obtain ⟨z, hz, hs, hsl⟩ :=
    siftBody_state hslots hFb hP hI hmN hfit y rfl hy.1 hy.2 hlt
  exact ⟨z, hz, ⟨hy.1.exec hz siftBody_preserves, hs⟩, hsl⟩

/-- **Sifting** (refines `sift`). With the slot tables of `slot` below the frontier `F`
(`SlotsAt`, `F` at or above the permutations of the layout), a permutation `π` at `cur` below `F`,
`m ≤ N` levels in `mlev`, and `F + siftAlloc N` fitting a word, the program reserves the used
array at `F` (`usedA`) and sets `ok` to `0` if `sift slot m π = none`, and to `1` with the index of
the slot used at level `k` in the cell `F + k` otherwise, within `siftTime N` instructions. The
frontier ends in `[F + N, F + siftAlloc N]`; memory below `F` is unchanged. -/
theorem siftCode_exec {w : ℕ} (y : Data 72) {N f s : ℕ}
    {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)} {π : Equiv.Perm (Fin N)} {m F : ℕ}
    (hslots : SlotsAt w y.mem f s slot F) (hFb : permBase f N s ≤ F)
    (hπ : PermAt w y.mem (y.regs cur) π F) (hm : y.regs mlev = m) (hmN : m ≤ N)
    (hF : y.regs frontier = F) (hnn : y.regs nn = N) (hP : y.regs slotP = slotPA f N s)
    (hI : y.regs slotI = slotIA f N s) (hz : y.regs zero = 0) (ho : y.regs one = 1)
    (hfit : Fits w (F + siftAlloc N)) :
    ∃ z, ExecWithin w siftCode y z (siftTime N) ∧ z.regs usedA = F ∧
      F + N ≤ z.regs frontier ∧ z.regs frontier ≤ F + siftAlloc N ∧
      (∀ c < F, z.mem c = y.mem c) ∧ (sift slot m π = none → z.regs ok = 0) ∧
      ∀ l, sift slot m π = some l →
        z.regs ok = 1 ∧ ∀ t (ht : t < l.length), z.mem (F + t) = l[t].2 := by
  have hsa : siftAlloc N = N + 2 * (N + 1) * N := rfl
  have hfN : Fits w (F + N) := hfit.of_le (by omega)
  have hπ1 := hπ.1
  unfold siftCode
  wram_exec [hF, hnn, ho]
  refine WP.name fun y₁ hy₁ => ?_
  have hsl₁ : y₁.regs sl = 0 := by subst hy₁; wram_simp
  have hR₁ : SiftRegs y N m F y₁ := by
    subst hy₁
    exact ⟨by wram_simp [hm], by wram_simp, by wram_simp [hnn], by wram_simp, by wram_simp,
      by wram_simp [hz], by wram_simp [ho]⟩
  have hS₁ : SiftState w y slot π m F 0 y₁ := by
    subst hy₁
    refine ⟨by wram_simp; omega, by wram_simp; omega, fun c _ => by wram_simp,
      by wram_simp; omega, fun h => by simp [siftPart] at h, fun ρ l h => ?_⟩
    simp only [siftPart, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by wram_simp, by wram_simp; exact hπ.mono (by omega), fun t ht => ?_⟩
    simp at ht
  obtain ⟨z, hz', ⟨hzR, hzS⟩, hzsl⟩ :=
    ExecWithin.loop_count (index := sl) (limit := mlev) (body := siftBody)
      (fun i y' => SiftRegs y N m F y' ∧ SiftState w y slot π m F i y')
      (fun y' hy' => hy'.1.r_mlev)
      (fun y' hy' hlt => siftBody_step hslots hFb hP hI hmN hfit y' hy' hlt)
      (by omega) ⟨hR₁, by rw [hsl₁]; exact hS₁⟩
  rw [hsl₁, Nat.sub_zero] at hz'
  refine WP.of_execWithin hz' ?_
  have hpart := sift_eq_siftPart slot m π
  refine ⟨?_, hzR.r_used, hzS.fr_lo, ?_, fun c hc => hzS.mem c hc, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (siftBodyTime N + 2) hmN
    unfold siftTime
    omega
  · have := hzS.fr_hi
    have := Nat.mul_le_mul_left (2 * (N + 1)) hmN
    omega
  · intro h
    rw [hpart] at h
    exact hzS.on_none (Option.map_eq_none_iff.1 h)
  · intro l h
    rw [hpart] at h
    obtain ⟨⟨ρ, l'⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, -, h3⟩ := hzS.on_some ρ l' hp
    refine ⟨h1, fun t ht => ?_⟩
    have := h3 t ht
    rwa [Nat.sub_self, Nat.add_zero] at this

end SchreierSimsW

end ShortestVectorLIP.WordRAM
