import ShortestVectorLIP.WordRAM.IQS.ProjOut

/-!
# [IQS18] on the word RAM, XV: the rows of the output projector

The rows of `ProjOutW.program` (`ProjOut.lean`) and its specification. Row `j` is the projection
`projF 1 V eⱼ` of the unit vector `eⱼ` onto the span of the basis list `V = bareiss.basisList L` (`ProjW`), and by
`projF_one_basisList_single_row` (`CanonProj.lean`, plan CV5) the rows form the projector
`iqsProjMatrix (iqsBasisMatrix bareiss L)`. It proves no numbered lemma of the paper.

## Main results

* `ProjOutW.body_exec`: one row, under the invariant `RowInv` (the rows `< j` in the table, their rationals above
  the frontier `F₀` at the start of the loop, `RatAbove`; memory below `F₀` outside the rows unchanged).
* `ProjOutW.exec`, `ProjOutW.exec_rename`: the projector (`MatAt`), within `time n |L| β` instructions and
  `alloc n |L| β` cells.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace ProjOutW

/-- Raising the bound keeps a list of vectors valid. -/
theorem vecListAt_mono {w : ℕ} {m : ℕ → ℕ} {p n k f f' : ℕ} {V : Fin n → Fin k → ℚ} (h : VecListAt w m p V f)
    (hf : f ≤ f') : VecListAt w m p V f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun j => (h.2.2.2 j).mono hf⟩

/-- The invariant of the rows after `j` rounds, from the data `x₀` at the start of the loop: the table at `T`, the
frontier `F₀` at the start of the loop, at most `A` cells per round. The rationals of the rows `r < j` lie above
`F₀` (`RatAbove`), and memory below `F₀` outside the rows is that of `x₀`. -/
def RowInv (w : ℕ) {n : ℕ} (V : List (Fin n → ℚ)) (x₀ : Data 176) (T F₀ A : ℕ) (j : ℕ) (y : Data 176) : Prop :=
  (∀ q : Fin 176, 160 ≤ q.val → q ≠ frontier → q ≠ rowp → q ≠ jj → q ≠ t → y.regs q = x₀.regs q) ∧
  y.regs rowp = T + 2 + j * n ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * A ∧
  (∀ a < F₀, ¬(T + 2 ≤ a ∧ a < T + 2 + j * n) → y.mem a = x₀.mem a) ∧
  ∀ r : Fin n, r.val < j → ∀ i : Fin n,
    RatAbove w y.mem (y.mem (T + 2 + (r.val * n + i.val))) (Algorithm.projF 1 V (Pi.single r 1) i) F₀
      (y.regs frontier)

set_option maxHeartbeats 4000000 in
/-- **One row.** Under `RowInv` after `j < n` rounds, with the rational `0` at `Z`, `1` at `O`, the identity at
`G`, the vector `U` (all pointers at `Z`) and the list `V` (`VecListAt`) below `U`, and the table at `T` above `U`
and below `F₀`, `body` writes `projF 1 V eⱼ` (`ProjW`), copies its pointers into row `j`, and re-establishes
`RowInv` after `j + 1` rounds, within `projT n β + 7 n + 30` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 176) {n : ℕ} {V : List (Fin n → ℚ)}
    {β Z O G U PV T F₀ : ℕ}
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2) (hone : x₀.regs one = 1)
    (hnn : x₀.regs nn = n) (hz : x₀.regs pz = Z) (ho : x₀.regs po = O) (hG : x₀.regs pG = G)
    (hU : x₀.regs pU = U) (hV : x₀.regs pV = PV)
    (hZ : RatAt w x₀.mem Z 0 U) (hO : RatAt w x₀.mem O 1 U)
    (hGm : MatAt w x₀.mem G (1 : Matrix (Fin n) (Fin n) ℚ) U) (hVl : VecListAt w x₀.mem PV V.get U)
    (hUn : x₀.mem U = n) (hUz : ∀ i < n, x₀.mem (U + 1 + i) = Z)
    (hUT : U + n + 1 ≤ T) (hTF : T + 2 + n * n ≤ F₀)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hk : V.length ≤ n)
    (h1b : ∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ β)
    (heb : ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ β)
    (hfit : Fits w (F₀ + n * projA n β))
    (y : Data 176) (hy : RowInv w V x₀ T F₀ (projA n β) (y.regs jj) y) (hlt : y.regs jj < n) :
    ∃ z, ExecWithin w body y z (projT n β + 7 * n + 30) ∧
      RowInv w V x₀ T F₀ (projA n β) (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hrow, hlo, hhi, hmem, hrows⟩ := hy
  obtain ⟨Fj, hFj⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFj] at hlo hhi hrows
  obtain ⟨A, hAd⟩ : ∃ A, projA n β = A := ⟨_, rfl⟩
  rw [hAd] at hhi hfit
  have r₀ : ∀ q : Fin 176, 160 ≤ q.val → q ≠ frontier → q ≠ rowp → q ≠ jj → q ≠ t → y.regs q = x₀.regs q := hregs
  have r_pU : y.regs pU = U := by rw [r₀ pU (by decide) (by decide) (by decide) (by decide) (by decide), hU]
  have r_one : y.regs one = 1 := by rw [r₀ one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_nn : y.regs nn = n := by rw [r₀ nn (by decide) (by decide) (by decide) (by decide) (by decide), hnn]
  have r_pz : y.regs pz = Z := by rw [r₀ pz (by decide) (by decide) (by decide) (by decide) (by decide), hz]
  have r_po : y.regs po = O := by rw [r₀ po (by decide) (by decide) (by decide) (by decide) (by decide), ho]
  have r_pG : y.regs pG = G := by rw [r₀ pG (by decide) (by decide) (by decide) (by decide) (by decide), hG]
  have r_pV : y.regs pV = PV := by rw [r₀ pV (by decide) (by decide) (by decide) (by decide) (by decide), hV]
  have r_beta : y.regs beta = radix w := by
    rw [r₀ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by
    rw [r₀ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  have hPA : ProjW.alloc n V.length β β ≤ A := hAd ▸ projAlloc_le hk
  have hPT : ProjW.time n V.length β β ≤ projT n β := projTime_le hk
  have hjn : j * n + n ≤ n * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  have hjA : j * A + A ≤ n * A := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  have h1 : Fits w 1 := fits_one (by omega)
  have hfU : Fits w (U + 1) := hfit.of_le (by omega)
  have hfUj : Fits w (U + 1 + j) := hfit.of_le (by omega)
  -- `U` holds `e_j`
  unfold body
  wram_exec [r_pU, r_one, hj, r_po, r_pG, r_pV, r_beta, r_half, hFj]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update y.mem (U + 1 + j) O := by subst hx₁; rfl
  have hlowU : ∀ a < U, x₁.mem a = x₀.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega), hmem a (by omega) (by omega)]
  have hu : VecAt w x₁.mem U (Pi.single (⟨j, hlt⟩ : Fin n) (1 : ℚ)) Fj := by
    refine ⟨by omega, ?_, fun i => ?_⟩
    · rw [em₁, Function.update_of_ne (by omega), hmem U (by omega) (by omega), hUn]
    · by_cases hij : (i : ℕ) = j
      · have hi' : i = ⟨j, hlt⟩ := Fin.ext hij
        rw [hi', Pi.single_eq_same]
        have e : x₁.mem (U + 1 + ((⟨j, hlt⟩ : Fin n) : ℕ)) = O := by
          rw [em₁]; exact Function.update_self _ _ _
        rw [e]
        exact (hO.mono_mem fun a ha => hlowU a ha).mono (by omega)
      · have hi' : i ≠ ⟨j, hlt⟩ := fun h => hij (by rw [h])
        rw [Pi.single_eq_of_ne hi']
        have e : x₁.mem (U + 1 + (i : ℕ)) = Z := by
          rw [em₁, Function.update_of_ne (by omega), hmem _ (by omega) (by omega), hUz i i.2]
        rw [e]
        exact (hZ.mono_mem fun a ha => hlowU a ha).mono (by omega)
  -- the projection
  wram_call (ProjW.exec hw (x₁.comap (natBank (k := 143) (n := 176) (by norm_num))) (n := n)
    (G := (1 : Matrix (Fin n) (Fin n) ℚ)) (V := V) (u := Pi.single (⟨j, hlt⟩ : Fin n) (1 : ℚ)) (f := Fj)
    (β := β) (ℓ := β)
    (by show x₁.regs pBeta = radix w; subst hx₁; wram_simp [r_beta])
    (by show x₁.regs pHalf = w / 2; subst hx₁; wram_simp [r_half])
    (by show x₁.regs pFrontier = Fj; subst hx₁; wram_simp [hFj])
    (by show MatAt w x₁.mem (x₁.regs pPg) 1 Fj
        rw [show x₁.regs pPg = G by subst hx₁; wram_simp [r_pG]]
        exact RatVec.matAt_mono (hGm.mono_mem fun a ha => hlowU a ha) (by omega))
    (by show VecListAt w x₁.mem (x₁.regs pPv) V.get Fj
        rw [show x₁.regs pPv = PV by subst hx₁; wram_simp [r_pV]]
        exact vecListAt_mono (hVl.mono_mem fun a ha => hlowU a ha) (by omega))
    (by show VecAt w x₁.mem (x₁.regs pPx) _ Fj
        rw [show x₁.regs pPx = U by subst hx₁; wram_simp [r_pU]]
        exact hu)
    h1b (fun i j => (iqs_ratDigits_le_ratBits hw _).trans (h1b i j)) hVb
    (fun v hv i => (iqs_ratDigits_le_ratBits hw _).trans (hVb v hv i))
    (heb _) (fun i => (iqs_ratDigits_le_ratBits hw _).trans (heb _ i))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hab₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F', hF'⟩ : ∃ F, y₁.regs pFrontier = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs pRes = Fj := hres₁
  have hV₁' : VecAt w y₁.mem Fj (Algorithm.projF 1 V (Pi.single (⟨j, hlt⟩ : Fin n) (1 : ℚ))) F' := by
    rw [← hF']; exact hV₁
  have hhi₁' : F' ≤ Fj + ProjW.alloc n V.length β β := by rw [← hF']; exact hhi₁
  have hlo₁' : Fj + n < F' := hV₁'.1
  have hm₁ : ∀ a < Fj, y₁.mem a = x₁.mem a := hmem₁
  have g₁ : ∀ q : Fin 176, 143 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs t = U + 1 + j ∧ y₁.regs rowp = T + 2 + j * n ∧ y₁.regs nn = n ∧ y₁.regs one = 1 ∧
      y₁.regs pz = Z ∧ y₁.regs jj = j := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [r_pU, r_one, hj, hrow, r_nn, r_pz]
  obtain ⟨k₁t, k₁r, k₁n, k₁o, k₁z, k₁j⟩ := k₁
  have hfS : Fits w (Fj + 1) := hfit.of_le (by omega)
  -- the copy of the pointers into row `j`
  wram_exec [hF', hres₁', k₁r, k₁n, k₁o]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (Proj.copy_exec (r := 176) (w := w) (by norm_num) x₂ (s := Fj + 1) (d := T + 2 + j * n) (k := n)
    (by show x₂.regs aSrc = Fj + 1; subst hx₂; wram_simp [hres₁'])
    (by show x₂.regs aDst = T + 2 + j * n; subst hx₂; wram_simp [k₁r])
    (by show x₂.regs aLen = n; subst hx₂; wram_simp [k₁n])
    h1 (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₂ ⟨hm₂, hr₂⟩
  have k₂ : y₂.regs t = U + 1 + j ∧ y₂.regs rowp = T + 2 + j * n ∧ y₂.regs nn = n ∧ y₂.regs one = 1 ∧
      y₂.regs pz = Z ∧ y₂.regs jj = j ∧ y₂.regs frontier = F' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁t, k₁r, k₁n, k₁o, k₁z, k₁j, hF']
  obtain ⟨k₂t, k₂r, k₂n, k₂o, k₂z, k₂j, k₂f⟩ := k₂
  -- memory after the copy
  have hc₂ : ∀ a, F₀ ≤ a → y₂.mem a = y₁.mem a := fun a ha => by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₂]
  have hfR : Fits w (T + 2 + j * n + n) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  -- the rows `< j`, kept
  have hold : ∀ r : Fin n, r.val < j → ∀ i : Fin n,
      RatAbove w (Function.update y₂.mem (U + 1 + j) Z) (y.mem (T + 2 + (r.val * n + i.val)))
        (Algorithm.projF 1 V (Pi.single r 1) i) F₀ F' := fun r hr i => by
    have h₀ := hrows r hr i
    have h₁ : RatAbove w x₁.mem (y.mem (T + 2 + (r.val * n + i.val))) (Algorithm.projF 1 V (Pi.single r 1) i)
        F₀ Fj := by rw [em₁]; exact h₀.update_of_lt (by omega)
    have h₂ := (h₁.mono_mem fun a ha => hm₁ a ha).mono (le_of_lt (by omega : Fj < F'))
    exact (ratAbove_of_eq_above h₂ hc₂).update_of_lt (by omega)
  -- row `j`
  have hnew : ∀ i : Fin n,
      RatAbove w (Function.update y₂.mem (U + 1 + j) Z) (y₁.mem (Fj + 1 + i.val))
        (Algorithm.projF 1 V (Pi.single (⟨j, hlt⟩ : Fin n) 1) i) F₀ F' := fun i => by
    obtain ⟨a₁, a₂, a₃⟩ := hab₁ i
    have h₀ : RatAbove w y₁.mem (y₁.mem (Fj + 1 + i.val)) (Algorithm.projF 1 V (Pi.single (⟨j, hlt⟩ : Fin n) 1) i)
        F₀ F' := ⟨by omega, by omega, by omega, hV₁'.2.2 i⟩
    exact (ratAbove_of_eq_above h₀ hc₂).update_of_lt (by omega)
  -- the cells of the rows after the reset
  have hcell_old : ∀ r : Fin n, r.val < j → ∀ i : Fin n,
      y₂.mem (T + 2 + (r.val * n + i.val)) = y.mem (T + 2 + (r.val * n + i.val)) := fun r hr i => by
    have hri : r.val * n + i.val < j * n := by
      have : (r.val + 1) * n ≤ j * n := Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at this; omega
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₂, hm₁ _ (by omega), em₁, Function.update_of_ne (by omega)]
  have hcell_new : ∀ i : Fin n, y₂.mem (T + 2 + (j * n + i.val)) = y₁.mem (Fj + 1 + i.val) := fun i => by
    have e : T + 2 + (j * n + i.val) = T + 2 + j * n + i.val := by omega
    rw [hm₂, e, ArrayCopy.copyPrefix_read i.2, em₂]
  -- the reset of `U` and the next row
  wram_exec [k₂t, k₂z, k₂r, k₂n, k₂o, k₂j]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, ?_, ?_, ?_, fun a ha hna => ?_, fun r hr i => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hr₂ q (by omega)]
    have n₁ : q ≠ aSrc := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aDst := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aLen := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
    rw [g₁ q (by omega)]
    have m₁ : q ≠ pPg := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ pPv := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ pPx := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ pBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ pHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ pFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
    exact r₀ q hq h₁ h₂ h₃ h₄
  · wram_simp; rw [Nat.succ_mul]; omega
  · wram_simp; omega
  · wram_simp; rw [Nat.succ_mul, hAd]; omega
  · wram_simp
    by_cases hau : a = U + 1 + j
    · subst hau; rw [Data.write_mem_self, hUz j hlt]
    · rw [Data.write_mem, Function.update_of_ne hau, hm₂, ArrayCopy.copyPrefix_outside (by rw [Nat.succ_mul] at hna; omega), em₂,
        hm₁ a (by omega), em₁, Function.update_of_ne hau]
      exact hmem a ha (by rw [Nat.succ_mul] at hna; omega)
  · wram_simp
    rw [k₂f]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | hr'
    · rw [hcell_old r hr' i]; exact hold r hr' i
    · have hrj : r = ⟨j, hlt⟩ := Fin.ext hr'
      subst hrj
      rw [show ((⟨j, hlt⟩ : Fin n) : ℕ) = j from rfl, hcell_new i]; exact hnew i

set_option maxHeartbeats 4000000 in
/-- **The output projector on the word RAM.** For `w ≥ 2`, a list `L` of vectors of length `n` at `pl`
(`FVecListAt`) below the frontier `f`, the radix in `beta` and `w / 2` in `half`, entries of `L`, of the basis list
`bareiss.basisList L` (at most `n` vectors), of the identity and of the unit vectors of at most `β` bits, and the
largest address `f + alloc n |L| β` fitting a word, the program writes the projector
`iqsProjMatrix (iqsBasisMatrix bareiss L)` (`MatAt`, plan CV5) and leaves its address in `res`, within
`time n |L| β` instructions, with the frontier in `[f, f + alloc n |L| β]`. Memory below `f`, the radix, `half` and
`pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 176) {n : ℕ} {L : List (Fin n → ℚ)} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hL : FVecListAt w x.mem (x.regs pl) L f)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β)
    (hVb : ∀ v ∈ MaxMinorFinder.bareiss.basisList L, ∀ i, ratBits (v i) ≤ β)
    (hk : (MaxMinorFinder.bareiss.basisList L).length ≤ n)
    (h1b : ∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ β)
    (heb : ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ β)
    (hfit : Fits w (f + alloc n L.length β)) :
    ∃ y, ExecWithin w program x y (time n L.length β) ∧
      MatAt w y.mem (y.regs res)
        (Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n L.length β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pl = x.regs pl := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hP] at hL ⊢
  obtain ⟨A, hAd⟩ : ∃ A, projA n β = A := ⟨_, rfl⟩
  have hal : alloc n L.length β = BasisListW.alloc n L.length β + 2 * (n * n) + n + 16 + n * A := by
    rw [alloc, hAd]
  rw [hal] at hfit ⊢
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  -- the basis list
  wram_call (head_exec hw x hbeta hhalf hf hP hL hLb (hfit.of_le (by omega)))
    with y₁ ⟨hV₁, hlo₁, hhi₁, hm₁, k₁o, k₁n, hr₁⟩
  obtain ⟨F, hF⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hV₁ hlo₁ hhi₁
  obtain ⟨PV, hPV⟩ : ∃ p, y₁.regs pV = p := ⟨_, rfl⟩
  rw [hPV] at hV₁
  have y₁beta : y₁.regs beta = radix w := by
    rw [hr₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [hr₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  have y₁pl : y₁.regs pl = P := by
    rw [hr₁ pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP]
  -- the constants
  refine WP.seq ?_
  wram_call (setup_exec hw y₁ hF k₁o k₁n (hfit.of_le (by omega)))
    with y₂ ⟨s_pz, s_po, s_pG, s_pU, s_tab, s_row, s_fr, s_jj, s_Z, s_O, s_G, s_Un, s_Uz, s_Tn, s_Tn1, s_mem, s_regs⟩
  have sr : ∀ q : Fin 176, 160 ≤ q.val → q ≠ pz → q ≠ po → q ≠ pG → q ≠ pU → q ≠ tab → q ≠ rowp → q ≠ t →
      q ≠ frontier → q ≠ jj → y₂.regs q = y₁.regs q := s_regs
  have y₂one : y₂.regs one = 1 := by
    rw [sr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), k₁o]
  have y₂nn : y₂.regs nn = n := by
    rw [sr nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), k₁n]
  have y₂pV : y₂.regs pV = PV := by
    rw [sr pV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hPV]
  have y₂beta : y₂.regs beta = radix w := by
    rw [sr beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [sr half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₁half]
  have y₂pl : y₂.regs pl = P := by
    rw [sr pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), y₁pl]
  have hZ : RatAt w y₂.mem F 0 (F + 13 + n * n) := s_Z.mono (by omega)
  have hO : RatAt w y₂.mem (F + 6) 1 (F + 13 + n * n) := s_O.mono (by omega)
  have hVl : VecListAt w y₂.mem PV (MaxMinorFinder.bareiss.basisList L).get (F + 13 + n * n) :=
    vecListAt_mono (vecListAt_of_fVecListAt (hV₁.mono_mem fun a ha => s_mem a ha)) (by omega)
  -- the rows
  obtain ⟨y₃, hy₃, hI₃, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn) (N := n)
    (T := projT n β + 7 * n + 30) (body := body)
    (fun j y' => RowInv w (MaxMinorFinder.bareiss.basisList L) y₂ (F + 14 + n * n + n)
      (F + 16 + n * n + n + n * n) (projA n β) j y')
    (fun y' hy' => (hy'.1 nn (by decide) (by decide) (by decide) (by decide) (by decide)).trans y₂nn)
    (fun y' hy' hj => body_exec hw y₂ y₂beta y₂half y₂one y₂nn s_pz s_po s_pG s_pU y₂pV hZ hO s_G hVl s_Un s_Uz
      (by omega) (by omega) hVb hk h1b heb (by rw [hAd]; exact hfit.of_le (by omega)) y' hy' hj)
    (by rw [s_jj]; omega)
    (by
      rw [s_jj]
      exact ⟨fun _ _ _ _ _ _ => rfl, by rw [s_row]; omega, by rw [s_fr], by rw [s_fr]; omega, fun _ _ _ => rfl,
        fun r hr => absurd hr (Nat.not_lt_zero _)⟩)
  rw [s_jj, Nat.sub_zero] at hy₃
  refine WP.seq ?_
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨hr₃, -, hlo₃, hhi₃, hmem₃, hrows₃⟩ := hI₃
  have y₃tab : y₃.regs tab = F + 14 + n * n + n := by
    rw [hr₃ tab (by decide) (by decide) (by decide) (by decide) (by decide), s_tab]
  have y₃beta : y₃.regs beta = radix w := by
    rw [hr₃ beta (by decide) (by decide) (by decide) (by decide) (by decide), y₂beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [hr₃ half (by decide) (by decide) (by decide) (by decide) (by decide), y₂half]
  have y₃pl : y₃.regs pl = P := by
    rw [hr₃ pl (by decide) (by decide) (by decide) (by decide) (by decide), y₂pl]
  rw [hAd] at hhi₃
  -- the result
  wram_exec [y₃tab]
  have et : n * (projT n β + 7 * n + 30 + 2) = n * (projT n β + 7 * n + 32) := by ring
  refine ⟨by unfold time setupTime; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [y₃beta], by wram_simp [y₃half], by wram_simp [y₃pl]⟩
  · wram_simp
    refine ⟨by omega, ?_, ?_, fun i j => ?_⟩
    · rw [hmem₃ _ (by omega) (by omega)]; exact s_Tn
    · rw [hmem₃ _ (by omega) (by omega)]; exact s_Tn1
    · have h := (hrows₃ i i.2 j).2.2.2
      simp only [projF_one_basisList_single_row] at h
      exact h
  · wram_simp
    rw [hmem₃ a (by omega) (by omega), s_mem a (by omega), hm₁ a ha]

/-- **The output projector on renamed registers.** `ProjOutW.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 176 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {n : ℕ}
    {L : List (Fin n → ℚ)} {f β : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hL : FVecListAt w x.mem (x.regs (g pl)) L f)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β)
    (hVb : ∀ v ∈ MaxMinorFinder.bareiss.basisList L, ∀ i, ratBits (v i) ≤ β)
    (hk : (MaxMinorFinder.bareiss.basisList L).length ≤ n)
    (h1b : ∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ β)
    (heb : ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ β)
    (hfit : Fits w (f + alloc n L.length β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n L.length β) ∧
      MatAt w y.mem (y.regs (g res))
        (Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n L.length β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pl) = x.regs (g pl) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hL hLb hVb hk h1b heb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ProjOutW

end ShortestVectorLIP.WordRAM.IqsW
