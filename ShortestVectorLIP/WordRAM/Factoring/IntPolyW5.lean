import ShortestVectorLIP.WordRAM.Factoring.IntPolyW4

/-!
# Integer polynomial tools of [LLL82, §3] on the word RAM, V: exact division over `ℤ`

`DivExactZW.program` computes `divExactZ f g` (`Factoring/PolyList.lean`) exactly as defined:
`|f|` steps of `divExactStep (trim g)` from `([], f)`. A step on a state `(q, r)` trims `r`
(`TrimZ`), and if the division is not done (`DivDone`: `trim r = []` or `deg r < deg g`, decided
from the trimmed length and the degrees) it computes the quotient coefficient
`c = lead r / lead g` (`IntDiv`; for `lead g = 0`, that is `trim g = []`, Lean's `c = 0` is the
zero integer that `TrimZ` returns as `lead g`, and no division is made), `-c` (`IntNeg`), and the
two linear operations `q + c X^k [1]` and `r − c X^k (trim g)` (`AxpyZ`, through
`IntPolyW.divExactStep_eq_axpyL`), `k = deg r − deg g`. No divisibility is assumed: the program is
exact for all inputs. This is the recorded call `LLLCall.divExact` of algorithm (3.5)
(`Factoring/Calls.lean`).

## Sizes

Without `g ∣ f` the quotient coefficients need not be exact, so the sizes are bounded directly
(`IntPolyW.divExactStep_bound`): `|c| ≤ |lead r|`, every remainder entry `r_i − c g_j` is below
`2 ^ B · 2 ^ Kg` when the entries of `r` are below `2 ^ B` and those of `g` below `2 ^ Kg`, and
every quotient entry `q_i + c` below `2 ^ (B + 1)`. So after `t` steps all entries are below
`2 ^ (Kf + t (Kg + 1))` (`IntPolyW.divExact_iter_bound`), and during the whole computation below
`2 ^ B` for `B = Kf + |f| (Kg + 1)`; the remainder keeps the length `|f|` and the quotient is at
most that long.

## Costs

With `Lf = |f|`, `Lg = |g|` and `B = bitBound Lf Kf Kg = Kf + Lf (Kg + 1)`, a step that is made
costs at most `updTime Lf B Kg = IntDiv.time (B + 1) (B + 1) (Kg + 1) + IntNeg.time (B + 1) +
AxpyZ.time Lf B 1 B + AxpyZ.time Lf B Kg B + 37` instructions and `updAlloc Lf B Kg` cells (the
same terms with `alloc`), plus the trim of `r` (`TrimZ.time Lf`); the whole division costs
`time Lf Lg Kf Kg = Lf (TrimZ.time Lf + updTime Lf B Kg + 17) + TrimZ.time Lg + 28` instructions
and `alloc Lf Kf Kg = 8 + Lf (2 + updAlloc Lf B Kg)` cells. All are polynomials in the lengths and
the bit bounds. `DivExactZW.exec_bits` restates the result for `|f|, |g| ≤ L` and
`⌊log₂ |a|⌋ ≤ c` for all entries, the size measure of the recorded call `LLLCall.divExact` with
`c = coeffBits n λ`.

## Main results

* `IntPolyW.divExactStep_eq_axpyL`, `IntPolyW.divExact_iter_bound`, `IntPolyW.divExact_iter_length`.
* `DivExactZW.quot_exec`, `DivExactZW.update_exec`, `DivExactZW.body_step`: the parts.
* `DivExactZW.exec`, `exec_rename`, `call_exec`, `exec_bits`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts for exact division -/

namespace IntPolyW

/-- `add q (shift k [c]) = axpyL q c [1] k`. -/
theorem add_shift_single_eq_axpyL {R : Type*} [Semiring R] (q : List R) (c : R) (k : ℕ) :
    add q (shift k [c]) = PolyW.axpyL q c [1] k := by
  rw [PolyW.axpyL, smul]
  simp

/-- **A step of exact division as two linear operations**: for a state that is not done,
`divExactStep g (q, r) = (q + c X^k [1], r − c X^k g)` with `c = lead r / lead g` and
`k = deg r − deg g`. -/
theorem divExactStep_eq_axpyL {g : List ℤ} {s : List ℤ × List ℤ} (h : ¬DivDone g s.2) :
    divExactStep g s = (PolyW.axpyL s.1 (lead s.2 / lead g) [1] (deg s.2 - deg g),
      PolyW.axpyL s.2 (-(lead s.2 / lead g)) g (deg s.2 - deg g)) := by
  rw [divExactStep, ite_eq_right h, add_shift_single_eq_axpyL, PolyW.sub_shift_smul_eq_axpyL]

/-- `DivDone` from the trimmed length and the degrees. -/
theorem divDone_iff {g r : List ℤ} : DivDone g r ↔ (trim r).length = 0 ∨ deg r < deg g := by
  unfold DivDone
  rw [List.length_eq_zero_iff]

/-- A step of exact division keeps the length of the remainder. -/
theorem length_divExactStep_snd (g : List ℤ) (s : List ℤ × List ℤ) :
    (divExactStep (trim g) s).2.length = s.2.length := by
  unfold divExactStep
  split_ifs with h
  · rfl
  · unfold DivDone at h
    push Not at h
    obtain ⟨hr, hdeg⟩ := h
    rw [deg_trim] at hdeg ⊢
    simp only [length_sub, length_shift, length_smul]
    have h1 := deg_succ_eq hr
    have h2 := length_trim_le s.2
    have h3 := length_trim_le_deg_succ g
    omega

/-- A step of exact division keeps the quotient within the length of the remainder. -/
theorem length_divExactStep_fst_le (g : List ℤ) (s : List ℤ × List ℤ) :
    (divExactStep (trim g) s).1.length ≤ max s.1.length s.2.length := by
  unfold divExactStep
  split_ifs with h
  · exact le_max_left _ _
  · unfold DivDone at h
    push Not at h
    obtain ⟨hr, hdeg⟩ := h
    simp only [length_add, length_shift, List.length_singleton]
    have h1 := deg_succ_eq hr
    have h2 := length_trim_le s.2
    omega

/-- **Lengths in exact division**: the remainder keeps the length `|f|`, and the quotient is at
most that long. -/
theorem divExact_iter_length (f g : List ℤ) (t : ℕ) :
    ((divExactStep (trim g))^[t] ([], f)).2.length = f.length ∧
      ((divExactStep (trim g))^[t] ([], f)).1.length ≤ f.length := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := length_divExactStep_snd g ((divExactStep (trim g))^[t] ([], f))
    have h2 := length_divExactStep_fst_le g ((divExactStep (trim g))^[t] ([], f))
    omega

/-- The leading coefficient is an entry or `0`, so it is bounded with the list. -/
theorem lead_natAbs_lt {l : List ℤ} {B : ℕ} (h : IntListBound l B) : (lead l).natAbs < 2 ^ B := by
  rw [PolyW.lead_eq_getD]
  split_ifs
  · simp
  · exact h.getD _

/-- The trimmed list is bounded with the list. -/
theorem trim_bound {l : List ℤ} {B : ℕ} (h : IntListBound l B) : IntListBound (trim l) B := by
  apply IntListBound.of_getD
  intro i _
  rw [PolyW.trim_eq_take l, PolyW.getD_take]
  split_ifs
  exact h.getD i

/-- The arithmetic of the growth bound: `x + y z < 2 ^ (B + K)` for `x, y < 2 ^ B`, `z < 2 ^ K`. -/
theorem add_mul_lt_two_pow {x y z B K : ℕ} (hx : x < 2 ^ B) (hy : y < 2 ^ B) (hz : z < 2 ^ K) :
    x + y * z < 2 ^ (B + K) := by
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ B = P + 1 := ⟨2 ^ B - 1, by have := Nat.two_pow_pos B; omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ K = Q + 1 := ⟨2 ^ K - 1, by have := Nat.two_pow_pos K; omega⟩
  rw [pow_add, hP, hQ]
  have h1 : y * z ≤ P * Q := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (P + 1) * (Q + 1) = P * Q + P + Q + 1 := by ring
  omega

/-- **Sizes in a step of exact division**, without divisibility: if the entries of `q` and `r`
are below `2 ^ B` and those of `g` below `2 ^ Kg`, the entries after a step are below
`2 ^ (B + (Kg + 1))`. -/
theorem divExactStep_bound {g : List ℤ} {s : List ℤ × List ℤ} {B Kg : ℕ}
    (hg : IntListBound g Kg) (hq : IntListBound s.1 B) (hr : IntListBound s.2 B) :
    IntListBound (divExactStep (trim g) s).1 (B + (Kg + 1)) ∧
      IntListBound (divExactStep (trim g) s).2 (B + (Kg + 1)) := by
  by_cases hd : DivDone (trim g) s.2
  · rw [divExactStep, ite_eq_left hd]
    exact ⟨hq.mono (by omega), hr.mono (by omega)⟩
  rw [divExactStep_eq_axpyL hd]
  have hc : (lead s.2 / lead (trim g)).natAbs < 2 ^ B :=
    lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) (lead_natAbs_lt hr)
  have hgt := trim_bound hg
  have hpow : 2 ^ (B + 1) ≤ 2 ^ (B + (Kg + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow' : 2 ^ (B + Kg) ≤ 2 ^ (B + (Kg + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨IntListBound.of_getD fun i _ => ?_, IntListBound.of_getD fun i _ => ?_⟩
  · rw [PolyW.getD_axpyL]
    have hqi := hq.getD i
    have h2 : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ]; ring
    split_ifs
    · have hb : (([1] : List ℤ).getD (i - (deg s.2 - deg (trim g))) 0).natAbs ≤ 1 := by
        rcases Nat.eq_zero_or_pos (i - (deg s.2 - deg (trim g))) with h | h
        · rw [h]
          simp
        · rw [List.getD_eq_default _ _ (by simp; omega)]
          simp
      have := Int.natAbs_add_le (s.1.getD i 0)
        (lead s.2 / lead (trim g) * ([1] : List ℤ).getD (i - (deg s.2 - deg (trim g))) 0)
      rw [Int.natAbs_mul] at this
      have h3 := Nat.mul_le_mul_left (lead s.2 / lead (trim g)).natAbs hb
      omega
    · rw [add_zero]
      omega
  · rw [PolyW.getD_axpyL]
    have hri := hr.getD i
    split_ifs
    · have := Int.natAbs_add_le (s.2.getD i 0)
        (-(lead s.2 / lead (trim g)) * (trim g).getD (i - (deg s.2 - deg (trim g))) 0)
      rw [Int.natAbs_mul, Int.natAbs_neg] at this
      have h3 := add_mul_lt_two_pow hri hc (hgt.getD (i - (deg s.2 - deg (trim g))))
      omega
    · rw [add_zero]
      have : 2 ^ B ≤ 2 ^ (B + (Kg + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-- **Sizes in exact division**, without divisibility: after `t` steps all entries of the quotient
and of the remainder are below `2 ^ (Kf + t (Kg + 1))`. -/
theorem divExact_iter_bound {f g : List ℤ} {Kf Kg : ℕ} (hf : IntListBound f Kf)
    (hg : IntListBound g Kg) (t : ℕ) :
    IntListBound ((divExactStep (trim g))^[t] ([], f)).1 (Kf + t * (Kg + 1)) ∧
      IntListBound ((divExactStep (trim g))^[t] ([], f)).2 (Kf + t * (Kg + 1)) := by
  induction t with
  | zero =>
    refine ⟨fun x hx => absurd hx (by simp), ?_⟩
    simpa using hf
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := divExactStep_bound hg ih.1 ih.2
    rw [show Kf + (t + 1) * (Kg + 1) = Kf + t * (Kg + 1) + (Kg + 1) by ring]
    exact this

end IntPolyW

/-! ### Exact division on the word RAM -/

namespace DivExactZW

/-- The first summand of `IntNeg` (bank register `IntNeg.pa`). -/
abbrev nPa : Fin 84 := 11
/-- The radix of `IntNeg` (bank register `IntNeg.beta`). -/
abbrev nBeta : Fin 84 := 12
/-- The frontier of `IntNeg` (bank register `IntNeg.frontier`). -/
abbrev nFrontier : Fin 84 := 13
/-- The result of `IntNeg` (bank register `IntNeg.res`). -/
abbrev nRes : Fin 84 := 14
/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 84 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 84 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 84 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 84 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 84 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 84 := 32
/-- Input: the integer view `f` (preserved). -/
abbrev pf : Fin 84 := 56
/-- Input: the length of `f` (preserved). -/
abbrev lf : Fin 84 := 57
/-- Input: the integer view `g` (preserved). -/
abbrev pg : Fin 84 := 58
/-- Input: the length of `g` (preserved). -/
abbrev lg : Fin 84 := 59
/-- The radix (preserved). -/
abbrev beta : Fin 84 := 60
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 84 := 61
/-- The frontier. -/
abbrev frontier : Fin 84 := 62
/-- Output: the address of the quotient. -/
abbrev res : Fin 84 := 63
/-- Constant one. -/
abbrev one : Fin 84 := 64
/-- Constant zero. -/
abbrev zero : Fin 84 := 65
/-- The step counter `t`. -/
abbrev tt : Fin 84 := 66
/-- The quotient list `q`. -/
abbrev pq : Fin 84 := 67
/-- Its length. -/
abbrev lq : Fin 84 := 68
/-- The remainder `r` (a view). -/
abbrev pr : Fin 84 := 69
/-- Its length. -/
abbrev lr : Fin 84 := 70
/-- The trimmed length of `g`. -/
abbrev tg : Fin 84 := 71
/-- The degree of `g`. -/
abbrev dgr : Fin 84 := 72
/-- The pointer to `lead g`. -/
abbrev plg : Fin 84 := 73
/-- The trimmed length of `r`. -/
abbrev tr : Fin 84 := 74
/-- The degree of `r`. -/
abbrev dr : Fin 84 := 75
/-- The pointer to `lead r`. -/
abbrev ldr : Fin 84 := 76
/-- Scratch: the flag of a step to make. -/
abbrev s : Fin 84 := 77
/-- Scratch. -/
abbrev u : Fin 84 := 78
/-- The pointer to the quotient coefficient `c`. -/
abbrev pc : Fin 84 := 79
/-- The pointer to `-c`. -/
abbrev pnc : Fin 84 := 80
/-- The shift `k = deg r − deg g`. -/
abbrev kk : Fin 84 := 81
/-- The pointer to the integer `1`. -/
abbrev p1 : Fin 84 := 82
/-- The view of the list `[1]`. -/
abbrev v1 : Fin 84 := 83

/-- A register at or above `56` is not one of the bank registers below `56`. -/
theorem ne_low {q i : Fin 84} (hq : 56 ≤ q.val) (hi : i.val < 56) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The bank of `AxpyZ`. -/
theorem h56 : 56 ≤ 84 := by norm_num

/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 84 := by norm_num

/-- A register of the program outside the bank of `AxpyZ`. -/
theorem nb (j : Fin 84) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h56 i ≠ j :=
  fun i => natBank_ne h56 hj i

/-- A register of the program outside the bank of `TrimZ`. -/
theorem nb13 (j : Fin 84) (hj : 13 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 hj i

/-- The quotient coefficient `c = lead r / lead g`: `IntDiv` if `trim g ≠ []`, and otherwise the
pointer to `lead g = 0`, since `lead r / 0 = 0`. -/
def quot : Code .standard 84 := ram[
  if zero < tg then [
    dPa ← ldr; dPb ← plg; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
    ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
    pc ← dResq; frontier ← dFrontier ] else [ pc ← plg ] ]

/-- **The quotient coefficient.** For integers `zr` at the address in `ldr` and `zg` at the
address in `plg`, below the frontier `F`, with `tg = 0` exactly when `zg = 0`, the block leaves in
`pc` a pointer to `zr / zg`, within `IntDiv.time (Kr + 1) (Kr + 1) (Kg + 1) + 9` instructions and
`IntDiv.alloc (Kr + 1) (Kr + 1) (Kg + 1)` cells, for `|zr| < 2 ^ Kr` and `|zg| < 2 ^ Kg`. -/
theorem quot_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 84) {zr zg : ℤ} {F Tg Kr Kg : ℕ}
    (htg : y.regs tg = Tg) (hzero : y.regs zero = 0) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hr : IntAt w y.mem (y.regs ldr) zr F) (hg : IntAt w y.mem (y.regs plg) zg F)
    (hTg : Tg = 0 ↔ zg = 0) (hKr : zr.natAbs < 2 ^ Kr) (hKg : zg.natAbs < 2 ^ Kg)
    (hfit : Fits w (F + IntDiv.alloc (Kr + 1) (Kr + 1) (Kg + 1))) :
    ∃ z, ExecWithin w quot y z (IntDiv.time (Kr + 1) (Kr + 1) (Kg + 1) + 9) ∧
      IntAt w z.mem (z.regs pc) (zr / zg) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + IntDiv.alloc (Kr + 1) (Kr + 1) (Kg + 1) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 84, 56 ≤ q.val → q ≠ pc → q ≠ frontier → z.regs q = y.regs q := by
  have hTd := intDiv_time_mono (log_natAbs_succ_le hKr) (digitLen_natAbs_le_succ hw hKr)
    (digitLen_natAbs_le_succ hw hKg)
  have hAd := intDiv_alloc_mono (log_natAbs_succ_le hKr) (digitLen_natAbs_le_succ hw hKr)
    (digitLen_natAbs_le_succ hw hKg)
  unfold quot
  by_cases h0 : Tg = 0
  · have hzg : zg = 0 := hTg.1 h0
    wram_exec [htg, hzero, h0]
    refine ⟨?_, by wram_simp [hF]; omega, by wram_simp [hF]; omega, fun a _ => by wram_simp,
      fun q hq h₁ h₂ => by wram_simp⟩
    wram_simp [hF]
    rw [hzg, Int.ediv_zero]
    rw [hzg] at hg
    exact hg
  · have hzg : zg ≠ 0 := fun h => h0 (hTg.2 h)
    have hpos : 0 < Tg := Nat.pos_of_ne_zero h0
    wram_exec [htg, hzero, hpos, hbeta, hhalf, hF]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (IntDiv.exec hw (y₁.comap (natBank (k := 45) (n := 84) (by norm_num)))
      (z := zr) (d := zg) (f := F)
      (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs dFrontier = F; subst hy₁; wram_simp [hF])
      (by show IntAt w y₁.mem (y₁.regs dPa) zr F; rw [em₁]; subst hy₁; wram_simp; exact hr)
      (by show IntAt w y₁.mem (y₁.regs dPb) zg F; rw [em₁]; subst hy₁; wram_simp; exact hg)
      hzg (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hR₂, hQ₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
    obtain ⟨R, hRe⟩ : ∃ R, y₂.regs (natBank (k := 45) (n := 84) (by norm_num) IntDiv.resr) = R :=
      ⟨_, rfl⟩
    obtain ⟨Q, hQe⟩ : ∃ Q, y₂.regs dResq = Q := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
    replace hr₂ : F ≤ R := hRe ▸ hr₂
    replace hR₂ : IntAt w y₂.mem R (zr % zg) Q := hRe ▸ hQe ▸ hR₂
    replace hQ₂ : IntAt w y₂.mem Q (zr / zg) F₂ := hQe ▸ hF₂e ▸ hQ₂
    replace hF₂ : F₂ ≤ F + IntDiv.alloc (Nat.log 2 zr.natAbs + 1) (digitLen w zr.natAbs)
        (digitLen w zg.natAbs) := hF₂e ▸ hF₂
    have hRQ : R < Q := hR₂.lt
    have hQF : Q < F₂ := hQ₂.lt
    wram_exec [hQe, hF₂e]
    refine ⟨by wram_simp; exact hQ₂, by wram_simp; omega, by wram_simp; omega,
      fun a ha => ?_, fun q hq h₁ h₂ => ?_⟩
    · wram_simp
      rw [hm₂ a ha, em₁]
    · have c₁ : q ≠ dPa := ne_low hq (by decide)
      have c₂ : q ≠ dPb := ne_low hq (by decide)
      have c₃ : q ≠ dBeta := ne_low hq (by decide)
      have c₄ : q ≠ dHalf := ne_low hq (by decide)
      have c₅ : q ≠ dFrontier := ne_low hq (by decide)
      wram_simp
      rw [hout₂ q (natBank_ne _ (by omega))]
      subst hy₁
      wram_simp

/-- One step of exact division when it is not done: the quotient coefficient `c`, `-c`, the shift
`k = deg r − deg g`, then `q ← q + c X^k [1]` and `r ← r − c X^k (trim g)` (`AxpyZ`). -/
def update : Code .standard 84 := ram[
  ⟪quot⟫;
  nPa ← pc; nBeta ← beta; nFrontier ← frontier;
  ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
  pnc ← nRes; frontier ← nFrontier;
  kk ← dr - dgr;
  ⟪AxpyZ.call h56 pq lq v1 one pc kk beta frontier pq⟫;
  lq ← *pq;
  ⟪AxpyZ.call h56 pr lr pg tg pnc kk beta frontier pr⟫;
  lr ← *pr ]

/-- The instruction bound of `update`, for lists of length at most `Lf`, entries below `2 ^ B`
and divisor entries below `2 ^ Kg`. -/
def updTime (Lf B Kg : ℕ) : ℕ :=
  IntDiv.time (B + 1) (B + 1) (Kg + 1) + IntNeg.time (B + 1) + AxpyZ.time Lf B 1 B +
    AxpyZ.time Lf B Kg B + 37

/-- The cells allocated by `update`. -/
def updAlloc (Lf B Kg : ℕ) : ℕ :=
  IntDiv.alloc (B + 1) (B + 1) (Kg + 1) + IntNeg.alloc (B + 1) + AxpyZ.alloc Lf B 1 B +
    AxpyZ.alloc Lf B Kg B

/-- **One step of exact division.** From the views of `q`, `r` and `g'` with their lengths, the
degrees of `r` and `g'` and pointers to their leading coefficients, the block writes
`axpyL q c [1] k` and `axpyL r (-c) g' k` (`c = lead r / lead g'`, `k = deg r − deg g'`) as fresh
lists above the frontier `F` and leaves their addresses and lengths in `pq`, `lq`, `pr`, `lr`. -/
theorem update_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 84) {q r g' : List ℤ}
    {F B Kg Lf Q R G V : ℕ} (hpq : y.regs pq = Q) (hlq : y.regs lq = q.length)
    (hq : IntView w y.mem Q q F) (hpr : y.regs pr = R) (hlr : y.regs lr = r.length)
    (hr : IntView w y.mem R r F) (hpg : y.regs pg = G) (htg : y.regs tg = g'.length)
    (hg : IntView w y.mem G g' F) (hv1 : y.regs v1 = V) (h1 : IntView w y.mem V [1] F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F) (hdr : y.regs dr = deg r)
    (hdg : y.regs dgr = deg g') (hldr : IntAt w y.mem (y.regs ldr) (lead r) F)
    (hplg : IntAt w y.mem (y.regs plg) (lead g') F) (hg0 : g'.length = 0 ↔ lead g' = 0)
    (hKq : IntListBound q B) (hKr : IntListBound r B) (hKg : IntListBound g' Kg)
    (hLq : (PolyW.axpyL q (lead r / lead g') [1] (deg r - deg g')).length ≤ Lf)
    (hLr : (PolyW.axpyL r (-(lead r / lead g')) g' (deg r - deg g')).length ≤ Lf)
    (hfit : Fits w (F + updAlloc Lf B Kg)) :
    ∃ z, ExecWithin w update y z (updTime Lf B Kg) ∧
      IntListAt w z.mem (z.regs pq) (PolyW.axpyL q (lead r / lead g') [1] (deg r - deg g'))
        (z.regs frontier) ∧ F ≤ z.regs pq ∧
      z.regs lq = (PolyW.axpyL q (lead r / lead g') [1] (deg r - deg g')).length ∧
      IntListAt w z.mem (z.regs pr) (PolyW.axpyL r (-(lead r / lead g')) g' (deg r - deg g'))
        (z.regs frontier) ∧
      z.regs lr = (PolyW.axpyL r (-(lead r / lead g')) g' (deg r - deg g')).length ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + updAlloc Lf B Kg ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ j : Fin 84, 56 ≤ j.val → j ≠ pc → j ≠ pnc → j ≠ kk → j ≠ pq → j ≠ lq → j ≠ pr →
        j ≠ lr → j ≠ frontier → z.regs j = y.regs j := by
  obtain ⟨c, hc⟩ : ∃ c, lead r / lead g' = c := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, deg r - deg g' = k := ⟨_, rfl⟩
  rw [hc, hk] at hLq hLr ⊢
  have hKlr := IntPolyW.lead_natAbs_lt hKr
  have hKlg := IntPolyW.lead_natAbs_lt hKg
  have hcB : c.natAbs < 2 ^ B := hc ▸ lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hKlr
  have hncB : (-c).natAbs < 2 ^ B := by rw [Int.natAbs_neg]; exact hcB
  have hdc := digitLen_natAbs_le_succ hw hcB
  have hTn : IntNeg.time (digitLen w c.natAbs) ≤ IntNeg.time (B + 1) := by
    unfold IntNeg.time; omega
  have hAn : IntNeg.alloc (digitLen w c.natAbs) ≤ IntNeg.alloc (B + 1) := by
    unfold IntNeg.alloc; omega
  have hT₁ : AxpyZ.time (PolyW.axpyL q c [1] k).length B 1 B ≤ AxpyZ.time Lf B 1 B :=
    AxpyZ.time_mono hLq le_rfl le_rfl le_rfl
  have hA₁ : AxpyZ.alloc (PolyW.axpyL q c [1] k).length B 1 B ≤ AxpyZ.alloc Lf B 1 B :=
    AxpyZ.alloc_mono hLq le_rfl le_rfl le_rfl
  have hT₂ : AxpyZ.time (PolyW.axpyL r (-c) g' k).length B Kg B ≤ AxpyZ.time Lf B Kg B :=
    AxpyZ.time_mono hLr le_rfl le_rfl le_rfl
  have hA₂ : AxpyZ.alloc (PolyW.axpyL r (-c) g' k).length B Kg B ≤ AxpyZ.alloc Lf B Kg B :=
    AxpyZ.alloc_mono hLr le_rfl le_rfl le_rfl
  have hfitU : Fits w (F + (IntDiv.alloc (B + 1) (B + 1) (Kg + 1) + IntNeg.alloc (B + 1) +
      AxpyZ.alloc Lf B 1 B + AxpyZ.alloc Lf B Kg B)) := hfit
  have hQF := hq.1
  have hRF := hr.1
  have hGF := hg.1
  have hVF := h1.1
  have hdegr : deg r ≤ r.length := by
    unfold deg
    have := length_trim_le r
    omega
  have hfk : Fits w k := hfitU.of_le (by omega)
  unfold update updTime
  wram_exec
  wram_call (quot_exec hw y (zr := lead r) (zg := lead g') (F := F) (Tg := g'.length) (Kr := B)
    (Kg := Kg) htg hzero hbeta hhalf hF hldr hplg hg0 hKlr hKlg (hfitU.of_le (by omega)))
    with y₁ ⟨hc₁, hF₁lo, hF₁hi, hm₁, hr₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ P, y₁.regs pc = P := ⟨_, rfl⟩
  rw [hF₁e, hPc, hc] at hc₁
  rw [hF₁e] at hF₁lo hF₁hi
  have k₁ : y₁.regs beta = radix w := by
    rw [hr₁ beta (by decide) (by decide) (by decide), hbeta]
  wram_exec [hPc, k₁, hF₁e]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  wram_call (IntNeg.exec hw (y₂.comap (natBank (k := 20) (n := 84) (by norm_num)))
    (z := c) (f := F₁)
    (by show y₂.regs nBeta = radix w; subst hy₂; wram_simp [k₁])
    (by show y₂.regs nFrontier = F₁; subst hy₂; wram_simp [hF₁e])
    (by show IntAt w y₂.mem (y₂.regs nPa) c F₁; rw [em₂]; subst hy₂; wram_simp [hPc]
        exact hc₁)
    (hfitU.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hint₃, hhi₃, hmem₃, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃e⟩ : ∃ F', y₃.regs nFrontier = F' := ⟨_, rfl⟩
  replace hres₃ : y₃.regs nRes = F₁ := hres₃
  replace hint₃ : IntAt w y₃.mem F₁ (-c) F₃ := hF₃e ▸ hint₃
  replace hhi₃ : F₃ ≤ F₁ + IntNeg.alloc (digitLen w c.natAbs) := hF₃e ▸ hhi₃
  have hF₁F₃ : F₁ < F₃ := hint₃.lt
  have hPcF₁ : Pc < F₁ := hc₁.lt
  have hreg₃ (j : Fin 84) (hj : 56 ≤ j.val := by decide) (h₁ : j ≠ pc := by decide)
      (h₂ : j ≠ frontier := by decide) : y₃.regs j = y.regs j := by
    have c₁ : j ≠ nPa := ne_low hj (by decide)
    have c₂ : j ≠ nBeta := ne_low hj (by decide)
    have c₃ : j ≠ nFrontier := ne_low hj (by decide)
    rw [hout₃ j (natBank_ne _ (by omega))]
    subst hy₂
    wram_simp
    exact hr₁ j hj h₁ h₂
  have hpc₃ : y₃.regs pc = Pc := by
    rw [hout₃ pc (natBank_ne _ (by decide))]
    subst hy₂
    wram_simp [hPc]
  have hm₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₂, hm₁ a ha]
  have hm₃' : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  wram_exec [hres₃, hF₃e, hreg₃ dr, hdr, hreg₃ dgr, hdg, hk]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
  have k₄ : y₄.regs beta = radix w ∧ y₄.regs frontier = F₃ ∧ y₄.regs kk = k ∧
      y₄.regs pq = Q ∧ y₄.regs lq = q.length ∧ y₄.regs v1 = V ∧ y₄.regs one = 1 ∧
      y₄.regs pc = Pc ∧ y₄.regs pnc = F₁ ∧ y₄.regs pr = R ∧ y₄.regs lr = r.length ∧
      y₄.regs pg = G ∧ y₄.regs tg = g'.length := by
    subst hy₄
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hreg₃ beta, hbeta, hreg₃ pq, hpq, hreg₃ lq, hlq, hreg₃ v1, hv1, hreg₃ one, hone,
        hpc₃, hreg₃ pr, hpr, hreg₃ lr, hlr, hreg₃ pg, hpg, hreg₃ tg, htg]
  obtain ⟨k₄beta, k₄F, k₄k, k₄pq, k₄lq, k₄v1, k₄one, k₄pc, k₄pnc, k₄pr, k₄lr, k₄pg, k₄tg⟩ := k₄
  have hmy₄ : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by rw [em₄, hm₃ a ha]
  have hfitQ : Fits w (F₃ + AxpyZ.alloc (PolyW.axpyL q c [1] k).length B 1 B) :=
    hfitU.of_le (by omega)
  wram_call (AxpyZ.call_exec h56 (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _)
    (by decide) hw y₄ (a := q) (b := [1]) (c := c) (k := k) (f := F₃) (Ka := B) (Kb := 1)
    (Kc := B) k₄beta k₄F k₄k (by rw [k₄pq]; exact (hq.mono_mem hmy₄).mono (by omega)) k₄lq
    (by rw [k₄v1]; exact (h1.mono_mem hmy₄).mono (by omega)) (by rw [k₄one]; rfl)
    (by rw [k₄pc, em₄]; exact (hc₁.mono_mem hm₃').mono (by omega)) hKq
    (fun x hx => by simp at hx; subst hx; norm_num) hcB hfitQ)
    with y₅ ⟨h₅res, h₅list, h₅ab, h₅hi, h₅m, h₅r⟩
  obtain ⟨F₅, hF₅e⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₅e] at h₅list h₅ab h₅hi
  have hlq₅ : y₅.mem F₃ = (PolyW.axpyL q c [1] k).length := h₅list.2.1
  have hF₃F₅ : F₃ < F₅ := by have := h₅list.1; omega
  have hreg₅ (j : Fin 84) (hj : 56 ≤ j.val := by decide) (h₁ : j ≠ pq := by decide)
      (h₂ : j ≠ frontier := by decide) : y₅.regs j = y₄.regs j := h₅r j (nb j hj) h₁ h₂
  wram_exec [h₅res, hlq₅]
  refine WP.name fun y₆ hy₆ => ?_
  have em₆ : y₆.mem = y₅.mem := by subst hy₆; rfl
  have k₆ : y₆.regs beta = radix w ∧ y₆.regs frontier = F₅ ∧ y₆.regs kk = k ∧
      y₆.regs pr = R ∧ y₆.regs lr = r.length ∧ y₆.regs pg = G ∧ y₆.regs tg = g'.length ∧
      y₆.regs pnc = F₁ := by
    subst hy₆
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hreg₅ beta, k₄beta, hF₅e, hreg₅ kk, k₄k, hreg₅ pr, k₄pr, hreg₅ lr, k₄lr,
        hreg₅ pg, k₄pg, hreg₅ tg, k₄tg, hreg₅ pnc, k₄pnc]
  obtain ⟨k₆beta, k₆F, k₆k, k₆pr, k₆lr, k₆pg, k₆tg, k₆pnc⟩ := k₆
  have hmy₆ : ∀ a < F, y₆.mem a = y.mem a := fun a ha => by
    rw [em₆, h₅m a (by omega), hmy₄ a ha]
  have hfitR : Fits w (F₅ + AxpyZ.alloc (PolyW.axpyL r (-c) g' k).length B Kg B) :=
    hfitU.of_le (by omega)
  wram_call (AxpyZ.call_exec h56 (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _)
    (by decide) hw y₆ (a := r) (b := g') (c := -c) (k := k) (f := F₅) (Ka := B) (Kb := Kg)
    (Kc := B) k₆beta k₆F k₆k (by rw [k₆pr]; exact (hr.mono_mem hmy₆).mono (by omega)) k₆lr
    (by rw [k₆pg]; exact (hg.mono_mem hmy₆).mono (by omega)) k₆tg
    (by rw [k₆pnc, em₆]
        exact ((hint₃.mono_mem fun a ha => by rw [h₅m a (by omega), em₄]).mono (by omega)))
    hKr hKg hncB hfitR)
    with y₇ ⟨h₇res, h₇list, h₇ab, h₇hi, h₇m, h₇r⟩
  obtain ⟨F₇, hF₇e⟩ : ∃ F', y₇.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₇e] at h₇list h₇ab h₇hi
  have hlr₇ : y₇.mem F₅ = (PolyW.axpyL r (-c) g' k).length := h₇list.2.1
  have hF₅F₇ : F₅ < F₇ := by have := h₇list.1; omega
  have hreg₇ (j : Fin 84) (hj : 56 ≤ j.val := by decide) (h₁ : j ≠ pr := by decide)
      (h₂ : j ≠ frontier := by decide) : y₇.regs j = y₆.regs j := h₇r j (nb j hj) h₁ h₂
  have hpq₇ : y₇.regs pq = F₃ := by
    rw [hreg₇ pq]
    subst hy₆
    wram_simp [h₅res]
  have hlq₇ : y₇.regs lq = (PolyW.axpyL q c [1] k).length := by
    rw [hreg₇ lq]
    subst hy₆
    wram_simp [hlq₅]
  wram_exec [h₇res, hlr₇]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ => ?_⟩
  · wram_simp [hpq₇, hF₇e]
    exact (h₅list.mono_mem fun a ha => by rw [h₇m a (by omega), em₆]).mono (by omega)
  · wram_simp [hpq₇]
    omega
  · wram_simp [hlq₇]
  · wram_simp [h₇res, hF₇e]
    exact h₇list
  · wram_simp
  · wram_simp [hF₇e]
    omega
  · wram_simp [hF₇e]
    unfold updAlloc
    omega
  · wram_simp
    rw [h₇m a (by omega), hmy₆ a ha]
  · wram_simp
    rw [hreg₇ j hj b₆ b₈]
    subst hy₆
    wram_simp
    rw [hreg₅ j hj b₄ b₈]
    subst hy₄
    wram_simp
    exact hreg₃ j hj b₁ b₈

/-- One step of exact division: trim `r`, compute the flag `[trim r ≠ []] · [deg r ≥ deg g]` of a
step to make, and make it (`update`) if the flag is `1`. -/
def body : Code .standard 84 := ram[
  ⟪TrimZ.call h13 pr lr frontier tr ldr dr⟫;
  s ← one - tr; s ← one - s; u ← dgr - dr; u ← one - u; s ← s * u;
  if zero < s then [ ⟪update⟫ ] else [ s ← s ];
  tt ← tt + one ]

/-- **Exact division** `divExactZ f g`: trim `g` once, write the integer `1`, the view of `[1]`
and the empty quotient at the frontier, then `|f|` steps from `([], f)`. -/
def program : Code .standard 84 := ram[
  one ← #1; zero ← #0;
  ⟪TrimZ.call h13 pg lg frontier tg plg dgr⟫;
  p1 ← frontier; *p1 ← zero; s ← p1 + one; *s ← one; s ← s + one; *s ← one;
  v1 ← s + one; s ← v1 + one; *s ← p1;
  pq ← s + one; *pq ← zero; frontier ← pq + one; lq ← #0;
  pr ← pf; lr ← lf; tt ← #0;
  while tt < lf do [ ⟪body⟫ ];
  res ← pq ]

/-- The bit bound `Kf + |f| (Kg + 1)` of all intermediate entries. -/
def bitBound (Lf Kf Kg : ℕ) : ℕ := Kf + Lf * (Kg + 1)

/-- The instruction bound of one step. -/
def stepTime (Lf B Kg : ℕ) : ℕ := TrimZ.time Lf + updTime Lf B Kg + 15

/-- The cells allocated by one step. -/
def stepAlloc (Lf B Kg : ℕ) : ℕ := 2 + updAlloc Lf B Kg

/-- The instruction bound of exact division, for `|f| = Lf`, `|g| = Lg`, entries of `f` and `g`
below `2 ^ Kf` and `2 ^ Kg`. -/
def time (Lf Lg Kf Kg : ℕ) : ℕ :=
  Lf * (stepTime Lf (bitBound Lf Kf Kg) Kg + 2) + TrimZ.time Lg + 28

/-- The cells allocated by exact division. -/
def alloc (Lf Kf Kg : ℕ) : ℕ := 8 + Lf * stepAlloc Lf (bitBound Lf Kf Kg) Kg

/-- The loop invariant after `t` steps. -/
def Inv (w Af Lf Ag Tg Dg Plg V f₀ F₀ E : ℕ) (M₀ : ℕ → ℕ) (f g : List ℤ) (t : ℕ)
    (y : Data 84) : Prop :=
  y.regs pf = Af ∧ y.regs lf = Lf ∧ y.regs pg = Ag ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs tg = Tg ∧ y.regs dgr = Dg ∧
    y.regs plg = Plg ∧ y.regs v1 = V ∧
    y.regs lq = ((divExactStep (trim g))^[t] ([], f)).1.length ∧
    IntListAt w y.mem (y.regs pq) ((divExactStep (trim g))^[t] ([], f)).1 (y.regs frontier) ∧
    f₀ ≤ y.regs pq ∧ y.regs lr = ((divExactStep (trim g))^[t] ([], f)).2.length ∧
    IntView w y.mem (y.regs pr) ((divExactStep (trim g))^[t] ([], f)).2 (y.regs frontier) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + t * E ∧ ∀ a < F₀, y.mem a = M₀ a

/-- `trim g = []` exactly when `lead g = 0`. -/
theorem length_trim_eq_zero_iff (g : List ℤ) : (trim g).length = 0 ↔ lead (trim g) = 0 := by
  rw [List.length_eq_zero_iff, lead_trim, lead_eq, Polynomial.leadingCoeff_eq_zero,
    trim_eq_nil_iff]

/-- **One step** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {f g : List ℤ}
    {Af Lf Ag Tg Dg Plg V f₀ F₀ Kf Kg : ℕ} {M₀ : ℕ → ℕ}
    (hLf : f.length = Lf) (hTg : (trim g).length = Tg) (hDg : deg g = Dg)
    (hgv : IntView w M₀ Ag (trim g) F₀) (hplg : IntAt w M₀ Plg (lead g) F₀)
    (h1v : IntView w M₀ V [1] F₀) (hKf : IntListBound f Kf) (hKg : IntListBound g Kg)
    (hfit : Fits w (F₀ + Lf * stepAlloc Lf (bitBound Lf Kf Kg) Kg)) (y : Data 84)
    (hy : Inv w Af Lf Ag Tg Dg Plg V f₀ F₀ (stepAlloc Lf (bitBound Lf Kf Kg) Kg) M₀ f g
      (y.regs tt) y)
    (hn : y.regs tt < Lf) :
    ∃ z, ExecWithin w body y z (stepTime Lf (bitBound Lf Kf Kg) Kg) ∧
      Inv w Af Lf Ag Tg Dg Plg V f₀ F₀ (stepAlloc Lf (bitBound Lf Kf Kg) Kg) M₀ f g
        (y.regs tt + 1) z ∧ z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpf, hlf, hpg, hbeta, hhalf, hone, hzero, htg, hdgr, hplgr, hv1, hlq, hq, hf₀, hlr, hr,
    hF₀, hFn, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hn hlq hq hlr hr hFn ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hq hr hF₀ hFn
  obtain ⟨Q, hQe⟩ : ∃ Q, y.regs pq = Q := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, y.regs pr = R := ⟨_, rfl⟩
  rw [hQe] at hq hf₀
  rw [hRe] at hr
  obtain ⟨B, hB⟩ : ∃ B, bitBound Lf Kf Kg = B := ⟨_, rfl⟩
  rw [hB] at hfit hFn ⊢
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc Lf B Kg = E := ⟨_, rfl⟩
  rw [hE] at hfit hFn ⊢
  have hbd := IntPolyW.divExact_iter_bound hKf hKg t
  have hlen := IntPolyW.divExact_iter_length f g t
  have hnext : (divExactStep (trim g))^[t + 1] ([], f) =
      divExactStep (trim g) ((divExactStep (trim g))^[t] ([], f)) :=
    Function.iterate_succ_apply' _ _ _
  obtain ⟨S, hSe⟩ : ∃ S, (divExactStep (trim g))^[t] ([], f) = S := ⟨_, rfl⟩
  rw [hSe] at hlq hq hlr hr hbd hlen hnext
  have hBt : Kf + t * (Kg + 1) ≤ B := by
    rw [← hB]
    unfold bitBound
    have := Nat.mul_le_mul_right (Kg + 1) hn.le
    omega
  have hKq : IntListBound S.1 B := hbd.1.mono hBt
  have hKr : IntListBound S.2 B := hbd.2.mono hBt
  have hKgt : IntListBound (trim g) Kg := IntPolyW.trim_bound hKg
  have hstep : (t + 1) * E = t * E + E := by ring
  have hnextE : (t + 1) * E ≤ Lf * E := Nat.mul_le_mul_right E hn
  have hE2 : 2 ≤ E := by rw [← hE]; unfold stepAlloc; omega
  have hF2 : Fits w (F + 2) := hfit.of_le (by omega)
  have hQF := hq.1
  have hRF := hr.1
  have hDgF : Dg ≤ F := by
    have h₁ := hgv.1
    have h₂ : deg g ≤ (trim g).length := by unfold deg; omega
    omega
  unfold body stepTime
  wram_exec
  wram_call (TrimZ.call_exec h13 (nb13 _) (nb13 _) (nb13 _) (nb13 _) (nb13 _) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hw y (l := S.2) (f := F) hFe
    (by rw [hRe]; exact hr) hlr hF2)
    with y₁ ⟨htr₁, hdr₁, hld₁, hF₁, hm₁, hr₁⟩
  have hreg₁ (j : Fin 84) (hj : 13 ≤ j.val := by decide) (b₁ : j ≠ tr := by decide)
      (b₂ : j ≠ ldr := by decide) (b₃ : j ≠ dr := by decide) (b₄ : j ≠ frontier := by decide) :
      y₁.regs j = y.regs j := hr₁ j (nb13 j hj) b₁ b₂ b₃ b₄
  obtain ⟨T, hT⟩ : ∃ T, (trim S.2).length = T := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, deg S.2 = D := ⟨_, rfl⟩
  rw [hT] at htr₁
  rw [hD] at hdr₁
  have hDg' : deg (trim g) = Dg := by rw [deg_trim, hDg]
  have hfDg : Fits w (Dg - D) := hF2.of_le (by omega)
  by_cases hd : DivDone (trim g) S.2
  · -- the division is done: the state is unchanged
    have hND : (1 - (1 - T)) * (1 - (Dg - D)) = 0 := by
      rcases IntPolyW.divDone_iff.1 hd with h | h
      · rw [hT] at h
        rw [h]
        simp
      · rw [hD, hDg'] at h
        rw [show 1 - (Dg - D) = 0 by omega, mul_zero]
    wram_exec [hreg₁ one, hone, htr₁, hreg₁ dgr, hdgr, hdr₁, hND, hreg₁ zero, hzero, hreg₁ tt, htv]
    refine ⟨by rw [hlen.1, hLf]; unfold updTime; omega, ?_, by wram_simp⟩
    unfold Inv
    rw [hnext, divExactStep, ite_eq_left hd]
    wram_simp [hreg₁ pf, hpf, hreg₁ lf, hlf, hreg₁ pg, hpg, hreg₁ beta, hbeta, hreg₁ half, hhalf,
      hreg₁ tg, htg, hreg₁ plg, hplgr, hreg₁ v1, hv1, hreg₁ lq, hlq, hreg₁ pq, hQe, hreg₁ lr, hlr,
      hreg₁ pr, hRe, hF₁, hreg₁ one, hone, hreg₁ zero, hzero, hreg₁ dgr, hdgr]
    refine ⟨(hq.mono_mem hm₁).mono (by omega), hf₀, (hr.mono_mem hm₁).mono (by omega), by omega,
      by omega, fun a ha => ?_⟩
    rw [hm₁ a (by omega), hM a ha]
  · -- a step is made
    have hND : (1 - (1 - T)) * (1 - (Dg - D)) = 1 := by
      have h := hd
      rw [IntPolyW.divDone_iff, hT, hD, hDg'] at h
      push Not at h
      rw [show 1 - (1 - T) = 1 by omega, show 1 - (Dg - D) = 1 by omega]
    have hstepq : (divExactStep (trim g) S).1 =
        PolyW.axpyL S.1 (lead S.2 / lead (trim g)) [1] (deg S.2 - deg (trim g)) := by
      rw [IntPolyW.divExactStep_eq_axpyL hd]
    have hstepr : (divExactStep (trim g) S).2 =
        PolyW.axpyL S.2 (-(lead S.2 / lead (trim g))) (trim g) (deg S.2 - deg (trim g)) := by
      rw [IntPolyW.divExactStep_eq_axpyL hd]
    have hlenq' := IntPolyW.length_divExactStep_fst_le g S
    have hlenr' := IntPolyW.length_divExactStep_snd g S
    rw [hstepq] at hlenq'
    rw [hstepr] at hlenr'
    wram_exec [hreg₁ one, hone, htr₁, hreg₁ dgr, hdgr, hdr₁, hND, hreg₁ zero, hzero]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [em₂, hm₁ a ha]
    have hm₂₀ : ∀ a < F₀, y₂.mem a = M₀ a := fun a ha => by rw [hm₂ a (by omega), hM a ha]
    have k₂ : y₂.regs pq = Q ∧ y₂.regs lq = S.1.length ∧ y₂.regs pr = R ∧
        y₂.regs lr = S.2.length ∧ y₂.regs pg = Ag ∧ y₂.regs tg = (trim g).length ∧
        y₂.regs v1 = V ∧ y₂.regs one = 1 ∧ y₂.regs zero = 0 ∧ y₂.regs beta = radix w ∧
        y₂.regs half = w / 2 ∧ y₂.regs frontier = F + 2 ∧ y₂.regs dr = deg S.2 ∧
        y₂.regs dgr = deg (trim g) ∧ y₂.regs ldr = y₁.regs ldr ∧ y₂.regs plg = Plg := by
      subst hy₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        wram_simp [hreg₁ pq, hQe, hreg₁ lq, hlq, hreg₁ pr, hRe, hreg₁ lr, hlr, hreg₁ pg, hpg,
          hreg₁ tg, htg, hTg, hreg₁ v1, hv1, hreg₁ one, hone, hreg₁ zero, hzero, hreg₁ beta,
          hbeta, hreg₁ half, hhalf, hF₁, hdr₁, hD, hreg₁ dgr, hdgr, hDg', hreg₁ plg, hplgr]
    obtain ⟨k₂pq, k₂lq, k₂pr, k₂lr, k₂pg, k₂tg, k₂v1, k₂one, k₂zero, k₂beta, k₂half, k₂F, k₂dr,
      k₂dgr, k₂ldr, k₂plg⟩ := k₂
    have hfitU : Fits w (F + 2 + updAlloc Lf B Kg) := hfit.of_le (by
      have : E = 2 + updAlloc Lf B Kg := by rw [← hE]; rfl
      omega)
    wram_call (update_exec hw y₂ (q := S.1) (r := S.2) (g' := trim g) (F := F + 2) (B := B)
      (Kg := Kg) (Lf := Lf) k₂pq k₂lq ((hq.toView.mono_mem hm₂).mono (by omega)) k₂pr k₂lr
      ((hr.mono_mem hm₂).mono (by omega)) k₂pg k₂tg ((hgv.mono_mem hm₂₀).mono (by omega)) k₂v1
      ((h1v.mono_mem hm₂₀).mono (by omega)) k₂one k₂zero k₂beta k₂half k₂F k₂dr k₂dgr
      (by rw [k₂ldr, em₂]; exact hld₁)
      (by rw [k₂plg, lead_trim]; exact (hplg.mono_mem hm₂₀).mono (by omega))
      (length_trim_eq_zero_iff g) hKq hKr hKgt (by omega) (by omega) hfitU)
      with z₁ ⟨hz₁q, hz₁Q, hz₁lq, hz₁r, hz₁lr, hz₁Flo, hz₁Fhi, hz₁m, hz₁regs⟩
    obtain ⟨Fz, hFz⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
    rw [hFz] at hz₁q hz₁r hz₁Flo hz₁Fhi
    have hregz (j : Fin 84) (hj : 56 ≤ j.val := by decide) (b₁ : j ≠ pc := by decide)
        (b₂ : j ≠ pnc := by decide) (b₃ : j ≠ kk := by decide) (b₄ : j ≠ pq := by decide)
        (b₅ : j ≠ lq := by decide) (b₆ : j ≠ pr := by decide) (b₇ : j ≠ lr := by decide)
        (b₈ : j ≠ frontier := by decide) : z₁.regs j = y₂.regs j :=
      hz₁regs j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    have k₂' : y₂.regs tt = t ∧ y₂.regs pf = Af ∧ y₂.regs lf = Lf ∧ y₂.regs dgr = Dg := by
      subst hy₂
      refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hreg₁ tt, htv, hreg₁ pf, hpf, hreg₁ lf, hlf,
        hreg₁ dgr, hdgr]
    obtain ⟨k₂tt, k₂pf, k₂lf, k₂dgr'⟩ := k₂'
    have hft : Fits w (t + 1) := hfit.of_le (by omega)
    wram_exec [hregz tt, k₂tt, hregz one, k₂one]
    refine ⟨by rw [hlen.1, hLf]; omega, ?_, by wram_simp⟩
    unfold Inv
    rw [hnext, hstepq, hstepr]
    wram_simp [hregz pf, k₂pf, hregz lf, k₂lf, hregz pg, k₂pg, hregz beta, k₂beta, hregz half,
      k₂half, hregz one, k₂one, hregz zero, k₂zero, hregz tg, k₂tg, hTg, hregz dgr, k₂dgr',
      hregz plg, k₂plg, hregz v1, k₂v1, hFz]
    have hEv : E = 2 + updAlloc Lf B Kg := by rw [← hE]; rfl
    refine ⟨hz₁lq, hz₁q, by omega, hz₁lr, hz₁r.toView, by omega, by omega, fun a ha => ?_⟩
    rw [hz₁m a (by omega), hm₂₀ a ha]

/-- **Exact division on the word RAM.** For integer views `f` at `pf` and `g` at `pg` below the
frontier `f₀`, with their lengths in `lf` and `lg`, entries below `2 ^ Kf` and `2 ^ Kg`, the radix
in `beta` and `w / 2` in `half`, the program writes `divExactZ f g` (exactly as defined, for all
inputs) at the address in `res`, at least `f₀`, within `time |f| |g| Kf Kg` instructions, advancing
the frontier to at most `f₀ + alloc |f| Kf Kg`. Memory below `f₀` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 84) {f g : List ℤ} {f₀ Kf Kg : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = f₀)
    (hf : IntView w x.mem (x.regs pf) f f₀) (hlf : x.regs lf = f.length)
    (hg : IntView w x.mem (x.regs pg) g f₀) (hlg : x.regs lg = g.length)
    (hKf : IntListBound f Kf) (hKg : IntListBound g Kg)
    (hfit : Fits w (f₀ + alloc f.length Kf Kg)) :
    ∃ y, ExecWithin w program x y (time f.length g.length Kf Kg) ∧
      f₀ ≤ y.regs res ∧ IntListAt w y.mem (y.regs res) (divExactZ f g) (y.regs frontier) ∧
      y.regs frontier ≤ f₀ + alloc f.length Kf Kg ∧ (∀ q < f₀, y.mem q = x.mem q) ∧
      y.regs pf = x.regs pf ∧ y.regs lf = f.length ∧ y.regs pg = x.regs pg ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Af, hAf⟩ : ∃ A, x.regs pf = A := ⟨_, rfl⟩
  obtain ⟨Ag, hAg⟩ : ∃ A, x.regs pg = A := ⟨_, rfl⟩
  rw [hAf] at hf ⊢
  rw [hAg] at hg ⊢
  obtain ⟨Lf, hLf⟩ : ∃ L, f.length = L := ⟨_, rfl⟩
  rw [hLf] at hlf hfit ⊢
  obtain ⟨Lg, hLg⟩ : ∃ L, g.length = L := ⟨_, rfl⟩
  rw [hLg] at hlg ⊢
  have hfit' : Fits w (f₀ + (8 + Lf * stepAlloc Lf (bitBound Lf Kf Kg) Kg)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hf8 : Fits w (f₀ + 8) := hfit'.of_le (by omega)
  have hAff := hf.1
  have hAgf := hg.1
  unfold program time
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : x₁.regs frontier = f₀ ∧ x₁.regs pg = Ag ∧ x₁.regs lg = Lg ∧
      x₁.regs beta = radix w ∧ x₁.regs half = w / 2 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hfr, hAg, hlg, hbeta, hhalf]
  obtain ⟨k₁F, k₁pg, k₁lg, k₁beta, k₁half⟩ := k₁
  wram_call (TrimZ.call_exec h13 (nb13 _) (nb13 _) (nb13 _) (nb13 _) (nb13 _) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hw x₁ (l := g) (f := f₀) k₁F
    (by rw [k₁pg, em₁]; exact hg) (by rw [k₁lg, hLg]) (hfit'.of_le (by omega)))
    with y₁ ⟨htg₁, hdg₁, hld₁, hF₁, hm₁, hr₁⟩
  have hreg₁ (j : Fin 84) (hj : 13 ≤ j.val := by decide) (b₁ : j ≠ tg := by decide)
      (b₂ : j ≠ plg := by decide) (b₃ : j ≠ dgr := by decide) (b₄ : j ≠ frontier := by decide) :
      y₁.regs j = x₁.regs j := hr₁ j (nb13 j hj) b₁ b₂ b₃ b₄
  obtain ⟨Plg, hPlg⟩ : ∃ P, y₁.regs plg = P := ⟨_, rfl⟩
  rw [hPlg] at hld₁
  have k₁' : y₁.regs zero = 0 ∧ y₁.regs one = 1 ∧ y₁.regs pf = Af ∧ y₁.regs lf = Lf := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hreg₁ _]; subst hx₁; wram_simp [hAf, hlf])
  obtain ⟨k₁zero, k₁one, k₁pf, k₁lf⟩ := k₁'
  wram_exec [hF₁, k₁zero, k₁one, k₁pf, k₁lf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀r : x₀.regs pf = Af ∧ x₀.regs lf = Lf ∧ x₀.regs pg = Ag ∧ x₀.regs beta = radix w ∧
      x₀.regs half = w / 2 ∧ x₀.regs one = 1 ∧ x₀.regs zero = 0 ∧
      x₀.regs tg = (trim g).length ∧ x₀.regs dgr = deg g ∧ x₀.regs plg = Plg ∧
      x₀.regs v1 = f₀ + 5 ∧ x₀.regs lq = 0 ∧ x₀.regs pq = f₀ + 7 ∧ x₀.regs lr = Lf ∧
      x₀.regs pr = Af ∧ x₀.regs frontier = f₀ + 8 ∧ x₀.regs tt = 0 ∧ x₀.regs lg = Lg := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [k₁pf, k₁lf, hreg₁ pg, k₁pg, hreg₁ beta, k₁beta, hreg₁ half, k₁half, k₁one,
        k₁zero, htg₁, hdg₁, hPlg, hreg₁ lg, k₁lg]
  obtain ⟨r₀pf, r₀lf, r₀pg, r₀beta, r₀half, r₀one, r₀zero, r₀tg, r₀dgr, r₀plg, r₀v1, r₀lq, r₀pq,
    r₀lr, r₀pr, r₀F, r₀tt, r₀lg⟩ := hx₀r
  have hm₀ : ∀ a < f₀ + 2, x₀.mem a = y₁.mem a := by
    intro a ha
    subst hx₀
    wram_simp
  have hm₀' : ∀ a < f₀, x₀.mem a = x.mem a := fun a ha => by
    rw [hm₀ a (by omega), hm₁ a ha, em₁]
  have e₀ : x₀.mem (f₀ + 2) = 0 ∧ x₀.mem (f₀ + 2 + 1) = 1 ∧ x₀.mem (f₀ + 2 + 2) = 1 ∧
      x₀.mem (f₀ + 5 + 1 + 0) = f₀ + 2 ∧ x₀.mem (f₀ + 7) = 0 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e₀
  have hint1 : IntAt w x₀.mem (f₀ + 2) 1 (f₀ + 8) := by
    have h := intAt_word (w := w) (m := x₀.mem) (q := f₀ + 2) (v := 1) (f := f₀ + 8)
      (one_lt_radix hw) e₁ (by rw [e₂]) e₃ (by omega)
    simpa using h
  have h1v : IntView w x₀.mem (f₀ + 5) [1] (f₀ + 8) :=
    ⟨by simp, fun i hi => by
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      rw [e₄]
      exact hint1⟩
  have hgv : IntView w x₀.mem Ag (trim g) (f₀ + 8) := by
    have h := hg.take (trim g).length
    rw [← PolyW.trim_eq_take] at h
    exact (h.mono_mem hm₀').mono (by omega)
  have hplg : IntAt w x₀.mem Plg (lead g) (f₀ + 8) :=
    (hld₁.mono_mem fun a ha => hm₀ a ha).mono (by omega)
  have hI : Inv w Af Lf Ag (trim g).length (deg g) Plg (f₀ + 5) f₀ (f₀ + 8)
      (stepAlloc Lf (bitBound Lf Kf Kg) Kg) x₀.mem f g (x₀.regs tt) x₀ := by
    rw [r₀tt]
    refine ⟨r₀pf, r₀lf, r₀pg, r₀beta, r₀half, r₀one, r₀zero, r₀tg, r₀dgr, r₀plg, r₀v1,
      by rw [r₀lq]; rfl, ?_, by omega, by rw [r₀lr, ← hLf]; rfl, ?_, by omega, by omega,
      fun a _ => rfl⟩
    · rw [r₀pq, r₀F]
      exact ⟨by simp, by rw [e₅]; rfl, fun i hi => absurd hi (by simp)⟩
    · rw [r₀pr, r₀F]
      exact (hf.mono_mem hm₀').mono (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := lf) (N := Lf)
    (T := stepTime Lf (bitBound Lf Kf Kg) Kg) (body := body)
    (fun n y => Inv w Af Lf Ag (trim g).length (deg g) Plg (f₀ + 5) f₀ (f₀ + 8)
      (stepAlloc Lf (bitBound Lf Kf Kg) Kg) x₀.mem f g n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => body_step hw hLf rfl rfl hgv hplg h1v hKf hKg
      (hfit'.of_le (by omega)) y hy hn) (by omega) hI
  rw [r₀tt, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpf', hlf', hpg', hbeta', hhalf', -, -, -, -, -, -, -, hq', hf₀', -, -, hF₀', hFn',
    hM'⟩ := hyI
  have hdz : divExactZ f g = ((divExactStep (trim g))^[Lf] ([], f)).1 := by rw [divExactZ, hLf]
  wram_exec
  refine ⟨by rw [hLg]; omega, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hf₀'
  · wram_simp
    rw [hdz]
    exact hq'
  · wram_simp
    unfold alloc
    omega
  · wram_simp
    rw [hM' q (by omega), hm₀' q hq]
  · wram_simp [hpf']
  · wram_simp [hlf']
  · wram_simp [hpg']
  · wram_simp [hbeta']
  · wram_simp [hhalf']


/-- `DivExactZW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 84 → Fin r) (hg' : g'.Injective) (hw : 2 ≤ w)
    (x : Data r) {f g : List ℤ} {f₀ Kf Kg : ℕ} (hbeta : x.regs (g' beta) = radix w)
    (hhalf : x.regs (g' half) = w / 2) (hfr : x.regs (g' frontier) = f₀)
    (hf : IntView w x.mem (x.regs (g' pf)) f f₀) (hlf : x.regs (g' lf) = f.length)
    (hg : IntView w x.mem (x.regs (g' pg)) g f₀) (hlg : x.regs (g' lg) = g.length)
    (hKf : IntListBound f Kf) (hKg : IntListBound g Kg)
    (hfit : Fits w (f₀ + alloc f.length Kf Kg)) :
    ∃ y, ExecWithin w (program.rename g') x y (time f.length g.length Kf Kg) ∧
      f₀ ≤ y.regs (g' res) ∧
      IntListAt w y.mem (y.regs (g' res)) (divExactZ f g) (y.regs (g' frontier)) ∧
      y.regs (g' frontier) ≤ f₀ + alloc f.length Kf Kg ∧ (∀ q < f₀, y.mem q = x.mem q) ∧
      y.regs (g' pf) = x.regs (g' pf) ∧ y.regs (g' lf) = f.length ∧
      y.regs (g' pg) = x.regs (g' pg) ∧ y.regs (g' beta) = radix w ∧
      y.regs (g' half) = w / 2 ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg' (exec hw (x.comap g') hbeta hhalf hfr hf hlf hg hlg hKf hKg hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `DivExactZW.program` in the bank `0, …, 83` of a file of `n ≥ 84` registers: copy the
arguments from `rpf, rlf, rpg, rlg, rbeta, rhalf, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 84 ≤ n) (rpf rlf rpg rlg rbeta rhalf rfr rres : Fin n) :
    Code .standard n :=
  let g := natBank h
  let bpf := g pf; let blf := g lf; let bpg := g pg; let blg := g lg; let bbeta := g beta
  let bhalf := g half; let bfr := g frontier; let bres := g res
  ram[ bpf ← rpf; blf ← rlf; bpg ← rpg; blg ← rlg; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling exact division.** `DivExactZW.exec` through `call`, for caller registers outside the
bank: `divExactZ f g` at the address in `rres` (at least the frontier `f₀`) and the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 84 ≤ n) {rpf rlf rpg rlg rbeta rhalf rfr rres : Fin n}
    (hrlf : ∀ i, natBank h i ≠ rlf) (hrpg : ∀ i, natBank h i ≠ rpg)
    (hrlg : ∀ i, natBank h i ≠ rlg) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {f g : List ℤ} {f₀ Kf Kg : ℕ} (hbeta : x.regs rbeta = radix w)
    (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = f₀)
    (hf : IntView w x.mem (x.regs rpf) f f₀) (hlf : x.regs rlf = f.length)
    (hg : IntView w x.mem (x.regs rpg) g f₀) (hlg : x.regs rlg = g.length)
    (hKf : IntListBound f Kf) (hKg : IntListBound g Kg)
    (hfit : Fits w (f₀ + alloc f.length Kf Kg)) :
    ∃ y, ExecWithin w (call h rpf rlf rpg rlg rbeta rhalf rfr rres) x y
        (time f.length g.length Kf Kg + 9) ∧
      f₀ ≤ y.regs rres ∧ IntListAt w y.mem (y.regs rres) (divExactZ f g) (y.regs rfr) ∧
      y.regs rfr ≤ f₀ + alloc f.length Kf Kg ∧ (∀ q < f₀, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f₀ := by subst hx₁; wram_simp [hfr]
  have e₄ : x₁.regs (natBank h pf) = x.regs rpf := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h lf) = f.length := by subst hx₁; wram_simp [hlf]
  have e₆ : x₁.regs (natBank h pg) = x.regs rpg := by subst hx₁; wram_simp
  have e₇ : x₁.regs (natBank h lg) = g.length := by subst hx₁; wram_simp [hlg]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (DivExactZW.exec hw (x₁.comap (natBank h)) (f := f) (g := g) (f₀ := f₀) e₁ e₂ e₃
    (by show IntView w x₁.mem (x₁.regs (natBank h pf)) f f₀; rw [em₁, e₄]; exact hf) e₅
    (by show IntView w x₁.mem (x₁.regs (natBank h pg)) g f₀; rw [em₁, e₆]; exact hg) e₇ hKf hKg
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hlo, hlist, hhi, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlo, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hlist
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Monotonicity of the costs, and the costs of the recorded call -/

/-- `TrimZ.time` is monotone. -/
theorem trimZ_time_mono {L L' : ℕ} (h : L ≤ L') : TrimZ.time L ≤ TrimZ.time L' := by
  unfold TrimZ.time
  omega

/-- `updTime` is monotone. -/
theorem updTime_mono {L L' B B' K K' : ℕ} (hL : L ≤ L') (hB : B ≤ B') (hK : K ≤ K') :
    updTime L B K ≤ updTime L' B' K' := by
  unfold updTime
  have h₁ := intDiv_time_mono (show B + 1 ≤ B' + 1 by omega) (show B + 1 ≤ B' + 1 by omega)
    (show K + 1 ≤ K' + 1 by omega)
  have h₂ : IntNeg.time (B + 1) ≤ IntNeg.time (B' + 1) := by unfold IntNeg.time; omega
  have h₃ := AxpyZ.time_mono hL hB (le_refl 1) hB
  have h₄ := AxpyZ.time_mono hL hB hK hB
  omega

/-- `updAlloc` is monotone. -/
theorem updAlloc_mono {L L' B B' K K' : ℕ} (hL : L ≤ L') (hB : B ≤ B') (hK : K ≤ K') :
    updAlloc L B K ≤ updAlloc L' B' K' := by
  unfold updAlloc
  have h₁ := intDiv_alloc_mono (show B + 1 ≤ B' + 1 by omega) (show B + 1 ≤ B' + 1 by omega)
    (show K + 1 ≤ K' + 1 by omega)
  have h₂ : IntNeg.alloc (B + 1) ≤ IntNeg.alloc (B' + 1) := by unfold IntNeg.alloc; omega
  have h₃ := AxpyZ.alloc_mono hL hB (le_refl 1) hB
  have h₄ := AxpyZ.alloc_mono hL hB hK hB
  omega

/-- `bitBound` is monotone. -/
theorem bitBound_mono {L L' Kf Kf' Kg Kg' : ℕ} (hL : L ≤ L') (hf : Kf ≤ Kf') (hg : Kg ≤ Kg') :
    bitBound L Kf Kg ≤ bitBound L' Kf' Kg' := by
  unfold bitBound
  have := Nat.mul_le_mul hL (show Kg + 1 ≤ Kg' + 1 by omega)
  omega

/-- `DivExactZW.time` is monotone. -/
theorem time_mono {Lf Lf' Lg Lg' Kf Kf' Kg Kg' : ℕ} (hLf : Lf ≤ Lf') (hLg : Lg ≤ Lg')
    (hf : Kf ≤ Kf') (hg : Kg ≤ Kg') : time Lf Lg Kf Kg ≤ time Lf' Lg' Kf' Kg' := by
  unfold time stepTime
  have h₁ := trimZ_time_mono hLf
  have h₂ := updTime_mono hLf (bitBound_mono hLf hf hg) hg
  have h₃ := trimZ_time_mono hLg
  have h₄ := Nat.mul_le_mul hLf (show TrimZ.time Lf + updTime Lf (bitBound Lf Kf Kg) Kg + 15 + 2 ≤
    TrimZ.time Lf' + updTime Lf' (bitBound Lf' Kf' Kg') Kg' + 15 + 2 by omega)
  omega

/-- `DivExactZW.alloc` is monotone. -/
theorem alloc_mono {Lf Lf' Kf Kf' Kg Kg' : ℕ} (hLf : Lf ≤ Lf') (hf : Kf ≤ Kf') (hg : Kg ≤ Kg') :
    alloc Lf Kf Kg ≤ alloc Lf' Kf' Kg' := by
  unfold alloc stepAlloc
  have h₂ := updAlloc_mono hLf (bitBound_mono hLf hf hg) hg
  have h₄ := Nat.mul_le_mul hLf (show 2 + updAlloc Lf (bitBound Lf Kf Kg) Kg ≤
    2 + updAlloc Lf' (bitBound Lf' Kf' Kg') Kg' by omega)
  omega

/-- A list whose entries have `⌊log₂ |a|⌋ ≤ c` is bounded by `2 ^ (c + 1)`. -/
theorem intListBound_of_log_le {l : List ℤ} {c : ℕ} (h : ∀ a ∈ l, Nat.log 2 a.natAbs ≤ c) :
    IntListBound l (c + 1) := fun a ha =>
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
    (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (h a ha)))

/-- **Exact division in the size measure of the recorded call** `LLLCall.divExact f g`
(`Factoring/Calls.lean`): for `|f|, |g| ≤ L` and entries with `⌊log₂ |a|⌋ ≤ c` (for the call of
algorithm (3.5), `c = coeffBits n λ`), the program computes `divExactZ f g` within
`time L L (c + 1) (c + 1)` instructions and `alloc L (c + 1) (c + 1)` cells. -/
theorem exec_bits {w : ℕ} (hw : 2 ≤ w) (x : Data 84) {f g : List ℤ} {f₀ L c : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = f₀)
    (hf : IntView w x.mem (x.regs pf) f f₀) (hlf : x.regs lf = f.length)
    (hg : IntView w x.mem (x.regs pg) g f₀) (hlg : x.regs lg = g.length)
    (hfL : f.length ≤ L) (hgL : g.length ≤ L) (hfc : ∀ a ∈ f, Nat.log 2 a.natAbs ≤ c)
    (hgc : ∀ a ∈ g, Nat.log 2 a.natAbs ≤ c) (hfit : Fits w (f₀ + alloc L (c + 1) (c + 1))) :
    ∃ y, ExecWithin w program x y (time L L (c + 1) (c + 1)) ∧
      f₀ ≤ y.regs res ∧ IntListAt w y.mem (y.regs res) (divExactZ f g) (y.regs frontier) ∧
      y.regs frontier ≤ f₀ + alloc L (c + 1) (c + 1) ∧ (∀ q < f₀, y.mem q = x.mem q) ∧
      y.regs pf = x.regs pf ∧ y.regs lf = f.length ∧ y.regs pg = x.regs pg ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hA := alloc_mono hfL (le_refl (c + 1)) (le_refl (c + 1))
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exec hw x hbeta hhalf hfr hf hlf hg hlg
    (intListBound_of_log_le hfc) (intListBound_of_log_le hgc) (hfit.of_le (by omega))
  exact ⟨y, hy.mono (time_mono hfL hgL le_rfl le_rfl), h₁, h₂, by omega, h₄, h₅, h₆, h₇, h₈, h₉⟩

end DivExactZW

end ShortestVectorLIP.WordRAM
