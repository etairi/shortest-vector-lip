import ShortestVectorLIP.WordRAM.Factoring.IntPolyW3
import ShortestVectorLIP.Factoring.Hensel

/-!
# Integer polynomial tools of [LLL82, §3] on the word RAM, IV: division maps

`DivMapZ.program` maps an integer list `l` entrywise by the Euclidean division by a nonzero
integer `m` (`IntDiv`, `Bignum/IntDiv.lean`), keeping the quotient or the remainder according to
a mode register `d ∈ {0, 1}`: the output is `l.map (IntPolyW.divMapF d m)`, with
`divMapF 0 m z = z / m` and `divMapF 1 m z = z % m`. So it computes the coefficientwise division
`henselDivZ m l = l.map (· / m)` of the Hensel lift (`Factoring/Hensel.lean`;
`DivMapZ.exec_henselDivZ`) and the reduction `modZ m l = l.map (· % m)` (`Factoring/PolyList.lean`;
`DivMapZ.exec_modZ`), and the division of the primitive part.

The mode is data (a register), so a single program serves both maps. The pointer to the kept result
is selected without branching, `d · resr + (1 − d) · resq`. The result list is written at the
frontier `f` (length and pointer cells), and the integers of every entry above it.

## Costs

For entries below `2 ^ K` and `|m| < 2 ^ Km`, one entry costs at most
`stepTime K Km = IntDiv.time (K + 1) (K + 1) (Km + 1) + 19` instructions and
`IntDiv.alloc (K + 1) (K + 1) (Km + 1)` cells; the map costs `time L K Km = L (stepTime + 2) + 8`
instructions and `alloc L K Km = L + 1 + L · IntDiv.alloc (K + 1) (K + 1) (Km + 1)` cells. The
quotients are again below `2 ^ K` and the remainders below `2 ^ Km` (`IntPolyW.henselDivZ_bound`,
`IntPolyW.modZ_bound`).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace IntPolyW

/-- The entrywise operation of the division map: the remainder for mode `1`, the quotient
otherwise. -/
def divMapF (d : ℕ) (m z : ℤ) : ℤ := if d = 1 then z % m else z / m

/-- The division map sends `0` to `0`. -/
theorem divMapF_zero (d : ℕ) (m : ℤ) : divMapF d m 0 = 0 := by
  unfold divMapF
  split_ifs <;> simp

/-- Mode `0` is the quotient map `henselDivZ`. -/
theorem map_divMapF_zero (m : ℤ) (l : List ℤ) : l.map (divMapF 0 m) = henselDivZ m l := by
  rw [henselDivZ]
  congr 1

/-- Mode `1` is the remainder map `modZ`. -/
theorem map_divMapF_one (m : ℤ) (l : List ℤ) : l.map (divMapF 1 m) = modZ m l := by
  rw [modZ]
  congr 1

/-- Entries of the division map. -/
theorem getD_map_divMapF (d : ℕ) (m : ℤ) (l : List ℤ) (i : ℕ) :
    (l.map (divMapF d m)).getD i 0 = divMapF d m (l.getD i 0) :=
  getD_map_of_eq (divMapF d m) (divMapF_zero d m) l i

/-- **Sizes of quotients**: dividing by `m` keeps a bound. -/
theorem henselDivZ_bound {m : ℤ} {l : List ℤ} {K : ℕ} (h : IntListBound l K) :
    IntListBound (henselDivZ m l) K := by
  intro x hx
  rw [henselDivZ] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  exact lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs z m) (h z hz)

/-- **Sizes of remainders**: the remainders modulo `m ≠ 0` are below `|m|`. -/
theorem modZ_bound {m : ℤ} (hm : m ≠ 0) {l : List ℤ} {Km : ℕ} (h : m.natAbs < 2 ^ Km) :
    IntListBound (modZ m l) Km := by
  intro x hx
  rw [modZ] at hx
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  have h0 := Int.emod_nonneg z hm
  have h1 := Int.emod_lt z hm
  omega

end IntPolyW

/-! ### The division map -/

namespace DivMapZ

/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 60 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 60 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 60 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 60 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 60 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 60 := 32
/-- The remainder of `IntDiv` (bank register `IntDiv.resr`). -/
abbrev dResr : Fin 60 := 33
/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 60 := 45
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 60 := 46
/-- Input: the pointer to the divisor `m` (preserved). -/
abbrev pm : Fin 60 := 47
/-- Input: the mode, `0` for quotients and `1` for remainders (preserved). -/
abbrev md : Fin 60 := 48
/-- The radix (preserved). -/
abbrev beta : Fin 60 := 49
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 60 := 50
/-- The frontier. -/
abbrev frontier : Fin 60 := 51
/-- Output: the address of the result. -/
abbrev res : Fin 60 := 52
/-- Constant one. -/
abbrev one : Fin 60 := 53
/-- The loop index `i`. -/
abbrev ii : Fin 60 := 54
/-- Address scratch. -/
abbrev addr : Fin 60 := 55
/-- The pointer to the entry `l_i`. -/
abbrev ent : Fin 60 := 56
/-- The selected pointer. -/
abbrev u : Fin 60 := 57
/-- Scratch: `1 − d`. -/
abbrev t : Fin 60 := 58
/-- Scratch: the quotient pointer times `1 − d`. -/
abbrev v : Fin 60 := 59

/-- A register at or above `45` is not one of the bank registers below `45`. -/
theorem ne_low {q i : Fin 60} (hq : 45 ≤ q.val) (hi : i.val < 45) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One entry: `IntDiv` of `l_i` by `m` at the frontier, and the pointer to the remainder (mode
`1`) or to the quotient (mode `0`) in the cell `f + 1 + i`. -/
def body : Code .standard 60 := ram[
  addr ← pa + ii; addr ← addr + one; ent ← *addr;
  dPa ← ent; dPb ← pm; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  frontier ← dFrontier;
  u ← dResr; u ← u * md; t ← one - md; v ← dResq; v ← v * t; u ← u + v;
  addr ← res + ii; addr ← addr + one; *addr ← u;
  ii ← ii + one ]

/-- **The division map** `l ↦ l.map (divMapF d m)`: the length and the pointer cells at the
frontier, then one division per entry. -/
def program : Code .standard 60 := ram[
  one ← #1; res ← frontier; *res ← la; addr ← res + la; frontier ← addr + one; ii ← #0;
  while ii < la do [ ⟪body⟫ ] ]

/-- The instruction bound of one entry. -/
def stepTime (K Km : ℕ) : ℕ := IntDiv.time (K + 1) (K + 1) (Km + 1) + 19

/-- The cells allocated by one entry. -/
def stepAlloc (K Km : ℕ) : ℕ := IntDiv.alloc (K + 1) (K + 1) (Km + 1)

/-- The instruction bound for a list of length `L`. -/
def time (L K Km : ℕ) : ℕ := L * (stepTime K Km + 2) + 8

/-- The cells allocated for a list of length `L`. -/
def alloc (L K Km : ℕ) : ℕ := L + 1 + L * stepAlloc K Km

/-- The loop invariant after `n` entries. -/
def Inv (w A L Pm d f E : ℕ) (M₀ : ℕ → ℕ) (r : List ℤ) (n : ℕ) (y : Data 60) : Prop :=
  y.regs pa = A ∧ y.regs la = L ∧ y.regs pm = Pm ∧ y.regs md = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧
    f + L + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + L + 1 + n * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = L ∧
    ∀ j < n, f + L + 1 ≤ y.mem (f + 1 + j) ∧
      IntAt w y.mem (y.mem (f + 1 + j)) (r.getD j 0) (y.regs frontier)

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {l : List ℤ} {m : ℤ} {d A Pm f L K Km : ℕ}
    {M₀ : ℕ → ℕ} (hd : d ≤ 1) (hm0 : m ≠ 0) (hL : l.length = L) (hl : IntView w M₀ A l f)
    (hm : IntAt w M₀ Pm m f) (hK : IntListBound l K) (hKm : m.natAbs < 2 ^ Km)
    (hfit : Fits w (f + alloc L K Km)) (y : Data 60)
    (hy : Inv w A L Pm d f (stepAlloc K Km) M₀ (l.map (IntPolyW.divMapF d m)) (y.regs ii) y)
    (hn : y.regs ii < L) :
    ∃ z, ExecWithin w body y z (stepTime K Km) ∧
      Inv w A L Pm d f (stepAlloc K Km) M₀ (l.map (IntPolyW.divMapF d m)) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hpm, hmd, hbeta, hhalf, hres, hone, hF₀, hFn, hM, hf, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hdone ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hdone
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc K Km = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  have hAf := hl.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hnext : (n + 1) * E ≤ L * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  obtain ⟨z, hz⟩ : ∃ z, l.getD n 0 = z := ⟨_, rfl⟩
  have hent : IntAt w M₀ (M₀ (A + 1 + n)) z f := hz ▸ hl.2 n (by omega)
  have hreadP : y.mem (A + n + 1) = M₀ (A + 1 + n) := by
    rw [hM _ (by omega), show A + n + 1 = A + 1 + n by omega]
  have hentF : IntAt w y.mem (M₀ (A + 1 + n)) z F := (hent.mono_mem hM).mono (by omega)
  have hmF : IntAt w y.mem Pm m F := (hm.mono_mem hM).mono (by omega)
  have hzK : z.natAbs < 2 ^ K := hz ▸ hK.getD n
  have hdm := digitLen_natAbs_le_succ hw hKm
  have hTd := intDiv_time_mono (log_natAbs_succ_le hzK) (digitLen_natAbs_le_succ hw hzK) hdm
  have hAd := intDiv_alloc_mono (log_natAbs_succ_le hzK) (digitLen_natAbs_le_succ hw hzK) hdm
  have hEv : E = IntDiv.alloc (K + 1) (K + 1) (Km + 1) := by rw [← hE]; rfl
  have hfA : Fits w (A + n + 1) := hfit.of_le (by omega)
  unfold body stepTime
  wram_exec [hpa, hnv, hone, hreadP, hpm, hbeta, hhalf, hFe]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntDiv.exec hw (y₁.comap (natBank (k := 45) (n := 60) (by norm_num)))
    (z := z) (d := m) (f := F)
    (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hhalf])
    (by show y₁.regs dFrontier = F; subst hy₁; wram_simp [hFe])
    (by show IntAt w y₁.mem (y₁.regs dPa) z F; rw [em₁]; subst hy₁; wram_simp; exact hentF)
    (by show IntAt w y₁.mem (y₁.regs dPb) m F; rw [em₁]; subst hy₁; wram_simp [hpm]
        exact hmF)
    hm0 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hR₂, hQ₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hRe⟩ : ∃ R, y₂.regs dResr = R := ⟨_, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, y₂.regs dResq = Q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  replace hr₂ : F ≤ R := hRe ▸ hr₂
  replace hR₂ : IntAt w y₂.mem R (z % m) Q := hRe ▸ hQe ▸ hR₂
  replace hQ₂ : IntAt w y₂.mem Q (z / m) F₂ := hQe ▸ hF₂e ▸ hQ₂
  replace hF₂ : F₂ ≤ F + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w m.natAbs) := hF₂e ▸ hF₂
  have hRQ : R < Q := hR₂.lt
  have hQF : Q < F₂ := hQ₂.lt
  have hm₂' : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 60, 45 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  obtain ⟨Rm, hRm⟩ : ∃ v, (if d = 1 then R else 0) = v := ⟨_, rfl⟩
  obtain ⟨Qm, hQm⟩ : ∃ v, (if d = 1 then 0 else Q) = v := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ v, (if d = 1 then R else Q) = v := ⟨_, rfl⟩
  have e₁ : R * d = Rm := by
    rw [← hRm]
    split_ifs with h
    · rw [h, mul_one]
    · rw [show d = 0 by omega, mul_zero]
  have e₂ : Q * (1 - d) = Qm := by
    rw [← hQm]
    split_ifs with h
    · rw [h, Nat.sub_self, mul_zero]
    · rw [show d = 0 by omega, Nat.sub_zero, mul_one]
  have e₃ : Rm + Qm = P := by
    rw [← hRm, ← hQm, ← hP]
    split_ifs <;> simp
  have fRm : Fits w Rm := hfit.of_le (by rw [← hRm]; split_ifs <;> omega)
  have fQm : Fits w Qm := hfit.of_le (by rw [← hQm]; split_ifs <;> omega)
  have fP : Fits w P := hfit.of_le (by rw [← hP]; split_ifs <;> omega)
  have hPint : IntAt w y₂.mem P (IntPolyW.divMapF d m z) F₂ := by
    rw [← hP, IntPolyW.divMapF]
    split_ifs
    · exact hR₂.mono hQF.le
    · exact hQ₂
  have hPlo : F ≤ P := by rw [← hP]; split_ifs <;> omega
  have k₂ : y₂.regs md = d ∧ y₂.regs one = 1 ∧ y₂.regs res = f ∧ y₂.regs ii = n := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hmd, hone, hres, hnv])
  obtain ⟨k₂md, k₂one, k₂res, k₂ii⟩ := k₂
  wram_exec [hRe, hQe, hF₂e, k₂md, k₂one, k₂res, k₂ii, e₁, e₂, e₃]
  refine ⟨?_, by wram_simp⟩
  have hthru : ∀ q : Fin 60, 45 ≤ q.val → q ≠ addr → q ≠ ent → q ≠ frontier → q ≠ u → q ≠ t →
      q ≠ v → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆
    have c₁ : q ≠ dPa := ne_low hq (by decide)
    have c₂ : q ≠ dPb := ne_low hq (by decide)
    have c₃ : q ≠ dBeta := ne_low hq (by decide)
    have c₄ : q ≠ dHalf := ne_low hq (by decide)
    have c₅ : q ≠ dFrontier := ne_low hq (by decide)
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have hreg (q : Fin 60) (hq : 45 ≤ q.val := by decide) (b₁ : q ≠ addr := by decide)
      (b₂ : q ≠ ent := by decide) (b₃ : q ≠ frontier := by decide) (b₄ : q ≠ u := by decide)
      (b₅ : q ≠ t := by decide) (b₆ : q ≠ v := by decide) : y₂.regs q = y.regs q :=
    hthru q hq b₁ b₂ b₃ b₄ b₅ b₆
  unfold Inv
  wram_simp [hreg pa, hreg la, hreg pm, hreg beta, hreg half, k₂md, k₂res, k₂one, hpa, hla, hpm,
    hbeta, hhalf]
  simp only [Data.write_mem, Data.set_mem]
  have hmy : ∀ a' < F, y₂.mem a' = y.mem a' := hm₂'
  refine ⟨by omega, by omega, fun a' ha' => ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega), hmy a' (by omega)]
    exact hM a' ha'
  · rw [hmy f (by omega)]
    exact hf
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨hlo, hint⟩ := hdone j hj
      rw [Function.update_of_ne (by omega), hmy _ (by omega)]
      refine ⟨hlo, ?_⟩
      exact ((hint.mono_mem fun a' ha' => hmy a' ha').mono (by omega)).frame fun b' hb' _ =>
        Function.update_of_ne (by omega) _ _
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]
      refine ⟨by omega, ?_⟩
      rw [IntPolyW.getD_map_divMapF, hz]
      exact hPint.frame fun b' hb' _ => Function.update_of_ne (by omega) _ _

/-- **The division map.** For an integer view `l` at `pa` below the frontier `f`, with its length
in `la`, a nonzero integer `m` at `pm`, the mode `d ≤ 1` in `md`, the radix in `beta` and `w / 2`
in `half`, with entries below `2 ^ K` and `|m| < 2 ^ Km`, the program writes
`l.map (divMapF d m)` (quotients by `m` for `d = 0`, remainders for `d = 1`) at `f` (fresh integers
above `f`), leaves `f` in `res` and advances the frontier to at most `f + alloc |l| K Km`, within
`time |l| K Km` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 60) {l : List ℤ} {m : ℤ} {d f K Km : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hmd : x.regs md = d) (hd : d ≤ 1) (hl : IntView w x.mem (x.regs pa) l f)
    (hla : x.regs la = l.length) (hm : IntAt w x.mem (x.regs pm) m f) (hm0 : m ≠ 0)
    (hK : IntListBound l K) (hKm : m.natAbs < 2 ^ Km)
    (hfit : Fits w (f + alloc l.length K Km)) :
    ∃ y, ExecWithin w program x y (time l.length K Km) ∧
      y.regs res = f ∧ IntListAt w y.mem f (l.map (IntPolyW.divMapF d m)) (y.regs frontier) ∧
      IntListAbove w y.mem f (l.map (IntPolyW.divMapF d m)) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc l.length K Km ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length ∧ y.regs pm = x.regs pm ∧ y.regs md = d ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ P, x.regs pm = P := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  rw [hPm] at hm ⊢
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  rw [hL] at hla hfit ⊢
  have hfit' : Fits w (f + (L + 1 + L * stepAlloc K Km)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hl.1
  unfold program
  wram_exec [hla, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A L Pm d f (stepAlloc K Km) x.mem (l.map (IntPolyW.divMapF d m))
      (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hPm, hla, hf, hmd, hbeta, hhalf]
    simp only [Data.write_mem, Data.set_mem]
    exact ⟨le_rfl, by omega, fun a ha => Function.update_of_ne (by omega) _ _,
      fun j hj => hj.elim⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la) (N := L)
    (T := stepTime K Km) (body := body)
    (fun n y => Inv w A L Pm d f (stepAlloc K Km) x.mem (l.map (IntPolyW.divMapF d m)) n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => body_step hw hd hm0 hL hl hm hK hKm hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hpm', hmd', hbeta', hhalf', hres', -, hF₀', hFn', hM', hf', hdone⟩ := hyI
  have hab : IntListAbove w y.mem f (l.map (IntPolyW.divMapF d m)) f (y.regs frontier) := by
    refine ⟨le_rfl, ⟨by rw [List.length_map]; omega, by rw [hf', List.length_map, hL],
      fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [← List.getD_eq_getElem _ 0 hi]
      exact (hdone i (by rw [List.length_map] at hi; omega)).2
    · have := (hdone i (by rw [List.length_map] at hi; omega)).1
      omega
  refine ⟨by unfold time; omega, hres', hab.2.1, hab, by unfold alloc; omega, hM', hpa', hla',
    hpm', hmd', hbeta', hhalf'⟩

/-- `DivMapZ.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 60 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {m : ℤ} {d f K Km : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f) (hmd : x.regs (g md) = d)
    (hd : d ≤ 1) (hl : IntView w x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hm : IntAt w x.mem (x.regs (g pm)) m f) (hm0 : m ≠ 0) (hK : IntListBound l K)
    (hKm : m.natAbs < 2 ^ Km) (hfit : Fits w (f + alloc l.length K Km)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length K Km) ∧
      y.regs (g res) = f ∧
      IntListAt w y.mem f (l.map (IntPolyW.divMapF d m)) (y.regs (g frontier)) ∧
      IntListAbove w y.mem f (l.map (IntPolyW.divMapF d m)) f (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc l.length K Km ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g md) = d ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hmd hd hl hla hm hm0 hK hKm hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-- Call `DivMapZ.program` in the bank `0, …, 59` of a file of `n ≥ 60` registers: copy the
arguments from `rpa, rla, rpm, rmd, rbeta, rhalf, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 60 ≤ n) (rpa rla rpm rmd rbeta rhalf rfr rres : Fin n) :
    Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpm := g pm; let bmd := g md; let bbeta := g beta
  let bhalf := g half; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpm ← rpm; bmd ← rmd; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the division map.** `DivMapZ.exec` through `call`, for caller registers outside the
bank: `l.map (divMapF d m)` at the frontier `f`, its address in `rres` and the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 60 ≤ n) {rpa rla rpm rmd rbeta rhalf rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpm : ∀ i, natBank h i ≠ rpm)
    (hrmd : ∀ i, natBank h i ≠ rmd) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {l : List ℤ} {m : ℤ} {d f K Km : ℕ} (hbeta : x.regs rbeta = radix w)
    (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f) (hmd : x.regs rmd = d) (hd : d ≤ 1)
    (hl : IntView w x.mem (x.regs rpa) l f) (hla : x.regs rla = l.length)
    (hm : IntAt w x.mem (x.regs rpm) m f) (hm0 : m ≠ 0) (hK : IntListBound l K)
    (hKm : m.natAbs < 2 ^ Km) (hfit : Fits w (f + alloc l.length K Km)) :
    ∃ y, ExecWithin w (call h rpa rla rpm rmd rbeta rhalf rfr rres) x y
        (time l.length K Km + 9) ∧
      y.regs rres = f ∧ IntListAt w y.mem f (l.map (IntPolyW.divMapF d m)) (y.regs rfr) ∧
      IntListAbove w y.mem f (l.map (IntPolyW.divMapF d m)) f (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc l.length K Km ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₄ : x₁.regs (natBank h md) = d := by subst hx₁; wram_simp [hmd]
  have e₅ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have e₇ : x₁.regs (natBank h pm) = x.regs rpm := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (DivMapZ.exec hw (x₁.comap (natBank h)) (l := l) (m := m) (f := f) e₁ e₂ e₃ e₄ hd
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₅]; exact hl) e₆
    (by show IntAt w x₁.mem (x₁.regs (natBank h pm)) m f; rw [em₁, e₇]; exact hm) hm0 hK hKm
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hab, hhi, hmem, -, -, -, -, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, ?_, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hlist
  · wram_simp
    exact hab
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- **Coefficientwise division** `henselDivZ m l = l.map (· / m)` of the Hensel lift: `DivMapZ` in
mode `0`. -/
theorem exec_henselDivZ {w : ℕ} (hw : 2 ≤ w) (x : Data 60) {l : List ℤ} {m : ℤ} {f K Km : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hmd : x.regs md = 0) (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length)
    (hm : IntAt w x.mem (x.regs pm) m f) (hm0 : m ≠ 0) (hK : IntListBound l K)
    (hKm : m.natAbs < 2 ^ Km) (hfit : Fits w (f + alloc l.length K Km)) :
    ∃ y, ExecWithin w program x y (time l.length K Km) ∧
      y.regs res = f ∧ IntListAt w y.mem f (henselDivZ m l) (y.regs frontier) ∧
      IntListAbove w y.mem f (henselDivZ m l) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc l.length K Km ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length ∧ y.regs pm = x.regs pm ∧ y.regs md = 0 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  rw [← IntPolyW.map_divMapF_zero]
  exact exec hw x hbeta hhalf hf hmd (by norm_num) hl hla hm hm0 hK hKm hfit

/-- **Reduction modulo `m`** `modZ m l = l.map (· % m)`: `DivMapZ` in mode `1`. -/
theorem exec_modZ {w : ℕ} (hw : 2 ≤ w) (x : Data 60) {l : List ℤ} {m : ℤ} {f K Km : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hmd : x.regs md = 1) (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length)
    (hm : IntAt w x.mem (x.regs pm) m f) (hm0 : m ≠ 0) (hK : IntListBound l K)
    (hKm : m.natAbs < 2 ^ Km) (hfit : Fits w (f + alloc l.length K Km)) :
    ∃ y, ExecWithin w program x y (time l.length K Km) ∧
      y.regs res = f ∧ IntListAt w y.mem f (modZ m l) (y.regs frontier) ∧
      IntListAbove w y.mem f (modZ m l) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc l.length K Km ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length ∧ y.regs pm = x.regs pm ∧ y.regs md = 1 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  rw [← IntPolyW.map_divMapF_one]
  exact exec hw x hbeta hhalf hf hmd le_rfl hl hla hm hm0 hK hKm hfit

end DivMapZ

end ShortestVectorLIP.WordRAM
