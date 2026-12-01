import ShortestVectorLIP.WordRAM.Factoring.IntPolyW5

/-!
# Integer polynomial tools of [LLL82, §3] on the word RAM, VI: content and primitive part

`PrimPartZW.program` computes, for an integer list `l` (`Factoring/PolyList.lean`),

* the content `contentZ l = l.foldr (fun a c => Int.gcd a c) 0`, as the canonical block of a
  natural number: the fold from the last entry to the first, one `NatGcd` (`Bignum/Gcd.lean`) of
  the magnitude block of the entry and the running content per entry, from the block `[0]`;
* the signed content `primSign l = ± contentZ l` with the sign of `lead l`: a copy of the content
  as an integer (`IntOfNat`) whose sign cell is overwritten by the sign cell of `lead l` (`TrimZ`);
  for the content `0` the leading coefficient is `0` and the sign cell stays `0`;
* the primitive part `primPartZ l`: the division map (`DivMapZ`, quotients) by `primSign l`, or by
  `1` when the content is `0` (then `primPartZ l = l = l.map (· / 1)`, `primPartZ_eq_map`); the
  divisor pointer is selected without branching by the indicator of a nonzero digit count of the
  content.

## Costs

For entries below `2 ^ K`, the running content is below `2 ^ K` (`contentZ_lt`), so one gcd costs
at most `NatGcd.time (2 K + 2) (2 K + 2)` instructions and `NatGcd.alloc (2 K + 2) (2 K + 2)`
cells; the whole program costs `time |l| K` instructions and `alloc |l| K` cells (closed forms
below), dominated by `|l|` gcds and the division map with divisor below `2 ^ (K + 1)`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace IntPolyW

/-- The content of a suffix, one entry further: `gcd |l_i| (content of the rest)`. -/
theorem contentZ_drop (l : List ℤ) {i : ℕ} (hi : i < l.length) :
    contentZ (l.drop i) = Nat.gcd (l.getD i 0).natAbs (contentZ (l.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons hi, contentZ_cons, List.getD_eq_getElem _ _ hi]
  rfl

/-- **Size of the content**: below `2 ^ K` for entries below `2 ^ K`. -/
theorem contentZ_lt {l : List ℤ} {K : ℕ} (h : IntListBound l K) : contentZ l < 2 ^ K := by
  induction l with
  | nil => exact Nat.two_pow_pos K
  | cons a l ih =>
    rw [contentZ_cons]
    have ha := h a List.mem_cons_self
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change Nat.gcd a.natAbs (contentZ l) < 2 ^ K
    rcases Nat.eq_zero_or_pos a.natAbs with h0 | h0
    · rw [h0, Nat.gcd_zero_left]
      exact ih'
    · exact lt_of_le_of_lt (Nat.gcd_le_left _ h0) ha

/-- The content of a bounded suffix is bounded. -/
theorem contentZ_drop_lt {l : List ℤ} {K : ℕ} (h : IntListBound l K) (i : ℕ) :
    contentZ (l.drop i) < 2 ^ K :=
  contentZ_lt fun x hx => h x (List.mem_of_mem_drop hx)

/-- The magnitude of the signed content is the content. -/
theorem natAbs_primSign (l : List ℤ) : (primSign l).natAbs = contentZ l := by
  unfold primSign
  split_ifs <;> simp

/-- A list of content `0` has leading coefficient `0`. -/
theorem lead_eq_zero_of_contentZ {l : List ℤ} (h : contentZ l = 0) : lead l = 0 := by
  rw [PolyW.lead_eq_getD]
  split_ifs
  · rfl
  · rcases lt_or_ge ((trim l).length - 1) l.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      have := contentZ_dvd (List.getElem_mem hi)
      rw [h, Nat.cast_zero, zero_dvd_iff] at this
      exact this
    · rw [List.getD_eq_default _ _ hi]

/-- **The primitive part as a division map**: by `primSign l`, or by `1` if the content is `0`. -/
theorem primPartZ_eq_map (l : List ℤ) :
    primPartZ l = l.map (divMapF 0 (if contentZ l = 0 then 1 else primSign l)) := by
  unfold primPartZ
  by_cases h : contentZ l = 0
  · have hs : primSign l = 0 := by
      have := natAbs_primSign l
      rw [h] at this
      exact Int.natAbs_eq_zero.1 this
    rw [ite_eq_left hs, ite_eq_left h]
    conv_lhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro a _
    simp [divMapF]
  · have hs : primSign l ≠ 0 := by
      intro hs
      apply h
      have := natAbs_primSign l
      rw [hs] at this
      simpa using this.symm
    rw [ite_eq_right hs, ite_eq_right h]
    rfl

end IntPolyW

/-- `NatGcd.time` is monotone. -/
theorem natGcd_time_mono' {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') :
    NatGcd.time n d ≤ NatGcd.time n' d' := by
  unfold NatGcd.time
  gcongr

/-- `NatGcd.alloc` is monotone. -/
theorem natGcd_alloc_mono' {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') :
    NatGcd.alloc n d ≤ NatGcd.alloc n' d' := by
  unfold NatGcd.alloc
  gcongr

/-! ### Content, signed content and primitive part on the word RAM -/

namespace PrimPartZW

/-- The first operand of `NatGcd` (bank register `NatGcd.pa`). -/
abbrev gPa : Fin 83 := 16
/-- The second operand of `NatGcd` (bank register `NatGcd.pb`). -/
abbrev gPb : Fin 83 := 17
/-- The radix of `NatGcd` (bank register `NatGcd.beta`). -/
abbrev gBeta : Fin 83 := 18
/-- The half width of `NatGcd` (bank register `NatGcd.half`). -/
abbrev gHalf : Fin 83 := 19
/-- The frontier of `NatGcd` (bank register `NatGcd.frontier`). -/
abbrev gFrontier : Fin 83 := 20
/-- The result of `NatGcd` (bank register `NatGcd.res`). -/
abbrev gRes : Fin 83 := 21
/-- The source of `IntOfNat` (bank register `IntOfNat.pa`). -/
abbrev oPa : Fin 83 := 11
/-- The radix of `IntOfNat` (bank register `IntOfNat.beta`). -/
abbrev oBeta : Fin 83 := 12
/-- The frontier of `IntOfNat` (bank register `IntOfNat.frontier`). -/
abbrev oFrontier : Fin 83 := 13
/-- The result of `IntOfNat` (bank register `IntOfNat.res`). -/
abbrev oRes : Fin 83 := 14
/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 83 := 60
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 83 := 61
/-- The radix (preserved). -/
abbrev beta : Fin 83 := 62
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 83 := 63
/-- The frontier. -/
abbrev frontier : Fin 83 := 64
/-- Output: the address of the primitive part. -/
abbrev res : Fin 83 := 65
/-- Output: the address of the integer `primSign l`. -/
abbrev psg : Fin 83 := 66
/-- Output: the address of the block of `contentZ l` (the running content in the loop). -/
abbrev pct : Fin 83 := 67
/-- Constant one. -/
abbrev one : Fin 83 := 68
/-- Constant zero. -/
abbrev zero : Fin 83 := 69
/-- The loop counter `t`. -/
abbrev tt : Fin 83 := 70
/-- The index `i = |l| − 1 − t`. -/
abbrev ii : Fin 83 := 71
/-- Address scratch. -/
abbrev addr : Fin 83 := 72
/-- The address of the magnitude block of `l_i`. -/
abbrev ent : Fin 83 := 73
/-- The trimmed length of `l`. -/
abbrev tl : Fin 83 := 74
/-- The pointer to `lead l`. -/
abbrev ld : Fin 83 := 75
/-- The degree of `l`. -/
abbrev dg : Fin 83 := 76
/-- The sign cell of `lead l`. -/
abbrev sg : Fin 83 := 77
/-- The address of the integer `1`. -/
abbrev p1 : Fin 83 := 78
/-- Scratch. -/
abbrev s : Fin 83 := 79
/-- Scratch: the indicator of a nonzero content. -/
abbrev u : Fin 83 := 80
/-- Scratch. -/
abbrev v : Fin 83 := 81
/-- The pointer to the divisor. -/
abbrev pd : Fin 83 := 82

/-- A register at or above `60` is not one of the bank registers below `60`. -/
theorem ne_low {q i : Fin 83} (hq : 60 ≤ q.val) (hi : i.val < 60) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 83 := by norm_num

/-- The bank of `DivMapZ`. -/
theorem h60 : 60 ≤ 83 := by norm_num

/-- A register of the program outside the bank of `TrimZ`. -/
theorem nb13 (j : Fin 83) (hj : 13 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 hj i

/-- A register of the program outside the bank of `DivMapZ`. -/
theorem nb60 (j : Fin 83) (hj : 60 ≤ j.val := by decide) : ∀ i, natBank h60 i ≠ j :=
  fun i => natBank_ne h60 hj i

/-- One entry of the content fold, from the last entry to the first: the gcd of the magnitude of
`l_i` and the running content (`NatGcd`). -/
def body : Code .standard 83 := ram[
  ii ← la - tt; ii ← ii - one;
  addr ← pa + ii; addr ← addr + one; ent ← *addr; ent ← ent + one;
  gPa ← ent; gPb ← pct; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪NatGcd.program.rename (natBank (by norm_num))⟫;
  pct ← gRes; frontier ← gFrontier;
  tt ← tt + one ]

/-- **Content, signed content and primitive part**: trim `l` (for `lead l`), the content fold from
the block `[0]`, the integer `primSign l`, the integer `1`, the divisor pointer, and the division
map. -/
def program : Code .standard 83 := ram[
  one ← #1; zero ← #0;
  ⟪TrimZ.call h13 pa la frontier tl ld dg⟫;
  pct ← frontier; *pct ← zero; frontier ← pct + one; tt ← #0;
  while tt < la do [ ⟪body⟫ ];
  oPa ← pct; oBeta ← beta; oFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  psg ← oRes; frontier ← oFrontier;
  sg ← *ld; *psg ← sg;
  p1 ← frontier; *p1 ← zero; s ← p1 + one; *s ← one; s ← s + one; *s ← one; frontier ← s + one;
  u ← *pct; u ← one - u; u ← one - u; v ← psg * u; s ← one - u; s ← s * p1; pd ← v + s;
  ⟪DivMapZ.call h60 pa la pd zero beta half frontier res⟫ ]

/-- The instruction bound of one gcd of the fold, for entries below `2 ^ K`. -/
def stepTime (K : ℕ) : ℕ := NatGcd.time (2 * K + 2) (2 * K + 2) + 16

/-- The cells allocated by one gcd of the fold. -/
def stepAlloc (K : ℕ) : ℕ := NatGcd.alloc (2 * K + 2) (2 * K + 2)

/-- The instruction bound, for a list of length `L` with entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ :=
  L * (stepTime K + 2) + TrimZ.time L + IntOfNat.time (K + 1) + DivMapZ.time L K (K + 1) + 45

/-- The cells allocated: the zero integer of `TrimZ`, the block `[0]`, the fold, the signed
content, the integer `1` and the division map. -/
def alloc (L K : ℕ) : ℕ :=
  6 + L * stepAlloc K + IntOfNat.alloc (K + 1) + DivMapZ.alloc L K (K + 1)

/-- The invariant of the content fold after `t` entries. -/
def Inv (w A L Ld F₀ E : ℕ) (M₀ : ℕ → ℕ) (l : List ℤ) (t : ℕ) (y : Data 83) : Prop :=
  y.regs pa = A ∧ y.regs la = L ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs ld = Ld ∧
    NatAt w y.mem (y.regs pct) (contentZ (l.drop (L - t))) (y.regs frontier) ∧
    F₀ ≤ y.regs pct + 1 ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + t * E ∧ ∀ a < F₀, y.mem a = M₀ a

/-- **One entry of the content fold** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {l : List ℤ} {A L Ld F₀ K : ℕ} {M₀ : ℕ → ℕ}
    (hL : l.length = L) (hl : IntView w M₀ A l F₀) (hK : IntListBound l K)
    (hfit : Fits w (F₀ + L * stepAlloc K)) (y : Data 83)
    (hy : Inv w A L Ld F₀ (stepAlloc K) M₀ l (y.regs tt) y) (hn : y.regs tt < L) :
    ∃ z, ExecWithin w body y z (stepTime K) ∧ Inv w A L Ld F₀ (stepAlloc K) M₀ l (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpa, hla, hbeta, hhalf, hone, hzero, hld, hC, -, hF₀, hFn, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hn hC hFn ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hC hF₀ hFn
  obtain ⟨Pc, hPc⟩ : ∃ P, y.regs pct = P := ⟨_, rfl⟩
  rw [hPc] at hC
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc K = E := ⟨_, rfl⟩
  rw [hE] at hfit hFn ⊢
  obtain ⟨i, hi⟩ : ∃ i, L - t - 1 = i := ⟨_, rfl⟩
  have hil : i < l.length := by omega
  have hdrop : L - (t + 1) = i := by omega
  have hAf := hl.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hnext : (t + 1) * E ≤ L * E := Nat.mul_le_mul_right E hn
  have hstep : (t + 1) * E = t * E + E := by ring
  obtain ⟨z, hz⟩ : ∃ z, l.getD i 0 = z := ⟨_, rfl⟩
  have hent : IntAt w M₀ (M₀ (A + 1 + i)) z F₀ := hz ▸ hl.2 i hil
  have hread : y.mem (A + i + 1) = M₀ (A + 1 + i) := by
    rw [hM _ (by omega), show A + i + 1 = A + 1 + i by omega]
  have hentF : NatAt w y.mem (M₀ (A + 1 + i) + 1) z.natAbs F :=
    ((hent.mono_mem hM).mono (by omega)).2
  have hzK : z.natAbs < 2 ^ K := hz ▸ hK.getD i
  have hCK : contentZ (l.drop (L - t)) < 2 ^ K := IntPolyW.contentZ_drop_lt hK _
  have hTg := natGcd_time_mono' (n' := 2 * K + 2) (d' := 2 * K + 2)
    (show Nat.log 2 z.natAbs + Nat.log 2 (contentZ (l.drop (L - t))) + 2 ≤ 2 * K + 2 by
      have := log_le_of_le_two_pow hzK.le
      have := log_le_of_le_two_pow hCK.le
      omega)
    (show digitLen w z.natAbs + digitLen w (contentZ (l.drop (L - t))) ≤ 2 * K + 2 by
      have := digitLen_natAbs_le_succ hw hzK
      have := digitLen_le_of_le_two_pow hw hCK.le
      omega)
  have hAg := natGcd_alloc_mono' (n' := 2 * K + 2) (d' := 2 * K + 2)
    (show Nat.log 2 z.natAbs + Nat.log 2 (contentZ (l.drop (L - t))) + 2 ≤ 2 * K + 2 by
      have := log_le_of_le_two_pow hzK.le
      have := log_le_of_le_two_pow hCK.le
      omega)
    (show digitLen w z.natAbs + digitLen w (contentZ (l.drop (L - t))) ≤ 2 * K + 2 by
      have := digitLen_natAbs_le_succ hw hzK
      have := digitLen_le_of_le_two_pow hw hCK.le
      omega)
  have hEv : E = NatGcd.alloc (2 * K + 2) (2 * K + 2) := by rw [← hE]; rfl
  have hfA : Fits w (A + i + 1) := hfit.of_le (by omega)
  have hfP : Fits w (M₀ (A + 1 + i) + 1) := hfit.of_le (by have := hentF.lt; omega)
  have hfi : Fits w (t + 1) := hfit.of_le (by
    have : L ≤ L * E := Nat.le_mul_of_pos_right _ (by rw [hEv]; unfold NatGcd.alloc; omega)
    omega)
  unfold body stepTime
  wram_exec [hla, htv, hone, hpa, hi, hread, hPc, hbeta, hhalf, hFe]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatGcd.exec hw (y₁.comap (natBank (k := 32) (n := 83) (by norm_num)))
    (A := z.natAbs) (B := contentZ (l.drop (L - t))) (f := F)
    (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hhalf])
    (by show y₁.regs gFrontier = F; subst hy₁; wram_simp [hFe])
    (by show Holds w y₁.mem (y₁.regs gPa) _; rw [em₁]; subst hy₁; wram_simp; exact hentF.1)
    (by show blockEnd w (y₁.regs gPa) _ ≤ F; subst hy₁; wram_simp; exact hentF.2)
    (by show Holds w y₁.mem (y₁.regs gPb) _; rw [em₁]; subst hy₁; wram_simp; exact hC.1)
    (by show blockEnd w (y₁.regs gPb) _ ≤ F; subst hy₁; wram_simp; exact hC.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs gFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs gRes = F := hres₂
  replace hlo₂ : blockEnd w F (Nat.gcd z.natAbs (contentZ (l.drop (L - t)))) ≤ F₂ := hF₂e ▸ hlo₂
  replace hhi₂ : F₂ ≤ F + NatGcd.alloc (Nat.log 2 z.natAbs +
      Nat.log 2 (contentZ (l.drop (L - t))) + 2)
      (digitLen w z.natAbs + digitLen w (contentZ (l.drop (L - t)))) := hF₂e ▸ hhi₂
  have hFF₂ : F < F₂ := by unfold blockEnd at hlo₂; omega
  have g₂ : ∀ q : Fin 83, 32 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hcont : Nat.gcd z.natAbs (contentZ (l.drop (L - t))) = contentZ (l.drop (L - (t + 1))) := by
    rw [hdrop, IntPolyW.contentZ_drop l hil, hz, show i + 1 = L - t by omega]
  rw [hcont] at hH₂ hlo₂
  have hthru : ∀ q : Fin 83, 60 ≤ q.val → q ≠ ii → q ≠ addr → q ≠ ent → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃
    have c₁ : q ≠ gPa := ne_low hq (by decide)
    have c₂ : q ≠ gPb := ne_low hq (by decide)
    have c₃ : q ≠ gBeta := ne_low hq (by decide)
    have c₄ : q ≠ gHalf := ne_low hq (by decide)
    have c₅ : q ≠ gFrontier := ne_low hq (by decide)
    rw [g₂ q (by omega)]
    subst hy₁
    wram_simp
  have hreg (q : Fin 83) (hq : 60 ≤ q.val := by decide) (b₁ : q ≠ ii := by decide)
      (b₂ : q ≠ addr := by decide) (b₃ : q ≠ ent := by decide) : y₂.regs q = y.regs q :=
    hthru q hq b₁ b₂ b₃
  wram_exec [hres₂, hF₂e, hreg tt, htv, hreg one, hone]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hreg pa, hpa, hreg la, hla, hreg beta, hbeta, hreg half, hhalf, hreg one, hone,
    hreg zero, hzero, hreg ld, hld]
  refine ⟨⟨hH₂, hlo₂⟩, by omega, by omega, by omega, fun a ha => ?_⟩
  rw [hmem₂ a (by omega), em₁, hM a ha]

/-- **Content, signed content and primitive part.** For an integer view `l` at `pa` below the
frontier `f`, with its length in `la` and entries below `2 ^ K`, the radix in `beta` and `w / 2`
in `half`, the program leaves in `pct` the address of the block of `contentZ l`, in `psg` that of
the integer `primSign l`, and in `res` that of the list `primPartZ l`, all at or above `f`, within
`time |l| K` instructions, advancing the frontier to at most `f + alloc |l| K`. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 83) {l : List ℤ} {f K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = f)
    (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w program x y (time l.length K) ∧
      NatAt w y.mem (y.regs pct) (contentZ l) (y.regs frontier) ∧
      IntAt w y.mem (y.regs psg) (primSign l) (y.regs frontier) ∧
      IntListAt w y.mem (y.regs res) (primPartZ l) (y.regs frontier) ∧
      f ≤ y.regs pct ∧ f ≤ y.regs psg ∧ f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc l.length K ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  rw [hL] at hla hfit ⊢
  have hfit' : Fits w (f + (6 + L * stepAlloc K + IntOfNat.alloc (K + 1) +
      DivMapZ.alloc L K (K + 1))) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hl.1
  unfold program time
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : x₁.regs frontier = f ∧ x₁.regs pa = A ∧ x₁.regs la = L := by
    subst hx₁
    refine ⟨?_, ?_, ?_⟩ <;> wram_simp [hfr, hA, hla]
  obtain ⟨k₁F, k₁pa, k₁la⟩ := k₁
  wram_call (TrimZ.call_exec h13 (nb13 _) (nb13 _) (nb13 _) (nb13 _) (nb13 _) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hw x₁ (l := l) (f := f) k₁F
    (by rw [k₁pa, em₁]; exact hl) (by rw [k₁la, hL]) (hfit'.of_le (by omega)))
    with y₁ ⟨-, -, hld₁, hF₁, hm₁, hr₁⟩
  have hreg₁ (j : Fin 83) (hj : 13 ≤ j.val := by decide) (b₁ : j ≠ tl := by decide)
      (b₂ : j ≠ ld := by decide) (b₃ : j ≠ dg := by decide) (b₄ : j ≠ frontier := by decide) :
      y₁.regs j = x₁.regs j := hr₁ j (nb13 j hj) b₁ b₂ b₃ b₄
  obtain ⟨Ld, hLd⟩ : ∃ P, y₁.regs ld = P := ⟨_, rfl⟩
  rw [hLd] at hld₁
  have k₁' : y₁.regs zero = 0 ∧ y₁.regs one = 1 ∧ y₁.regs pa = A ∧ y₁.regs la = L ∧
      y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hreg₁ _]; subst hx₁; wram_simp [hA, hla, hbeta, hhalf])
  obtain ⟨k₁zero, k₁one, k₁pa', k₁la', k₁beta, k₁half⟩ := k₁'
  wram_exec [hF₁, k₁zero, k₁one]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀m : ∀ a < f + 2, x₀.mem a = y₁.mem a := by
    intro a ha
    subst hx₀
    wram_simp
  have hx₀z : x₀.mem (f + 2) = 0 := by subst hx₀; wram_simp
  have hx₀r : x₀.regs pa = A ∧ x₀.regs la = L ∧ x₀.regs beta = radix w ∧
      x₀.regs half = w / 2 ∧ x₀.regs one = 1 ∧ x₀.regs zero = 0 ∧ x₀.regs ld = Ld ∧
      x₀.regs pct = f + 2 ∧ x₀.regs frontier = f + 3 ∧ x₀.regs tt = 0 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [k₁pa', k₁la', k₁beta, k₁half, k₁one, k₁zero, hLd]
  obtain ⟨r₀pa, r₀la, r₀beta, r₀half, r₀one, r₀zero, r₀ld, r₀pct, r₀F, r₀tt⟩ := hx₀r
  have hmx₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by
    rw [hx₀m a (by omega), hm₁ a ha, em₁]
  have hI : Inv w A L Ld (f + 3) (stepAlloc K) x₀.mem l (x₀.regs tt) x₀ := by
    rw [r₀tt]
    unfold Inv
    rw [Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
    refine ⟨r₀pa, r₀la, r₀beta, r₀half, r₀one, r₀zero, r₀ld, ?_, by omega, by omega, by omega,
      fun a _ => rfl⟩
    rw [r₀pct, r₀F]
    exact ⟨holds_zero hx₀z, by unfold blockEnd; simp [contentZ]⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := la) (N := L)
    (T := stepTime K) (body := body) (fun n y => Inv w A L Ld (f + 3) (stepAlloc K) x₀.mem l n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => body_step (M₀ := x₀.mem) (F₀ := f + 3) (Ld := Ld) hw hL
      ((hl.mono_mem hmx₀).mono (show f ≤ f + 3 by omega)) hK
      (hfit'.of_le (show f + 3 + L * stepAlloc K ≤ f + (6 + L * stepAlloc K +
        IntOfNat.alloc (K + 1) + DivMapZ.alloc L K (K + 1)) by omega)) y hy hn) (by omega) hI
  rw [r₀tt, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hbeta', hhalf', hone', hzero', hld', hC', hPclo', hF₀', hFn', hM'⟩ := hyI
  rw [Nat.sub_self, List.drop_zero] at hC'
  obtain ⟨Pc, hPc⟩ : ∃ P, y.regs pct = P := ⟨_, rfl⟩
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hPc, hFe] at hC'
  rw [hFe] at hF₀' hFn'
  rw [hPc] at hPclo'
  obtain ⟨C, hCe⟩ : ∃ C, contentZ l = C := ⟨_, rfl⟩
  rw [hCe] at hC'
  have hCK : C < 2 ^ K := hCe ▸ IntPolyW.contentZ_lt hK
  have hdC : digitLen w C ≤ K + 1 := digitLen_le_of_le_two_pow hw hCK.le
  have hTo : IntOfNat.time (digitLen w C) ≤ IntOfNat.time (K + 1) := by
    unfold IntOfNat.time
    omega
  have hAo : IntOfNat.alloc (digitLen w C) ≤ IntOfNat.alloc (K + 1) := by
    unfold IntOfNat.alloc
    omega
  have hPcF : Pc < F := hC'.lt
  wram_exec [hPc, hbeta', hFe]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
  wram_call (IntOfNat.exec hw (y₂.comap (natBank (k := 17) (n := 83) (by norm_num)))
    (A := C) (f := F)
    (by show y₂.regs oBeta = radix w; subst hy₂; wram_simp [hbeta'])
    (by show y₂.regs oFrontier = F; subst hy₂; wram_simp [hFe])
    (by show NatAt w y₂.mem (y₂.regs oPa) C F; rw [em₂]; subst hy₂; wram_simp [hPc]; exact hC')
    (hfit'.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hint₃, hhi₃, hmem₃, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃e⟩ : ∃ F', y₃.regs oFrontier = F' := ⟨_, rfl⟩
  replace hres₃ : y₃.regs oRes = F := hres₃
  replace hint₃ : IntAt w y₃.mem F (C : ℤ) F₃ := hF₃e ▸ hint₃
  replace hhi₃ : F₃ ≤ F + IntOfNat.alloc (digitLen w C) := hF₃e ▸ hhi₃
  have hFF₃ : F < F₃ := hint₃.lt
  have hreg₃ (j : Fin 83) (hj : 60 ≤ j.val := by decide) : y₃.regs j = y.regs j := by
    have c₁ : j ≠ oPa := ne_low hj (by decide)
    have c₂ : j ≠ oBeta := ne_low hj (by decide)
    have c₃ : j ≠ oFrontier := ne_low hj (by decide)
    rw [hout₃ j (natBank_ne _ (by omega))]
    subst hy₂
    wram_simp
  have hm₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  have hLdlt : Ld < f + 2 := hld₁.lt
  have hsg : y₃.mem Ld = if lead l < 0 then 1 else 0 := by
    rw [hm₃ Ld (by omega), hM' Ld (by omega), hx₀m Ld hLdlt]
    exact hld₁.1
  have hu : y₃.mem Pc = digitLen w C := by rw [hm₃ Pc hPcF]; exact hC'.1.1
  obtain ⟨V₁, hV₁⟩ : ∃ v, (if C = 0 then 0 else F) = v := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ v, (if C = 0 then F₃ else 0) = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, (if C = 0 then F₃ else F) = v := ⟨_, rfl⟩
  have hdz : digitLen w C = 0 ↔ C = 0 := digitLen_eq_zero_iff hw
  have e₁ : F * (1 - (1 - digitLen w C)) = V₁ := by
    rw [← hV₁]
    split_ifs with h
    · rw [hdz.2 h]
      simp
    · rw [show 1 - (1 - digitLen w C) = 1 by have := hdz.not.2 h; omega, mul_one]
  have e₂ : (1 - (1 - (1 - digitLen w C))) * F₃ = S₁ := by
    rw [← hS₁]
    split_ifs with h
    · rw [hdz.2 h]
      simp
    · rw [show 1 - (1 - (1 - digitLen w C)) = 0 by have := hdz.not.2 h; omega, zero_mul]
  have e₃ : V₁ + S₁ = Pd := by
    rw [← hV₁, ← hS₁, ← hPd]
    split_ifs <;> simp
  have fV₁ : Fits w V₁ := hfit'.of_le (by rw [← hV₁]; split_ifs <;> omega)
  have fS₁ : Fits w S₁ := hfit'.of_le (by rw [← hS₁]; split_ifs <;> omega)
  have fPd : Fits w Pd := hfit'.of_le (by rw [← hPd]; split_ifs <;> omega)
  have hf3 : Fits w (F₃ + 1 + 1 + 1) := hfit'.of_le (by omega)
  wram_exec [hres₃, hF₃e, hreg₃ ld, hld', hsg, hreg₃ zero, hzero', hreg₃ one, hone', hreg₃ pct,
    hPc, hu, e₁, e₂, e₃]
  refine WP.name fun y₄ hy₄ => ?_
  have hy₄lo : ∀ a < F, y₄.mem a = y₃.mem a := by
    intro a ha
    subst hy₄
    wram_simp
  have hy₄mid : ∀ a, F < a → a < F₃ → y₄.mem a = y₃.mem a := by
    intro a h₁ h₂
    subst hy₄
    wram_simp
  have hy₄F : y₄.mem F = if lead l < 0 then 1 else 0 := by
    subst hy₄
    wram_simp
  have hy₄one : y₄.mem F₃ = 0 ∧ y₄.mem (F₃ + 1) = 1 ∧ y₄.mem (F₃ + 2) = 1 := by
    subst hy₄
    refine ⟨?_, ?_, ?_⟩ <;> wram_simp
  have k₄ : y₄.regs pa = A ∧ y₄.regs la = L ∧ y₄.regs beta = radix w ∧ y₄.regs half = w / 2 ∧
      y₄.regs frontier = F₃ + 1 + 1 + 1 ∧ y₄.regs zero = 0 ∧ y₄.regs pd = Pd ∧
      y₄.regs psg = F ∧ y₄.regs pct = Pc := by
    subst hy₄
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hreg₃ pa, hpa', hreg₃ la, hla', hreg₃ beta, hbeta', hreg₃ half, hhalf',
        hreg₃ zero, hzero', hreg₃ pct, hPc]
  obtain ⟨k₄pa, k₄la, k₄beta, k₄half, k₄F, k₄zero, k₄pd, k₄psg, k₄pct⟩ := k₄
  obtain ⟨dv, hdv⟩ : ∃ d : ℤ, (if C = 0 then 1 else primSign l) = d := ⟨_, rfl⟩
  have hps₃ : IntAt w (Function.update y₃.mem F (if lead l < 0 then 1 else 0)) F (primSign l)
      F₃ := by
    by_cases hC0 : C = 0
    · have hlead : lead l = 0 := IntPolyW.lead_eq_zero_of_contentZ (by rw [hCe, hC0])
      have hpsz : primSign l = 0 := by
        have := IntPolyW.natAbs_primSign l
        rw [hCe, hC0] at this
        exact Int.natAbs_eq_zero.1 this
      rw [hC0] at hint₃
      have h0 : y₃.mem F = 0 := by rw [hint₃.1]; simp
      rw [hlead, hpsz, ite_eq_right (lt_irrefl 0), ← h0, Function.update_eq_self]
      simpa using hint₃
    · have := hint₃.resign (c := lead l) (Nat.pos_of_ne_zero hC0)
      unfold primSign
      rw [hCe]
      exact this
  have hps : IntAt w y₄.mem F (primSign l) F₃ :=
    hps₃.frame fun a ha haF => by
      rcases eq_or_lt_of_le ha with rfl | h
      · rw [hy₄F, Function.update_self]
      · rw [hy₄mid a h haF, Function.update_of_ne (by omega)]
  have hone₄ : IntAt w y₄.mem F₃ 1 (F₃ + 1 + 1 + 1) := by
    obtain ⟨o₁, o₂, o₃⟩ := hy₄one
    have h := intAt_word (w := w) (m := y₄.mem) (q := F₃) (v := 1) (f := F₃ + 1 + 1 + 1)
      (one_lt_radix hw) o₁ (by rw [o₂]) o₃ (by omega)
    simpa using h
  have hdint : IntAt w y₄.mem Pd dv (F₃ + 1 + 1 + 1) := by
    rw [← hPd, ← hdv]
    split_ifs with h
    · exact hone₄
    · exact hps.mono (by omega)
  have hdv0 : dv ≠ 0 := by
    rw [← hdv]
    split_ifs with h
    · norm_num
    · intro h'
      have := IntPolyW.natAbs_primSign l
      rw [h', hCe] at this
      exact h this.symm
  have hdvK : dv.natAbs < 2 ^ (K + 1) := by
    have h2 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [← hdv]
    split_ifs with h
    · have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      simp only [Int.natAbs_one]
      omega
    · rw [IntPolyW.natAbs_primSign, hCe]
      omega
  have hmy₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hy₄lo a (by omega), hm₃ a (by omega), hM' a (by omega), hmx₀ a ha]
  have hly₄ : IntView w y₄.mem A l (F₃ + 1 + 1 + 1) := (hl.mono_mem hmy₄).mono (by omega)
  have hfitD : Fits w (F₃ + 1 + 1 + 1 + DivMapZ.alloc l.length K (K + 1)) := by
    rw [hL]
    exact hfit'.of_le (by omega)
  wram_call (DivMapZ.call_exec h60 (nb60 _) (nb60 _) (nb60 _) (nb60 _) (nb60 _) (nb60 _) (nb60 _)
    (by decide) hw y₄ (l := l) (m := dv) (d := 0) (f := F₃ + 1 + 1 + 1) (K := K) (Km := K + 1)
    k₄beta k₄half k₄F k₄zero (by norm_num) (by rw [k₄pa]; exact hly₄) (by rw [k₄la, hL])
    (by rw [k₄pd]; exact hdint) hdv0 hK hdvK hfitD)
    with y₅ ⟨h₅res, h₅list, -, h₅hi, h₅m, h₅r⟩
  have hreg₅ (j : Fin 83) (hj : 60 ≤ j.val := by decide) (h₁ : j ≠ res := by decide)
      (h₂ : j ≠ frontier := by decide) : y₅.regs j = y₄.regs j := h₅r j (nb60 j hj) h₁ h₂
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₅] at h₅list h₅hi
  have hF₃F₅ : F₃ + 1 + 1 + 1 < F₅ := by have := h₅list.1; omega
  refine ⟨by rw [hL] at *; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg₅ pct, k₄pct, hF₅, hCe]
    exact (hC'.mono_mem fun a ha => by rw [h₅m a (by omega), hy₄lo a ha, hm₃ a ha]).mono
      (by omega)
  · rw [hreg₅ psg, k₄psg, hF₅]
    exact (hps.mono_mem fun a ha => h₅m a (by omega)).mono (by omega)
  · rw [h₅res, hF₅, IntPolyW.primPartZ_eq_map, hCe, hdv]
    exact h₅list
  · rw [hreg₅ pct, k₄pct]
    omega
  · rw [hreg₅ psg, k₄psg]
    omega
  · rw [h₅res]
    omega
  · rw [hF₅]
    unfold alloc
    rw [hL] at h₅hi
    omega
  · rw [h₅m q (by omega), hmy₄ q hq]
  · rw [hreg₅ pa, k₄pa]
  · rw [hreg₅ la, k₄la]
  · rw [hreg₅ beta, k₄beta]
  · rw [hreg₅ half, k₄half]

/-- `PrimPartZW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 83 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {f K : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hfr : x.regs (g frontier) = f) (hl : IntView w x.mem (x.regs (g pa)) l f)
    (hla : x.regs (g la) = l.length) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length K) ∧
      NatAt w y.mem (y.regs (g pct)) (contentZ l) (y.regs (g frontier)) ∧
      IntAt w y.mem (y.regs (g psg)) (primSign l) (y.regs (g frontier)) ∧
      IntListAt w y.mem (y.regs (g res)) (primPartZ l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g pct) ∧ f ≤ y.regs (g psg) ∧ f ≤ y.regs (g res) ∧
      y.regs (g frontier) ≤ f + alloc l.length K ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hfr hl hla hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

/-- Call `PrimPartZW.program` in the bank `0, …, 82` of a file of `n ≥ 83` registers: copy the
arguments from `rpa, rla, rbeta, rhalf, rfr`, run, copy the results to `rct` (content), `rsg`
(signed content), `rres` (primitive part) and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 83 ≤ n) (rpa rla rbeta rhalf rfr rct rsg rres : Fin n) :
    Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bct := g pct; let bsg := g psg; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rct ← bct; rsg ← bsg; rres ← bres; rfr ← bfr ]

/-- **Calling the content and primitive part.** `PrimPartZW.exec` through `call`, for caller
registers outside the bank: the block of `contentZ l` at the address in `rct`, the integer
`primSign l` at the address in `rsg`, the list `primPartZ l` at the address in `rres`, all at or
above the frontier `f`, and the new frontier in `rfr`; every register outside the bank other than
these is unchanged. -/
theorem call_exec {n w : ℕ} (h : 83 ≤ n) {rpa rla rbeta rhalf rfr rct rsg rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrct : ∀ i, natBank h i ≠ rct) (hrsg : ∀ i, natBank h i ≠ rsg)
    (hrres : ∀ i, natBank h i ≠ rres) (h₁₂ : rct ≠ rsg) (h₁₃ : rct ≠ rres) (h₁₄ : rct ≠ rfr)
    (h₂₃ : rsg ≠ rres) (h₂₄ : rsg ≠ rfr) (h₃₄ : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {l : List ℤ} {f K : ℕ} (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2)
    (hfr : x.regs rfr = f) (hl : IntView w x.mem (x.regs rpa) l f)
    (hla : x.regs rla = l.length) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (call h rpa rla rbeta rhalf rfr rct rsg rres) x y (time l.length K + 9) ∧
      NatAt w y.mem (y.regs rct) (contentZ l) (y.regs rfr) ∧
      IntAt w y.mem (y.regs rsg) (primSign l) (y.regs rfr) ∧
      IntListAt w y.mem (y.regs rres) (primPartZ l) (y.regs rfr) ∧
      f ≤ y.regs rct ∧ f ≤ y.regs rsg ∧ f ≤ y.regs rres ∧
      y.regs rfr ≤ f + alloc l.length K ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rct → j ≠ rsg → j ≠ rres → j ≠ rfr →
        y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₄ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (PrimPartZW.exec hw (x₁.comap (natBank h)) (l := l) (f := f) e₁ e₂ e₃
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₄]; exact hl) e₅ hK hfit)
    renamed (natBank_injective h) with y
      ⟨⟨hct, hsg, hpp, hlct, hlsg, hlres, hhi, hmem, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨?_, ?_, ?_, by wram_simp; exact hlct, by wram_simp; exact hlsg,
    by wram_simp; exact hlres, ?_, fun q hq => ?_, fun j hj b₁ b₂ b₃ b₄ => ?_⟩
  · wram_simp
    exact hct
  · wram_simp
    exact hsg
  · wram_simp
    exact hpp
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end PrimPartZW

end ShortestVectorLIP.WordRAM
