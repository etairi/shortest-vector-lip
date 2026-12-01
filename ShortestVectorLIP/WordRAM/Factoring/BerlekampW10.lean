import ShortestVectorLIP.WordRAM.Factoring.BerlekampW9

/-!
# Berlekamp's algorithm on the word RAM, X: the loop over `s ∈ 𝔽ₚ`

This file continues `BerlekampW9.lean` with the loop of the splitting phase of Berlekamp's
algorithm ([LLL82, §3], `Factoring/Berlekamp.lean`) over the elements `s = 0, 1, …, p − 1` of
`𝔽ₚ` (`berlekampElts p`) for one kernel vector `v`: `berlekampSplitVec (berlekampElts p) v G`,
the passes `G ← berlekampSplitBy (v − s) G`. The polynomial `v − s = axpyL v (−s) [1] 0`
(`sub_singleton_eq_axpyL`) is written by `AxpyRes.call` from a list `[1]` written once at the
frontier, and the pass is `BerlekampSplitByW.call`.

The number of factors never exceeds `n` when `G` satisfies the degree invariant
`BerlekampW.SplitDeg n G` (`splitDeg_splitVec`), and all lists have at most `L ≥ 1` entries
(`berlekampSplitVec_length_le`). One value of `s` costs at most
`bodyTime n L p = AxpyRes.time L + BerlekampSplitByW.time n L p + 21` instructions and
`stepAlloc n L = L + 1 + BerlekampSplitByW.alloc n L` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

section Fp

variable {p : ℕ} [Fact p.Prime]

/-- The loop over `s ∈ 𝔽ₚ`, one value further, through the linear operation. -/
theorem splitVec_step (v : List (ZMod p)) (G : List (List (ZMod p))) {s : ℕ} (hs : s < p) :
    berlekampSplitVec ((berlekampElts p).take (s + 1)) v G =
      berlekampSplitBy (PolyW.axpyL v (-(s : ZMod p)) [1] 0)
        (berlekampSplitVec ((berlekampElts p).take s) v G) := by
  rw [splitVec_take_succ v (berlekampElts p) G (by rw [length_berlekampElts]; exact hs),
    berlekampElts_getD hs, sub_singleton_eq_axpyL]

/-- The representative of `−s` for `s < p`. -/
theorem val_neg_natCast {s : ℕ} (hs : s < p) : (-(s : ZMod p)).val = (p - s) % p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [val_neg_eq, ZMod.val_cast_of_lt hs]

end Fp

/-- The cost of a splitting pass is monotone in the number of factors. -/
theorem splitBy_time_mono {N N' L p : ℕ} (h : N ≤ N') :
    BerlekampSplitByW.time N L p ≤ BerlekampSplitByW.time N' L p := by
  unfold BerlekampSplitByW.time
  have := Nat.mul_le_mul_right (BerlekampSplitOneW.time L L p + 23) h
  omega

/-- The allocation of a splitting pass is monotone in the number of factors. -/
theorem splitBy_alloc_mono {N N' L : ℕ} (h : N ≤ N') :
    BerlekampSplitByW.alloc N L ≤ BerlekampSplitByW.alloc N' L := by
  unfold BerlekampSplitByW.alloc
  have := Nat.mul_le_mul_right (BerlekampSplitOneW.alloc L L) h
  omega

end BerlekampW

namespace BerlekampSplitVecW

/-- Input: the kernel vector `v` (a view; preserved). -/
abbrev pv : Fin 136 := 121
/-- Input: the length of `v` (preserved). -/
abbrev lv : Fin 136 := 122
/-- Input: the factors `G` (preserved). -/
abbrev pG0 : Fin 136 := 123
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 136 := 124
/-- Constant one. -/
abbrev one : Fin 136 := 125
/-- Constant zero. -/
abbrev zero : Fin 136 := 126
/-- The base of the view of the list `[1]`. -/
abbrev pone : Fin 136 := 127
/-- Output: the address of the final table of factors. -/
abbrev res : Fin 136 := 128
/-- The frontier. -/
abbrev frontier : Fin 136 := 129
/-- The loop index `s`. -/
abbrev ss : Fin 136 := 130
/-- The current table of factors. -/
abbrev pGc : Fin 136 := 131
/-- The representative of `−s`. -/
abbrev ns : Fin 136 := 132
/-- The polynomial `v − s`. -/
abbrev pw : Fin 136 := 133
/-- Its length. -/
abbrev lw : Fin 136 := 134
/-- Address scratch. -/
abbrev addr : Fin 136 := 135

/-- The bank of `BerlekampSplitByW`. -/
theorem h121 : 121 ≤ 136 := by norm_num
/-- The bank of `AxpyRes`. -/
theorem h18 : 18 ≤ 136 := by norm_num

/-- A register outside the bank of `BerlekampSplitByW`. -/
theorem nb121 (j : Fin 136) (hj : 121 ≤ j.val := by decide) : ∀ i, natBank h121 i ≠ j :=
  fun i => natBank_ne h121 hj i

/-- A register outside the bank of `AxpyRes`. -/
theorem nb18 (j : Fin 136) (hj : 121 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i

/-- The representative `(p − s) mod p` of `−s`. -/
def neg : Code .standard 136 := ram[ ns ← pp - ss; ns ← ns % pp ]

/-- The next value of `s`. -/
def incr : Code .standard 136 := ram[ ss ← ss + one ]

/-- One value of `s`: `w = v − s`, then `G ← berlekampSplitBy w G`. -/
def body : Code .standard 136 := ram[
  ⟪neg⟫;
  ⟪AxpyRes.call h18 pv lv pone one ns zero pp frontier pw⟫;
  lw ← *pw;
  ⟪BerlekampSplitByW.call h121 pGc pw lw pp frontier pGc⟫;
  ⟪incr⟫ ]

/-- **The loop over `s ∈ 𝔽ₚ`** `berlekampSplitVec (berlekampElts p) v G`: the list `[1]` at the
frontier, then one `body` per `s < p`. -/
def program : Code .standard 136 := ram[
  one ← #1; zero ← #0;
  pone ← frontier; addr ← pone + one; *addr ← one; frontier ← addr + one;
  pGc ← pG0; ss ← #0;
  while ss < pp do [ ⟪body⟫ ];
  res ← pGc ]

/-- The instruction bound of one value of `s`, for at most `n` factors and lists of at most `L`
entries. -/
def bodyTime (n L p : ℕ) : ℕ := AxpyRes.time L + BerlekampSplitByW.time n L p + 21

/-- The cells allocated by one value of `s`. -/
def stepAlloc (n L : ℕ) : ℕ := L + 1 + BerlekampSplitByW.alloc n L

/-- The instruction bound. -/
def time (n L p : ℕ) : ℕ := p * (bodyTime n L p + 2) + 11

/-- The cells allocated. -/
def alloc (n L p : ℕ) : ℕ := 2 + p * stepAlloc n L

/-- **The representative of `−s`.** -/
theorem neg_exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (y : Data 136) {s : ℕ} (hs : s < p)
    (hpp : y.regs pp = p) (hss : y.regs ss = s) :
    ∃ z, ExecWithin w neg y z 2 ∧ z.regs ns = (-(s : ZMod p)).val ∧ z.mem = y.mem ∧
      ∀ r : Fin 136, r ≠ ns → z.regs r = y.regs r := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  have hv : (p - s) % p = (-(s : ZMod p)).val := (BerlekampW.val_neg_natCast hs).symm
  have hf1 : Fits w (p - s) := hfp.of_le (Nat.sub_le _ _)
  have hf2 : Fits w ((-(s : ZMod p)).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  unfold neg
  wram_exec [hpp, hss, hv]
  exact ⟨by wram_simp, by wram_simp, fun r h1 => by wram_simp⟩

/-- **The next value of `s`.** -/
theorem incr_exec {w : ℕ} (y : Data 136) {s : ℕ} (hss : y.regs ss = s) (hone : y.regs one = 1)
    (hfit : Fits w (s + 1)) :
    ∃ z, ExecWithin w incr y z 1 ∧ z.regs ss = s + 1 ∧ z.mem = y.mem ∧
      ∀ r : Fin 136, r ≠ ss → z.regs r = y.regs r := by
  unfold incr
  wram_exec [hss, hone]
  exact ⟨by wram_simp, by wram_simp, fun r h1 => by wram_simp⟩

/-- The registers that keep their values through the loop. -/
def Fixed (PV LV PG0 p P1 : ℕ) (y : Data 136) : Prop :=
  y.regs pv = PV ∧ y.regs lv = LV ∧ y.regs pG0 = PG0 ∧ y.regs pp = p ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.regs pone = P1

/-- The fixed registers are those numbered `121, …, 127`. -/
theorem Fixed.frame {PV LV PG0 p P1 : ℕ} {y z : Data 136} (h : Fixed PV LV PG0 p P1 y)
    (hz : ∀ r : Fin 136, 121 ≤ r.val → r.val < 128 → z.regs r = y.regs r) :
    Fixed PV LV PG0 p P1 z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(hz pv (by decide) (by decide)).trans h1, (hz lv (by decide) (by decide)).trans h2,
    (hz pG0 (by decide) (by decide)).trans h3, (hz pp (by decide) (by decide)).trans h4,
    (hz one (by decide) (by decide)).trans h5, (hz zero (by decide) (by decide)).trans h6,
    (hz pone (by decide) (by decide)).trans h7⟩

/-- A register numbered below `k` is not a register numbered at least `k`. -/
theorem ne_of_val_lt {r s : Fin 136} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val := by decide) :
    r ≠ s := by
  intro h
  rw [h] at hr
  omega

/-- The loop invariant after `s` values. -/
def Inv {p : ℕ} [Fact p.Prime] (PV PG0 f E : ℕ) (M₀ : ℕ → ℕ) (v : List (ZMod p))
    (G : List (List (ZMod p))) (s : ℕ) (y : Data 136) : Prop :=
  Fixed PV v.length PG0 p f y ∧ y.mem (f + 1) = 1 ∧
    ResListListAt y.mem (y.regs pGc) (berlekampSplitVec ((berlekampElts p).take s) v G)
      (y.regs frontier) ∧
    f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + s * E ∧ (∀ a < f, y.mem a = M₀ a)

set_option maxHeartbeats 1000000 in
/-- **One value of `s`** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {PV PG0 f n L : ℕ}
    {M₀ : ℕ → ℕ} {v : List (ZMod p)} {G : List (List (ZMod p))} (hv : ResView M₀ PV v f)
    (hvL : v.length ≤ L) (hGL : ∀ g ∈ G, g.length ≤ L) (hGn : BerlekampW.SplitDeg n G)
    (hL : 1 ≤ L) (hfit : Fits w (f + alloc n L p)) (y : Data 136)
    (hy : Inv PV PG0 f (stepAlloc n L) M₀ v G (y.regs ss) y) (hs : y.regs ss < p) :
    ∃ z, ExecWithin w body y z (bodyTime n L p) ∧
      Inv PV PG0 f (stepAlloc n L) M₀ v G (y.regs ss + 1) z ∧ z.regs ss = y.regs ss + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨hfix, h1cell, hGs, hF1, hF2, hM⟩ := hy
  have hfix' := hfix
  obtain ⟨hpv, hlv, hpG0, hpp, hone, hzero, hpone⟩ := hfix'
  obtain ⟨s, hsv⟩ : ∃ s, y.regs ss = s := ⟨_, rfl⟩
  rw [hsv] at hs hGs hF2 ⊢
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hGs hF1 hF2
  set Gs := berlekampSplitVec ((berlekampElts p).take s) v G with hGsdef
  set W := PolyW.axpyL v (-(s : ZMod p)) [1] 0 with hW
  have hWlen : W.length = max v.length 1 := by
    rw [hW, PolyW.length_axpyL, List.length_singleton]
  have hWL : W.length ≤ L := by rw [hWlen]; exact max_le hvL hL
  have hGsn : Gs.length ≤ n := (BerlekampW.splitDeg_splitVec v _ hGn).length_le
  have hGsL : ∀ g ∈ Gs, g.length ≤ L := berlekampSplitVec_length_le hL hvL _ G hGL
  have hallocv : alloc n L p = 2 + p * stepAlloc n L := rfl
  have hEv : stepAlloc n L = L + 1 + BerlekampSplitByW.alloc n L := rfl
  have hsE : (s + 1) * stepAlloc n L ≤ p * stepAlloc n L := Nat.mul_le_mul_right _ hs
  have hsucc : (s + 1) * stepAlloc n L = s * stepAlloc n L + stepAlloc n L := by ring
  have hTa := BerlekampW.splitBy_alloc_mono (L := L) hGsn
  have hTt := BerlekampW.splitBy_time_mono (L := L) (p := p) hGsn
  have hAt := BerlekampW.axpy_time_mono hWL
  have hvF : ResView y.mem PV v F := (hv.mono_mem fun a ha => hM a ha).mono (by omega)
  have honeF : ResView y.mem f ([1] : List (ZMod p)) F :=
    BerlekampW.resView_one h1cell (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (neg_exec hp y hs hpp hsv) with y₁ ⟨h₁ns, h₁m, h₁r⟩
  refine WP.seq ?_
  wram_call (AxpyRes.call_exec h18 (nb18 lv) (nb18 pone) (nb18 one) (nb18 ns) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 pw) (by decide) hp y₁ (a := v) (b := [1])
    (c := -(s : ZMod p)) (k := 0) (f := F)
    (by rw [h₁r frontier (by decide), hF]) (by rw [h₁r pp (by decide), hpp]) h₁ns
    (by rw [h₁r zero (by decide), hzero]) (by rw [h₁r pv (by decide), hpv, h₁m]; exact hvF)
    (by rw [h₁r lv (by decide), hlv]) (by rw [h₁r pone (by decide), hpone, h₁m]; exact honeF)
    (by rw [h₁r one (by decide), hone]; rfl) (hfit.of_le (by rw [← hW]; omega)))
    with y₂ ⟨h₂w, h₂list, h₂F, h₂m, h₂r⟩
  rw [← hW] at h₂list h₂F
  have g₂ : ∀ r : Fin 136, 121 ≤ r.val → r ≠ pw → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr b₁ b₂ => h₂r r (nb18 r hr) b₁ b₂
  wram_exec [h₂w, h₂list.2.1]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 136, r ≠ lw → y₃.regs r = y₂.regs r := by
    intro r b₁
    subst hy₃
    wram_simp
  have hmem₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [h₂m a ha, h₁m]
  have hGs₃ : ResListListAt y₃.mem (y₃.regs pGc) Gs (F + W.length + 1) := by
    rw [g₃ pGc (by decide), g₂ pGc (by decide) (by decide) (by decide), h₁r pGc (by decide), em₃]
    exact (hGs.mono_mem hmem₂).mono (by omega)
  wram_call (BerlekampSplitByW.call_exec h121 (nb121 pw) (nb121 lw) (nb121 pp) (nb121 frontier)
    (nb121 pGc) (by decide) hp y₃ (G := Gs) (u := W) (f := F + W.length + 1) (L := L)
    (by rw [g₃ frontier (by decide), h₂F])
    (by rw [g₃ pp (by decide), g₂ pp (by decide) (by decide) (by decide), h₁r pp (by decide),
      hpp]) hGs₃ hGsL
    (by rw [g₃ pw (by decide), h₂w, em₃]; exact h₂list.toView)
    (by subst hy₃; wram_simp) hWL (hfit.of_le (by omega)))
    with y₄ ⟨h₄G, h₄list, h₄F1, h₄F2, h₄m, h₄r⟩
  rw [← BerlekampW.splitVec_step v G hs] at h₄list
  have hfs : Fits w (s + 1) := (BerlekampW.fits_two_mul_of_lt_radix hp).of_le (by omega)
  wram_call (incr_exec y₄ (s := s)
    (by rw [h₄r ss (nb121 ss) (by decide) (by decide), g₃ ss (by decide),
      g₂ ss (by decide) (by decide) (by decide), h₁r ss (by decide), hsv])
    (by rw [h₄r one (nb121 one) (by decide) (by decide), g₃ one (by decide),
      g₂ one (by decide) (by decide) (by decide), h₁r one (by decide), hone]) hfs)
    with z ⟨hzs, hzm, hzr⟩
  have hthru : ∀ r : Fin 136, 121 ≤ r.val → r.val < 128 → z.regs r = y.regs r := by
    intro r hr h2
    rw [hzr r (ne_of_val_lt h2), h₄r r (nb121 r hr) (ne_of_val_lt h2) (ne_of_val_lt h2),
      g₃ r (ne_of_val_lt h2), g₂ r hr (ne_of_val_lt h2) (ne_of_val_lt h2), h₁r r (ne_of_val_lt h2)]
  have hzG : z.regs pGc = F + W.length + 1 := by rw [hzr pGc (by decide), h₄G]
  have hzF : z.regs frontier = y₄.regs frontier := hzr frontier (by decide)
  have hmemz : ∀ a < F, z.mem a = y.mem a := fun a ha => by
    rw [hzm, h₄m a (by omega), em₃, hmem₂ a ha]
  refine ⟨?_, ⟨hfix.frame hthru, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, hzs⟩
  · unfold bodyTime
    rw [hWlen] at hAt ⊢
    omega
  · rw [hmemz (f + 1) (by omega), h1cell]
  · rw [hzG, hzF, hzm]
    exact h₄list
  · rw [hzF]
    omega
  · rw [hzF]
    omega
  · rw [hmemz a (by omega), hM a ha]

set_option maxHeartbeats 1000000 in
/-- **The loop over `s ∈ 𝔽ₚ` on the word RAM.** For a kernel vector `v` (a view at `pv` with its
length `|v| ≤ L` in `lv`) and factors `G` at `pG0` (a list of residue lists of at most `L ≥ 1`
entries each, with the degree invariant `SplitDeg n G`), all below the frontier `f`, and a prime
`p < radix w` in `pp`, the program writes `berlekampSplitVec (berlekampElts p) v G` (a
`ResListListAt`) at the address left in `res`, moving the frontier by at most `alloc n L p`,
within `time n L p` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 136) {v : List (ZMod p)}
    {G : List (List (ZMod p))} {f n L : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hv : ResView x.mem (x.regs pv) v f) (hlv : x.regs lv = v.length) (hvL : v.length ≤ L)
    (hG : ResListListAt x.mem (x.regs pG0) G f) (hGL : ∀ g ∈ G, g.length ≤ L)
    (hGn : BerlekampW.SplitDeg n G) (hL : 1 ≤ L) (hfit : Fits w (f + alloc n L p)) :
    ∃ y, ExecWithin w program x y (time n L p) ∧
      ResListListAt y.mem (y.regs res) (berlekampSplitVec (berlekampElts p) v G)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n L p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pv = x.regs pv ∧ y.regs lv = v.length ∧ y.regs pG0 = x.regs pG0 ∧
      y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PV, hPV⟩ : ∃ P, x.regs pv = P := ⟨_, rfl⟩
  obtain ⟨PG0, hPG0⟩ : ∃ P, x.regs pG0 = P := ⟨_, rfl⟩
  rw [hPV] at hv ⊢
  rw [hPG0] at hG ⊢
  have hallocv : alloc n L p = 2 + p * stepAlloc n L := rfl
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have e₁ : Fixed PV v.length PG0 p f x₀ := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPV, hlv, hPG0, hpp, hf]
  have e₂ : x₀.mem = Function.update x.mem (f + 1) 1 := by
    subst hx₀
    simp only [Data.write_mem, Data.set_mem]
  have e₃ : x₀.regs pGc = PG0 := by subst hx₀; wram_simp [hPG0]
  have e₄ : x₀.regs frontier = f + 1 + 1 := by subst hx₀; wram_simp [hf]
  have hi₀ : x₀.regs ss = 0 := by subst hx₀; wram_simp
  have hI : Inv PV PG0 f (stepAlloc n L) x.mem v G (x₀.regs ss) x₀ := by
    rw [hi₀]
    refine ⟨e₁, by rw [e₂, Function.update_self], ?_, by rw [e₄], by rw [e₄]; omega,
      fun a ha => by rw [e₂, Function.update_of_ne (by omega)]⟩
    rw [e₃, e₄, e₂]
    exact (hG.mono_mem fun a ha => Function.update_of_ne (by omega) _ _).mono (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ss) (limit := pp) (N := p)
    (T := bodyTime n L p) (body := body) (fun s y => Inv PV PG0 f (stepAlloc n L) x.mem v G s y)
    (fun y hy => hy.1.2.2.2.1) (fun y hy hs => body_step hp hv hvL hGL hGn hL hfit y hy hs)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfix, -, hGy, hF1, hF2, hM⟩ := hyI
  obtain ⟨hpv', hlv', hpG0', hpp', -, -, -⟩ := hfix
  rw [List.take_of_length_le (by rw [length_berlekampElts])] at hGy
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hGy, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; exact hM a ha, by wram_simp [hpv'],
    by wram_simp [hlv'], by wram_simp [hpG0'], by wram_simp [hpp']⟩

/-- Call `BerlekampSplitVecW.program` in the bank `0, …, 135` of a file of `m ≥ 136` registers:
copy the arguments from `rv, rlv, rG, rp, rfr`, run, copy the address of the factors to `rres` and
the new frontier to `rfr`. -/
def call {m : ℕ} (h : 136 ≤ m) (rv rlv rG rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bv := g pv; let blv := g lv; let bG := g pG0; let bp := g pp; let bfr := g frontier
  let bres := g res
  ram[ bv ← rv; blv ← rlv; bG ← rG; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling the loop over `s ∈ 𝔽ₚ`.** `BerlekampSplitVecW.exec` through `call`, for caller
registers outside the bank (`rres` may be `rG`): the factors `berlekampSplitVec (berlekampElts p) v
G` at the address in `rres`, the new frontier in `rfr`; every register outside the bank other
than `rres` and `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 136 ≤ m) {rv rlv rG rp rfr rres : Fin m}
    (hrlv : ∀ i, natBank h i ≠ rlv) (hrG : ∀ i, natBank h i ≠ rG)
    (hrp : ∀ i, natBank h i ≠ rp) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {v : List (ZMod p)} {G : List (List (ZMod p))} {f n L : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p) (hv : ResView x.mem (x.regs rv) v f)
    (hlv : x.regs rlv = v.length) (hvL : v.length ≤ L)
    (hG : ResListListAt x.mem (x.regs rG) G f) (hGL : ∀ g ∈ G, g.length ≤ L)
    (hGn : BerlekampW.SplitDeg n G) (hL : 1 ≤ L) (hfit : Fits w (f + alloc n L p)) :
    ∃ y, ExecWithin w (call h rv rlv rG rp rfr rres) x y (time n L p + 7) ∧
      ResListListAt y.mem (y.regs rres) (berlekampSplitVec (berlekampElts p) v G) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc n L p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pv) = x.regs rv := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h lv) = v.length := by subst hx₁; wram_simp [hlv]
  have e₃ : x₁.regs (natBank h pG0) = x.regs rG := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₅ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (v := v) (G := G) (f := f) (n := n) (L := L) e₅ e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pv)) v f; rw [em₁, e₁]; exact hv) e₂ hvL
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pG0)) G f; rw [em₁, e₃]; exact hG) hGL
    hGn hL hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hF1, hF2, hmem, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hF1, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampSplitVecW

end ShortestVectorLIP.WordRAM
