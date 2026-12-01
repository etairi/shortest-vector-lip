import ShortestVectorLIP.WordRAM.Factoring.PolyW3

/-!
# Polynomial tools of [LLL82, §3] on the word RAM, IV: remainders and division over `𝔽ₚ`

This file implements on residue lists two functions of `Factoring/PolyList.lean` built on long
division (`DivModMonicRes`, `PolyW3.lean`):

* `ModMonicRes`: `modMonic a b = trim (divModMonic a b).2`, the remainder without trailing zeros
  (`trim_eq_take`: a prefix of the remainder, copied by one linear operation);
* `DivModFRes`: `divModF a b`, division with remainder over the field `𝔽ₚ`
  (`p` prime): `c = (lead b)⁻¹` (`TrimRes`, `InvRes`), long division by `c b`, and the quotient
  scaled by `c`.

The costs are closed forms in the lengths `|a|`, `|b|` (and `p` for the inverse).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### The remainder without trailing zeros -/

namespace ModMonicRes

/-- Input: the dividend `a` (a view; preserved). -/
abbrev pa : Fin 62 := 47
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 62 := 48
/-- Input: the divisor `b` (a view; preserved). -/
abbrev pb : Fin 62 := 49
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 62 := 50
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 62 := 51
/-- The frontier. -/
abbrev frontier : Fin 62 := 52
/-- Output: the address of `modMonic a b`. -/
abbrev res : Fin 62 := 53
/-- Constant one. -/
abbrev one : Fin 62 := 54
/-- Constant zero. -/
abbrev zero : Fin 62 := 55
/-- The quotient of the long division (unused). -/
abbrev rq : Fin 62 := 56
/-- The remainder of the long division. -/
abbrev rr : Fin 62 := 57
/-- Its length. -/
abbrev lr : Fin 62 := 58
/-- Its trimmed length. -/
abbrev tl : Fin 62 := 59
/-- Its leading coefficient (unused). -/
abbrev ld : Fin 62 := 60
/-- Its degree (unused). -/
abbrev dg : Fin 62 := 61

theorem h11 : 11 ≤ 62 := by norm_num
theorem h18 : 18 ≤ 62 := by norm_num
theorem h47 : 47 ≤ 62 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb (j : Fin 62) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb11 (j : Fin 62) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb47 (j : Fin 62) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h47 i ≠ j :=
  fun i => natBank_ne h47 hj i

/-- **The remainder** `modMonic a b`: long division, the trimmed length of the remainder, and a
copy of that prefix. -/
def program : Code .standard 62 := ram[
  one ← #1; zero ← #0;
  ⟪DivModMonicRes.call h47 pa la pb lb pp frontier rq rr⟫;
  lr ← *rr;
  ⟪TrimRes.call h11 rr lr tl ld dg⟫;
  ⟪AxpyRes.call h18 rr zero rr tl one zero pp frontier res⟫ ]

/-- The instruction bound. -/
def time (La Lb : ℕ) : ℕ := DivModMonicRes.time La Lb + 41 * La + 60

/-- The cells allocated. -/
def alloc (La : ℕ) : ℕ := DivModMonicRes.alloc La + La + 1

/-- `modMonic a b` as a prefix of the remainder. -/
theorem modMonic_eq_axpyL {p : ℕ} (a b : List (ZMod p)) :
    modMonic a b = PolyW.axpyL [] 1
      ((divModMonic a b).2.take (trim (divModMonic a b).2).length) 0 := by
  rw [PolyW.axpyL_nil_one_zero, ← PolyW.trim_eq_take]
  rfl

/-- **The remainder on residue lists.** For views of `a` at `pa` and `b` at `pb` below the
frontier `f`, with their lengths in `la` and `lb`, and `1 < p < radix w` in `pp`, the program
writes `modMonic a b` at an address `≥ f` left in `res`, below the new frontier, within
`time |a| |b|` instructions and `alloc |a|` cells. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 62)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ResView x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : ResView x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hfit : Fits w (f + alloc a.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length) ∧
      f ≤ y.regs res ∧ ResListAt y.mem (y.regs res) (modMonic a b) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pp = p := by
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hval1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (DivModMonicRes.call_exec h47 (nb47 la) (nb47 pb) (nb47 lb) (nb47 pp) (nb47 frontier)
    (nb47 rq) (nb47 rr) (by decide) (by decide) (by decide) hp hp1 x₁ (a := a) (b := b) (f := f)
    (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp [hpp])
    (by subst hx₁; wram_simp; exact ha) (by subst hx₁; wram_simp [hla])
    (by subst hx₁; wram_simp; exact hb) (by subst hx₁; wram_simp [hlb])
    (hfit.of_le (by unfold alloc; omega)))
    with x₂ ⟨-, -, h₂r, hR, hF₂, hm₂, hfr₂⟩
  obtain ⟨R, hRv⟩ : ∃ R, x₂.regs rr = R := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂v⟩ : ∃ F, x₂.regs frontier = F := ⟨_, rfl⟩
  rw [hRv, hF₂v] at hR
  rw [hRv] at h₂r
  rw [hF₂v] at hF₂
  set D := (divModMonic a b).2 with hD
  have hDlen : D.length ≤ a.length := length_divModMonic_snd_le a b
  have hlenR : x₂.mem R = D.length := hR.2.1
  have hRF : R + D.length < F₂ := hR.1
  have hffit : Fits w F₂ := hfit.of_le (by unfold alloc DivModMonicRes.alloc at *; omega)
  wram_exec [hRv, hlenR]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  wram_call (TrimRes.call_exec h11 (nb11 lr) (nb11 tl) (nb11 ld) (by decide) (by decide)
    (by decide) hp x₃ (l := D) (f := F₂) (by subst hx₃; wram_simp [hRv]; exact hR.toView)
    (by subst hx₃; wram_simp) hffit)
    with x₄ ⟨h₄tl, -, -, h₄m, h₄r⟩
  have g₄ : ∀ j : Fin 62, 47 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → x₄.regs j = x₃.regs j :=
    fun j hj b₁ b₂ b₃ => h₄r j (nb11 j hj) b₁ b₂ b₃
  have k₄ : x₄.regs rr = R ∧ x₄.regs zero = 0 ∧ x₄.regs one = 1 ∧ x₄.regs pp = p ∧
      x₄.regs frontier = F₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₄ _ (by decide) (by decide) (by decide) (by decide)] <;>
      subst hx₃ <;> wram_simp [hRv, hF₂v]
    · rw [hfr₂ zero (nb47 zero) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
    · rw [hfr₂ one (nb47 one) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
    · rw [hfr₂ pp (nb47 pp) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpp]
  obtain ⟨k₄rr, k₄z, k₄one, k₄pp, k₄F⟩ := k₄
  have hTL : (trim D).length ≤ D.length := length_trim_le D
  have hmod := modMonic_eq_axpyL a b
  have hmodlen : (PolyW.axpyL ([] : List (ZMod p)) 1 (D.take (trim D).length) 0).length ≤
      a.length := by
    rw [PolyW.axpyL_nil_one_zero, List.length_take]
    omega
  have em₄ : x₄.mem = x₂.mem := by rw [h₄m, em₃]
  wram_call (AxpyRes.call_exec h18 (nb zero) (nb rr) (nb tl) (nb one) (nb zero) (nb pp)
    (nb frontier) (nb res) (by decide) hp x₄ (a := ([] : List (ZMod p)))
    (b := D.take (trim D).length) (c := 1) (k := 0) (f := F₂) k₄F k₄pp
    (by rw [k₄one, hval1]) k₄z (by rw [k₄rr, em₄]; exact ResView.nil (by omega))
    (by rw [k₄z]; rfl) (by rw [k₄rr, em₄]; exact hR.take _)
    (by rw [h₄tl, List.length_take, min_eq_left hTL])
    (hfit.of_le (by unfold alloc DivModMonicRes.alloc at *; omega)))
    with x₅ ⟨h₅res, h₅list, h₅F, h₅m, h₅r⟩
  rw [← hmod] at h₅list h₅F
  have hmlen : (modMonic a b).length ≤ a.length := by rw [hmod]; exact hmodlen
  have g₅ : ∀ j : Fin 62, 47 ≤ j.val → j ≠ res → j ≠ frontier → x₅.regs j = x₄.regs j :=
    fun j hj b₁ b₂ => h₅r j (nb j hj) b₁ b₂
  have thru : ∀ j : Fin 62, 47 ≤ j.val → j ≠ res → j ≠ frontier → j ≠ tl → j ≠ ld → j ≠ dg →
      j ≠ lr → j ≠ rq → j ≠ rr → j ≠ one → j ≠ zero → x₅.regs j = x.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀
    rw [g₅ j hj b₁ b₂, g₄ j hj b₃ b₄ b₅]
    subst hx₃
    wram_simp
    rw [hfr₂ j (nb47 j hj) b₇ b₈ b₂]
    subst hx₁
    wram_simp
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time AxpyRes.time TrimRes.time
    omega
  · rw [h₅res]; have := hR.1; omega
  · rw [h₅res, h₅F]; exact h₅list
  · rw [h₅F]; unfold alloc DivModMonicRes.alloc at *; omega
  · rw [h₅m q (by omega), em₄, hm₂ q hq, em₁]
  · exact thru pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [thru la (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hla]
  · exact thru pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [thru lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hlb]
  · rw [thru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hpp]

/-- Call `ModMonicRes.program` in the bank `0, …, 61` of a file of `n ≥ 62` registers. -/
def call {n : ℕ} (h : 62 ≤ n) (rpa rla rpb rlb rp rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bp := g pp
  let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the remainder.** `ModMonicRes.exec` through `call`, for caller registers outside the
bank: the address of `modMonic a b` (at least `f`) in `rres`, the new frontier in `rfr`; every
register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 62 ≤ n) {rpa rla rpb rlb rp rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ResView x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : ResView x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hfit : Fits w (f + alloc a.length)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rp rfr rres) x y (time a.length b.length + 8) ∧
      f ≤ y.regs rres ∧ ResListAt y.mem (y.regs rres) (modMonic a b) (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc a.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₅ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (ModMonicRes.exec hp hp1 (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₃]; exact ha) e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₅]; exact hb) e₆ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hlist, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end ModMonicRes

/-! ### Division with remainder over `𝔽ₚ` -/

namespace DivModFRes

/-- Input: the dividend `a` (a view; preserved). -/
abbrev pa : Fin 65 := 47
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 65 := 48
/-- Input: the divisor `b` (a view; preserved). -/
abbrev pb : Fin 65 := 49
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 65 := 50
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 65 := 51
/-- The frontier. -/
abbrev frontier : Fin 65 := 52
/-- Output: the address of the quotient. -/
abbrev rq : Fin 65 := 53
/-- Output: the address of the remainder. -/
abbrev rr : Fin 65 := 54
/-- Constant one. -/
abbrev one : Fin 65 := 55
/-- Constant zero. -/
abbrev zero : Fin 65 := 56
/-- The trimmed length of `b` (unused). -/
abbrev tl : Fin 65 := 57
/-- The leading coefficient of `b`. -/
abbrev ld : Fin 65 := 58
/-- The degree of `b` (unused). -/
abbrev dg : Fin 65 := 59
/-- The inverse of the leading coefficient. -/
abbrev iv : Fin 65 := 60
/-- The normalized divisor `(lead b)⁻¹ b`. -/
abbrev pB : Fin 65 := 61
/-- Its length. -/
abbrev lB : Fin 65 := 62
/-- The quotient of the monic division. -/
abbrev q0 : Fin 65 := 63
/-- Its length. -/
abbrev lq0 : Fin 65 := 64

theorem h8 : 8 ≤ 65 := by norm_num
theorem h11 : 11 ≤ 65 := by norm_num
theorem h18 : 18 ≤ 65 := by norm_num
theorem h47 : 47 ≤ 65 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb8 (j : Fin 65) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h8 i ≠ j :=
  fun i => natBank_ne h8 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb11 (j : Fin 65) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb18 (j : Fin 65) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb47 (j : Fin 65) (hj : 47 ≤ j.val := by decide) : ∀ i, natBank h47 i ≠ j :=
  fun i => natBank_ne h47 hj i

/-- **Division with remainder over `𝔽ₚ`** `divModF a b`: the inverse `c` of `lead b`, long division
by `c b`, and the quotient times `c`. -/
def program : Code .standard 65 := ram[
  one ← #1; zero ← #0;
  ⟪TrimRes.call h11 pb lb tl ld dg⟫;
  ⟪InvRes.call h8 ld pp iv⟫;
  ⟪AxpyRes.call h18 pb zero pb lb iv zero pp frontier pB⟫;
  lB ← *pB;
  ⟪DivModMonicRes.call h47 pa la pB lB pp frontier q0 rr⟫;
  lq0 ← *q0;
  ⟪AxpyRes.call h18 q0 zero q0 lq0 iv zero pp frontier rq⟫ ]

/-- The instruction bound. -/
def time (La Lb p : ℕ) : ℕ := DivModMonicRes.time La Lb + 41 * Lb + 29 * La + 5 * p + 100

/-- The cells allocated. -/
def alloc (La Lb : ℕ) : ℕ := DivModMonicRes.alloc La + La + Lb + 2

/-- `divModF` through the linear operation and long division. -/
theorem divModF_eq {p : ℕ} [Fact p.Prime] (a b : List (ZMod p)) :
    divModF a b = (PolyW.axpyL [] (lead b)⁻¹
        (divModMonic a (PolyW.axpyL [] (lead b)⁻¹ b 0)).1 0,
      (divModMonic a (PolyW.axpyL [] (lead b)⁻¹ b 0)).2) := by
  rw [divModF, ← PolyW.smul_eq_axpyL, ← PolyW.smul_eq_axpyL]

set_option maxHeartbeats 1000000 in
/-- **Division with remainder over `𝔽ₚ` on residue lists.** For a prime `p < radix w` in `pp`,
views of `a` at `pa` and `b` at `pb` below the frontier `f` with their lengths in `la` and `lb`,
the program writes the quotient `(divModF a b).1` and the remainder `(divModF a b).2` at addresses
`≥ f` left in `rq` and `rr`, below the new frontier, within `time |a| |b| p` instructions and
`alloc |a| |b|` cells. Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) (x : Data 65)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ResView x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : ResView x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length p) ∧
      f ≤ y.regs rq ∧ ResListAt y.mem (y.regs rq) (divModF a b).1 (y.regs frontier) ∧
      f ≤ y.regs rr ∧ ResListAt y.mem (y.regs rr) (divModF a b).2 (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.length b.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pp = p := by
  have hp1 : 1 < p := hpr.out.one_lt
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hff : Fits w f := hfit.of_le (by omega)
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  set c := (lead b)⁻¹ with hc
  set b' := PolyW.axpyL [] c b 0 with hb'
  have hb'len : b'.length = b.length := by rw [hb', PolyW.length_axpyL]; simp
  set D := divModMonic a b' with hD
  have hD1 : D.1.length ≤ a.length := (PolyW.length_iterate_divStep_le a b' a.length).2
  have hD2 : D.2.length ≤ a.length := length_divModMonic_snd_le a b'
  set q' := PolyW.axpyL [] c D.1 0 with hq'
  have hq'len : q'.length = D.1.length := by rw [hq', PolyW.length_axpyL]; simp
  have hdmf := divModF_eq a b
  rw [← hc, ← hb', ← hD, ← hq'] at hdmf
  have hallocv : alloc a.length b.length = DivModMonicRes.alloc a.length + a.length + b.length + 2 :=
    rfl
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (TrimRes.call_exec h11 (nb11 lb) (nb11 tl) (nb11 ld) (by decide) (by decide)
    (by decide) hp x₁ (l := b) (f := f) (by subst hx₁; wram_simp [hB]; exact hb)
    (by subst hx₁; wram_simp [hlb]) hff)
    with x₂ ⟨-, h₂ld, -, h₂m, h₂r⟩
  have g₂ : ∀ j : Fin 65, 47 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → x₂.regs j = x₁.regs j :=
    fun j hj b₁ b₂ b₃ => h₂r j (nb11 j hj) b₁ b₂ b₃
  have k₂pp : x₂.regs pp = p := by
    rw [g₂ pp (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpp]
  refine WP.seq ?_
  wram_call (InvRes.call_exec h8 (nb8 pp) hp x₂ (c := lead b) h₂ld k₂pp)
    with x₃ ⟨h₃iv, h₃m, h₃r⟩
  have g₃ : ∀ j : Fin 65, 47 ≤ j.val → j ≠ iv → x₃.regs j = x₂.regs j :=
    fun j hj b₁ => h₃r j (nb8 j hj) b₁
  have g₂₃ : ∀ j : Fin 65, 47 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → j ≠ iv →
      x₃.regs j = x₁.regs j := fun j hj b₁ b₂ b₃ b₄ => by rw [g₃ j hj b₄, g₂ j hj b₁ b₂ b₃]
  have em₃ : x₃.mem = x.mem := by rw [h₃m, h₂m]; subst hx₁; rfl
  have k₃ : x₃.regs frontier = f ∧ x₃.regs zero = 0 ∧ x₃.regs pb = B ∧ x₃.regs lb = b.length ∧
      x₃.regs pp = p ∧ x₃.regs one = 1 ∧ x₃.regs pa = A ∧ x₃.regs la = a.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [g₂₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;> subst hx₁ <;>
      wram_simp [hf, hB, hlb, hpp, hA, hla]
  obtain ⟨k₃F, k₃z, k₃pb, k₃lb, k₃pp, k₃one, k₃pa, k₃la⟩ := k₃
  refine WP.seq ?_
  wram_call (AxpyRes.call_exec h18 (nb18 zero) (nb18 pb) (nb18 lb) (nb18 iv) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 pB) (by decide) hp x₃ (a := ([] : List (ZMod p))) (b := b)
    (c := c) (k := 0) (f := f) k₃F k₃pp h₃iv k₃z
    (by rw [k₃pb, em₃]; exact ResView.nil (by have := hb.1; omega)) (by rw [k₃z]; rfl)
    (by rw [k₃pb, em₃]; exact hb) k₃lb (hfit.of_le (by rw [← hb', hb'len]; unfold alloc; omega)))
    with x₄ ⟨h₄B, h₄list, h₄F, h₄m, h₄r⟩
  rw [← hb', hb'len] at h₄F
  rw [← hb'] at h₄list
  rw [hb'len] at h₄list
  have g₄ : ∀ j : Fin 65, 47 ≤ j.val → j ≠ pB → j ≠ frontier → x₄.regs j = x₃.regs j :=
    fun j hj b₁ b₂ => h₄r j (nb18 j hj) b₁ b₂
  have hlenb' : x₄.mem f = b'.length := by rw [h₄list.2.1, hb'len]
  have hBf := hb.1
  have hAf := ha.1
  wram_exec [h₄B, hlenb']
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = x₄.mem := by subst hx₅; rfl
  have m₅ : ∀ q < f, x₅.mem q = x.mem q := fun q hq => by rw [em₅, h₄m q hq, em₃]
  have k₅ : x₅.regs frontier = f + b.length + 1 ∧ x₅.regs pp = p ∧ x₅.regs pa = A ∧
      x₅.regs la = a.length ∧ x₅.regs pB = f ∧ x₅.regs lB = b'.length ∧ x₅.regs zero = 0 ∧
      x₅.regs iv = c.val := by
    subst hx₅
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [h₄F, h₄B, hlenb']
    · rw [g₄ pp (by decide) (by decide) (by decide), k₃pp]
    · rw [g₄ pa (by decide) (by decide) (by decide), k₃pa]
    · rw [g₄ la (by decide) (by decide) (by decide), k₃la]
    · rw [g₄ zero (by decide) (by decide) (by decide), k₃z]
    · rw [g₄ iv (by decide) (by decide) (by decide), h₃iv]
  obtain ⟨k₅F, k₅pp, k₅pa, k₅la, k₅pB, k₅lB, k₅z, k₅iv⟩ := k₅
  wram_call (DivModMonicRes.call_exec h47 (nb47 la) (nb47 pB) (nb47 lB) (nb47 pp)
    (nb47 frontier) (nb47 q0) (nb47 rr) (by decide) (by decide) (by decide) hp hp1 x₅ (a := a)
    (b := b') (f := f + b.length + 1) k₅F k₅pp
    (by rw [k₅pa]; exact (ha.mono_mem fun q hq => m₅ q hq).mono (by omega)) k₅la
    (by rw [k₅pB, em₅]; exact h₄list.toView) k₅lB (hfit.of_le (by unfold alloc; omega)))
    with x₆ ⟨h₆q, h₆Q, h₆r, h₆R, h₆F, h₆m, h₆fr⟩
  have g₆ : ∀ j : Fin 65, 47 ≤ j.val → j ≠ q0 → j ≠ rr → j ≠ frontier →
      x₆.regs j = x₅.regs j := fun j hj b₁ b₂ b₃ => h₆fr j (nb47 j hj) b₁ b₂ b₃
  obtain ⟨Q0, hQ0⟩ : ∃ q, x₆.regs q0 = q := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ q, x₆.regs rr = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ q, x₆.regs frontier = q := ⟨_, rfl⟩
  rw [hQ0, hF₂] at h₆Q
  rw [hR0, hF₂] at h₆R
  rw [hQ0] at h₆q
  rw [hR0] at h₆r
  rw [hF₂] at h₆F
  have hlQ : x₆.mem Q0 = D.1.length := h₆Q.2.1
  wram_exec [hQ0, hlQ]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = x₆.mem := by subst hx₇; rfl
  have k₇ : x₇.regs frontier = F₂ ∧ x₇.regs pp = p ∧ x₇.regs q0 = Q0 ∧
      x₇.regs lq0 = D.1.length ∧ x₇.regs zero = 0 ∧ x₇.regs iv = c.val := by
    subst hx₇
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hF₂, hQ0, hlQ]
    · rw [g₆ pp (by decide) (by decide) (by decide) (by decide), k₅pp]
    · rw [g₆ zero (by decide) (by decide) (by decide) (by decide), k₅z]
    · rw [g₆ iv (by decide) (by decide) (by decide) (by decide), k₅iv]
  obtain ⟨k₇F, k₇pp, k₇q0, k₇lq0, k₇z, k₇iv⟩ := k₇
  have hq'fit : F₂ + q'.length + 1 ≤ f + alloc a.length b.length := by
    rw [hq'len]; unfold alloc; omega
  wram_call (AxpyRes.call_exec h18 (nb18 zero) (nb18 q0) (nb18 lq0) (nb18 iv) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 rq) (by decide) hp x₇ (a := ([] : List (ZMod p)))
    (b := D.1) (c := c) (k := 0) (f := F₂) k₇F k₇pp k₇iv k₇z
    (by rw [k₇q0, em₇]; exact ResView.nil (by have := h₆Q.1; omega)) (by rw [k₇z]; rfl)
    (by rw [k₇q0, em₇]; exact h₆Q.toView) k₇lq0 (hfit.of_le hq'fit))
    with x₈ ⟨h₈q, h₈list, h₈F, h₈m, h₈r⟩
  rw [← hq'] at h₈list h₈F
  have g₈ : ∀ j : Fin 65, 47 ≤ j.val → j ≠ rq → j ≠ frontier → x₈.regs j = x₇.regs j :=
    fun j hj b₁ b₂ => h₈r j (nb18 j hj) b₁ b₂
  have thru : ∀ j : Fin 65, 47 ≤ j.val → j ≠ rq → j ≠ frontier → j ≠ lq0 → j ≠ q0 → j ≠ rr →
      j ≠ lB → j ≠ pB → j ≠ iv → j ≠ tl → j ≠ ld → j ≠ dg → j ≠ one → j ≠ zero →
      x₈.regs j = x.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃
    rw [g₈ j hj b₁ b₂]
    subst hx₇
    wram_simp
    rw [g₆ j hj b₄ b₅ b₂]
    subst hx₅
    wram_simp
    rw [g₄ j hj b₇ b₂, g₂₃ j hj b₉ b₁₀ b₁₁ b₈]
    subst hx₁
    wram_simp
  have hRR : x₈.regs rr = R0 := by
    rw [g₈ rr (by decide) (by decide) (by decide)]
    subst hx₇
    wram_simp [hR0]
  have hm₈ : ∀ q < F₂, x₈.mem q = x₆.mem q := fun q hq => by rw [h₈m q hq, em₇]
  have hQ0F : F₂ > Q0 := by have := h₆Q.1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e₁ : (PolyW.axpyL [] c D.1 0).length = q'.length := rfl
    have e₂ : DivModMonicRes.time a.length b'.length = DivModMonicRes.time a.length b.length := by
      rw [hb'len]
    have e₃ : (PolyW.axpyL [] c b 0).length = b.length := hb'len
    unfold time AxpyRes.time TrimRes.time InvRes.time
    omega
  · rw [h₈q]; omega
  · rw [h₈q, h₈F, hdmf]; exact h₈list
  · rw [hRR]; omega
  · rw [hRR, h₈F, hdmf]
    exact (h₆R.mono_mem fun q hq => hm₈ q hq).mono (by omega)
  · rw [h₈F]; unfold alloc; omega
  · rw [hm₈ q (by omega), h₆m q (by omega), m₅ q hq]
  · rw [thru pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hA]
  · rw [thru la (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hla]
  · rw [thru pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hB]
  · rw [thru lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hlb]
  · rw [thru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpp]

/-- Call `DivModFRes.program` in the bank `0, …, 64` of a file of `n ≥ 65` registers. -/
def call {n : ℕ} (h : 65 ≤ n) (rpa rla rpb rlb rp rfr rrq rrr : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bp := g pp
  let bfr := g frontier; let brq := g rq; let brr := g rr
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rrq ← brq; rrr ← brr; rfr ← bfr ]

/-- **Calling the division over `𝔽ₚ`.** `DivModFRes.exec` through `call`, for caller registers
outside the bank: the quotient and the remainder at addresses `≥ f` in `rrq` and `rrr`, the new
frontier in `rfr`; every register outside the bank other than `rrq`, `rrr`, `rfr` is
unchanged. -/
theorem call_exec {n w p : ℕ} [Fact p.Prime] (h : 65 ≤ n) {rpa rla rpb rlb rp rfr rrq rrr : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrrq : ∀ i, natBank h i ≠ rrq)
    (hrrr : ∀ i, natBank h i ≠ rrr) (h₁ : rrq ≠ rrr) (h₂ : rrq ≠ rfr) (h₃ : rrr ≠ rfr)
    (hp : p < radix w) (x : Data n) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ResView x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : ResView x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rp rfr rrq rrr) x y
        (time a.length b.length p + 9) ∧
      f ≤ y.regs rrq ∧ ResListAt y.mem (y.regs rrq) (divModF a b).1 (y.regs rfr) ∧
      f ≤ y.regs rrr ∧ ResListAt y.mem (y.regs rrr) (divModF a b).2 (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc a.length b.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rrq → j ≠ rrr → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₅ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (DivModFRes.exec hp (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₃]; exact ha) e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₅]; exact hb) e₆ hfit)
    renamed (natBank_injective h) with y ⟨⟨hq, hQ, hr, hR, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hq, by wram_simp; exact hQ, by wram_simp; exact hr,
    by wram_simp; exact hR, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj b₁ b₂ b₃ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end DivModFRes

end ShortestVectorLIP.WordRAM
