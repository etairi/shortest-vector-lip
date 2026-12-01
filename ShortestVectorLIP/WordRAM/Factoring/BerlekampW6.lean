import ShortestVectorLIP.WordRAM.Factoring.BerlekampW5
import ShortestVectorLIP.WordRAM.Factoring.PolyW4

/-!
# Berlekamp's algorithm on the word RAM, VI: `X^p mod F`

This file continues `BerlekampW5.lean` with the first step of the Petr–Berlekamp matrix of
Berlekamp's algorithm ([LLL82, §3], `Factoring/Berlekamp.lean`, [vzGG, Algorithm 14.31,
step 1]): `berlekampXPowMod p F = X^p mod F`, computed as the Level-F function does, by `1 mod F`
and then `p` multiplications by `X` modulo `F`: `a ← modMonic (shift 1 a) F`, with
`shift 1 a = axpyL [] 1 a 1` (`AxpyRes.call`) and the remainder `ModMonicRes.call` of `PolyW4.lean`.

For a monic `F` every `a` has at most `deg F < |F|` coefficients (`berlekampXPowMod_spec`), so one
multiplication costs at most `bodyTime |F| = AxpyRes.time |F| + ModMonicRes.time |F| |F| + 21`
instructions and `stepAlloc |F| = |F| + 1 + ModMonicRes.alloc |F|` cells; the whole computation
costs `time |F| p = p (bodyTime |F| + 2) + ModMonicRes.time 1 |F| + 19` instructions and
`alloc |F| p = 2 + ModMonicRes.alloc 1 + p · stepAlloc |F|` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

/-! ### Monotonicity of the costs of the polynomial tools -/

/-- The cost of `AxpyRes` is monotone. -/
theorem axpy_time_mono {a a' : ℕ} (h : a ≤ a') : AxpyRes.time a ≤ AxpyRes.time a' := by
  unfold AxpyRes.time
  omega

/-- The cost of `ModMonicRes` is monotone. -/
theorem modMonic_time_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    ModMonicRes.time a b ≤ ModMonicRes.time a' b' := by
  unfold ModMonicRes.time DivModMonicRes.time DivModMonicRes.stepTime TrimRes.time
  have := Nat.mul_le_mul ha (show 70 * a + 110 + 2 ≤ 70 * a' + 110 + 2 by omega)
  omega

/-- The allocation of `ModMonicRes` is monotone. -/
theorem modMonic_alloc_mono {a a' : ℕ} (ha : a ≤ a') :
    ModMonicRes.alloc a ≤ ModMonicRes.alloc a' := by
  unfold ModMonicRes.alloc DivModMonicRes.alloc DivModMonicRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * a + 2 ≤ 2 * a' + 2 by omega)
  omega

/-- The cost of `MulRes` is monotone. -/
theorem mul_time_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    MulRes.time a b ≤ MulRes.time a' b' := by
  unfold MulRes.time MulRes.stepTime
  have := Nat.mul_le_mul ha (show 58 * (a + b) + 112 + 2 ≤ 58 * (a' + b') + 112 + 2 by omega)
  omega

/-- The allocation of `MulRes` is monotone. -/
theorem mul_alloc_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    MulRes.alloc a b ≤ MulRes.alloc a' b' := by
  unfold MulRes.alloc MulRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * (a + b) + 3 ≤ 2 * (a' + b') + 3 by omega)
  omega

/-- A monic list has more entries than its degree. -/
theorem deg_lt_length_of_monic {p : ℕ} [Fact p.Prime] {F : List (ZMod p)}
    (hF : (toPoly F).Monic) : deg F < F.length :=
  deg_lt_length fun h => hF.ne_zero ((trim_eq_nil_iff F).1 h)

/-- `1 = [1]` as a residue view at `q`, when the cell `q + 1` holds `1`. -/
theorem resView_one {p : ℕ} [Fact p.Prime] {m : ℕ → ℕ} {q f : ℕ} (h1 : m (q + 1) = 1)
    (hq : q + 1 < f) : ResView m q ([1] : List (ZMod p)) f := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  refine ⟨by simpa using hq, fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  rw [Nat.add_zero, h1]
  simp [ZMod.val_one p]

end BerlekampW

namespace BerlekampXPowW

/-- Input: the divisor `F` (a view; preserved). -/
abbrev pF : Fin 76 := 62
/-- Input: the length of `F` (preserved). -/
abbrev lF : Fin 76 := 63
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 76 := 64
/-- The frontier. -/
abbrev frontier : Fin 76 := 65
/-- Output: the address of `X^p mod F`. -/
abbrev res : Fin 76 := 66
/-- Constant one. -/
abbrev one : Fin 76 := 67
/-- Constant zero. -/
abbrev zero : Fin 76 := 68
/-- The loop index. -/
abbrev ii : Fin 76 := 69
/-- The current power `a = X^i mod F`. -/
abbrev pa : Fin 76 := 70
/-- Its length. -/
abbrev la : Fin 76 := 71
/-- The shifted power `X a`. -/
abbrev pS : Fin 76 := 72
/-- Its length. -/
abbrev lS : Fin 76 := 73
/-- The base of the view of the list `[1]`. -/
abbrev pone : Fin 76 := 74
/-- Address scratch. -/
abbrev addr : Fin 76 := 75

/-- The bank of `ModMonicRes`. -/
theorem h62 : 62 ≤ 76 := by norm_num
/-- The bank of `AxpyRes`. -/
theorem h18 : 18 ≤ 76 := by norm_num

/-- A register outside the bank of `ModMonicRes`. -/
theorem nb62 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i

/-- A register outside the bank of `AxpyRes`. -/
theorem nb18 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i

/-- The length of the new power, and the next index. -/
def next : Code .standard 76 := ram[ la ← *pa; ii ← ii + one ]

/-- One multiplication by `X` modulo `F`: `a ← modMonic (shift 1 a) F`. -/
def body : Code .standard 76 := ram[
  ⟪AxpyRes.call h18 pa zero pa la one one pp frontier pS⟫;
  lS ← *pS;
  ⟪ModMonicRes.call h62 pS lS pF lF pp frontier pa⟫;
  ⟪next⟫ ]

/-- **`X^p mod F`**: the list `[1]` at the frontier, `a = 1 mod F`, then `p` multiplications by
`X` modulo `F`. -/
def program : Code .standard 76 := ram[
  one ← #1; zero ← #0;
  pone ← frontier; addr ← pone + one; *addr ← one; frontier ← addr + one;
  ⟪ModMonicRes.call h62 pone one pF lF pp frontier pa⟫;
  la ← *pa; ii ← #0;
  while ii < pp do [ ⟪body⟫ ];
  res ← pa ]

/-- The instruction bound of one multiplication, for `F` of length `LF`. -/
def bodyTime (LF : ℕ) : ℕ := AxpyRes.time LF + ModMonicRes.time LF LF + 21

/-- The cells allocated by one multiplication. -/
def stepAlloc (LF : ℕ) : ℕ := LF + 1 + ModMonicRes.alloc LF

/-- The instruction bound. -/
def time (LF p : ℕ) : ℕ := p * (bodyTime LF + 2) + ModMonicRes.time 1 LF + 19

/-- The cells allocated. -/
def alloc (LF p : ℕ) : ℕ := 2 + ModMonicRes.alloc 1 + p * stepAlloc LF

/-- **The next power.** -/
theorem next_exec {w : ℕ} (y : Data 76) {k A n : ℕ} (hii : y.regs ii = k) (hone : y.regs one = 1)
    (hpa : y.regs pa = A) (hA : y.mem A = n) (hfit : Fits w (k + 1)) :
    ∃ z, ExecWithin w next y z 2 ∧ z.regs ii = k + 1 ∧ z.regs la = n ∧ z.mem = y.mem ∧
      ∀ r : Fin 76, r ≠ ii → r ≠ la → z.regs r = y.regs r := by
  unfold next
  wram_exec [hii, hone, hpa, hA]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h1 h2 => by wram_simp⟩

/-- The loop invariant after `k` multiplications. -/
def Inv {p : ℕ} [Fact p.Prime] (PF f R0 : ℕ) (M₀ : ℕ → ℕ) (F : List (ZMod p)) (k : ℕ)
    (y : Data 76) : Prop :=
  y.regs pF = PF ∧ y.regs lF = F.length ∧ y.regs pp = p ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs la = (berlekampXPowMod k F).length ∧ f ≤ y.regs pa ∧
    ResListAt y.mem (y.regs pa) (berlekampXPowMod k F) (y.regs frontier) ∧
    y.regs frontier ≤ R0 + k * stepAlloc F.length ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One multiplication by `X` modulo `F`** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {PF f R0 : ℕ} {M₀ : ℕ → ℕ}
    {F : List (ZMod p)} (hFm : (toPoly F).Monic) (hFv : ResView M₀ PF F f)
    (hfit : Fits w (R0 + p * stepAlloc F.length)) (y : Data 76)
    (hy : Inv PF f R0 M₀ F (y.regs ii) y) (hk : y.regs ii < p) :
    ∃ z, ExecWithin w body y z (bodyTime F.length) ∧ Inv PF f R0 M₀ F (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : Fact (1 < p) := ⟨hp1⟩
  obtain ⟨hpF, hlF, hpp, hone, hzero, hla, hfa, ha, hF2, hM⟩ := hy
  obtain ⟨k, hkv⟩ : ∃ k, y.regs ii = k := ⟨_, rfl⟩
  rw [hkv] at hk hla ha hF2 ⊢
  obtain ⟨A, hA⟩ : ∃ A, y.regs pa = A := ⟨_, rfl⟩
  obtain ⟨Fk, hFk⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  rw [hA, hFk] at ha
  rw [hA] at hfa
  rw [hFk] at hF2
  have hXlen : (berlekampXPowMod k F).length ≤ deg F := (berlekampXPowMod_spec hFm k).2
  have hdegF : deg F < F.length := BerlekampW.deg_lt_length_of_monic hFm
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hS : PolyW.axpyL ([] : List (ZMod p)) 1 (berlekampXPowMod k F) 1 =
      shift 1 (berlekampXPowMod k F) := (PolyW.shift_eq_axpyL 1 _).symm
  have hSlen : (PolyW.axpyL ([] : List (ZMod p)) 1 (berlekampXPowMod k F) 1).length =
      (berlekampXPowMod k F).length + 1 := by
    rw [hS, length_shift]
    omega
  have hAF : A + (berlekampXPowMod k F).length < Fk := ha.1
  have hkp : (k + 1) * stepAlloc F.length ≤ p * stepAlloc F.length :=
    Nat.mul_le_mul_right _ hk
  have hsucc : (k + 1) * stepAlloc F.length = k * stepAlloc F.length + stepAlloc F.length := by
    ring
  have hEv : stepAlloc F.length = F.length + 1 + ModMonicRes.alloc F.length := rfl
  have hEm := BerlekampW.modMonic_alloc_mono (show (berlekampXPowMod k F).length + 1 ≤ F.length
    by omega)
  have hFvy : ResView y.mem PF F Fk := (hFv.mono_mem fun a ha => hM a ha).mono (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (AxpyRes.call_exec h18 (nb18 zero) (nb18 pa) (nb18 la) (nb18 one) (nb18 one)
    (nb18 pp) (nb18 frontier) (nb18 pS) (by decide) hp y (a := ([] : List (ZMod p)))
    (b := berlekampXPowMod k F) (c := 1) (k := 1) (f := Fk) hFk hpp (by rw [hone, hval1]) hone
    (by rw [hA]; exact ResView.nil (by omega)) (by rw [hzero]; rfl)
    (by rw [hA]; exact ha.toView) hla (hfit.of_le (by rw [hSlen]; omega)))
    with y₁ ⟨h₁S, h₁list, h₁F, h₁m, h₁r⟩
  rw [hSlen] at h₁list h₁F
  rw [hS] at h₁list
  have g₁ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ pS → r ≠ frontier → y₁.regs r = y.regs r :=
    fun r hr h1 h2 => h₁r r (nb18 r hr) h1 h2
  have hlenS : y₁.mem Fk = (berlekampXPowMod k F).length + 1 := by
    rw [h₁list.2.1, length_shift]
    omega
  wram_exec [h₁S, hlenS]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hlen1 : (shift 1 (berlekampXPowMod k F)).length = (berlekampXPowMod k F).length + 1 := by
    rw [length_shift]
    omega
  have hfit₂ : Fits w (Fk + ((berlekampXPowMod k F).length + 1) + 1 +
      ModMonicRes.alloc (shift 1 (berlekampXPowMod k F)).length) :=
    hfit.of_le (by rw [hlen1]; omega)
  wram_call (ModMonicRes.call_exec h62 (nb62 lS) (nb62 pF) (nb62 lF) (nb62 pp) (nb62 frontier)
    (nb62 pa) (by decide) hp hp1 y₂ (a := shift 1 (berlekampXPowMod k F)) (b := F)
    (f := Fk + ((berlekampXPowMod k F).length + 1) + 1)
    (by subst hy₂; wram_simp [h₁F]) (by subst hy₂; wram_simp; rw [g₁ pp (by decide)
      (by decide) (by decide), hpp])
    (by rw [em₂]; subst hy₂; wram_simp [h₁S]; exact h₁list.toView)
    (by subst hy₂; wram_simp [hlenS]; rw [length_shift]; omega)
    (by rw [em₂]; subst hy₂; wram_simp; rw [g₁ pF (by decide) (by decide) (by decide), hpF]
        exact (hFvy.mono_mem fun a ha => h₁m a ha).mono (by omega))
    (by subst hy₂; wram_simp; rw [g₁ lF (by decide) (by decide) (by decide), hlF])
    hfit₂)
    with y₃ ⟨h₃A, h₃list, h₃F, h₃m, h₃r⟩
  have g₃ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ pa → r ≠ frontier → y₃.regs r = y₂.regs r :=
    fun r hr h1 h2 => h₃r r (nb62 r hr) h1 h2
  rw [← berlekampXPowMod_succ] at h₃list
  have hfk : Fits w (k + 1) := (BerlekampW.fits_two_mul_of_lt_radix hp).of_le (by omega)
  wram_call (next_exec y₃ (k := k) (A := y₃.regs pa)
    (n := (berlekampXPowMod (k + 1) F).length)
    (by rw [g₃ ii (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
        rw [g₁ ii (by decide) (by decide) (by decide), hkv])
    (by rw [g₃ one (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
        rw [g₁ one (by decide) (by decide) (by decide), hone])
    rfl h₃list.2.1 hfk)
    with z ⟨hzii, hzla, hzm, hzr⟩
  have hthru : ∀ r : Fin 76, 62 ≤ r.val → r ≠ ii → r ≠ la → r ≠ pa → r ≠ frontier → r ≠ lS →
      r ≠ pS → z.regs r = y.regs r := by
    intro r hr b₁ b₂ b₃ b₄ b₅ b₆
    rw [hzr r b₁ b₂, g₃ r hr b₃ b₄]
    subst hy₂
    wram_simp
    rw [g₁ r hr b₆ b₄]
  have hzA : z.regs pa = y₃.regs pa := hzr pa (by decide) (by decide)
  have hzF : z.regs frontier = y₃.regs frontier := hzr frontier (by decide) (by decide)
  have hT1 := BerlekampW.axpy_time_mono (show (berlekampXPowMod k F).length + 1 ≤ F.length
    by omega)
  have hT2 := BerlekampW.modMonic_time_mono (show (shift 1 (berlekampXPowMod k F)).length ≤
    F.length by omega) (le_refl F.length)
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, hzla, ?_, ?_, ?_, fun a ha => ?_⟩, hzii⟩
  · rw [hSlen] at *
    unfold bodyTime
    omega
  · rw [hthru pF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpF]
  · rw [hthru lF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hlF]
  · rw [hthru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpp]
  · rw [hthru one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  · rw [hthru zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hzero]
  · rw [hzA]
    omega
  · rw [hzA, hzF, hzm]
    exact h₃list
  · rw [hzF]
    rw [hlen1] at h₃F
    omega
  · rw [hzm, h₃m a (by omega), em₂, h₁m a (by omega), hM a ha]

/-- **`X^p mod F` on the word RAM.** For a monic `F` (a view at `pF` below the frontier `f`, its
length in `lF`) and a prime `p < radix w` in `pp`, the program writes `berlekampXPowMod p F` at an
address `≥ f` left in `res`, below the new frontier, within `time |F| p` instructions and
`alloc |F| p` cells. Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 76) {F : List (ZMod p)}
    {f : ℕ} (hFm : (toPoly F).Monic) (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hFv : ResView x.mem (x.regs pF) F f) (hlF : x.regs lF = F.length)
    (hfit : Fits w (f + alloc F.length p)) :
    ∃ y, ExecWithin w program x y (time F.length p) ∧ f ≤ y.regs res ∧
      ResListAt y.mem (y.regs res) (berlekampXPowMod p F) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc F.length p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pF = x.regs pF ∧ y.regs lF = F.length ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PF, hPF⟩ : ∃ P, x.regs pF = P := ⟨_, rfl⟩
  rw [hPF] at hFv ⊢
  have hPFf := hFv.1
  have hallocv : alloc F.length p = 2 + ModMonicRes.alloc 1 + p * stepAlloc F.length := rfl
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem (f + 1) 1 := by
    subst hx₁
    simp only [Data.write_mem, Data.set_mem]
  have hFv₁ : ResView x₁.mem PF F (f + 1 + 1) := by
    rw [em₁]
    exact (hFv.mono_mem fun a ha => Function.update_of_ne (by omega) _ _).mono (by omega)
  wram_call (ModMonicRes.call_exec h62 (nb62 one) (nb62 pF) (nb62 lF) (nb62 pp) (nb62 frontier)
    (nb62 pa) (by decide) hp hp1 x₁ (a := ([1] : List (ZMod p))) (b := F) (f := f + 1 + 1)
    (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp [hpp])
    (by
      have hv : x₁.regs pone = f := by subst hx₁; wram_simp [hf]
      rw [hv, em₁]
      exact BerlekampW.resView_one (Function.update_self _ _ _) (by omega))
    (by subst hx₁; wram_simp; rfl)
    (by subst hx₁; wram_simp [hPF]; exact hFv₁ |>.mono_mem fun a _ => rfl)
    (by subst hx₁; wram_simp [hlF]) (hfit.of_le (by simp only [List.length_singleton]; omega)))
    with x₂ ⟨h₂A, h₂list, h₂F, h₂m, h₂r⟩
  simp only [List.length_singleton] at h₂F
  obtain ⟨R0, hR0⟩ : ∃ R, x₂.regs frontier = R := ⟨_, rfl⟩
  rw [hR0] at h₂list h₂F
  have g₂ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ pa → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => h₂r r (nb62 r hr) h1 h2
  have hfR : f ≤ R0 := by have := h₂list.1; omega
  wram_exec [h₂A, h₂list.2.1]
  refine WP.name fun x₃ hx₃ => ?_
  have hi₀ : x₃.regs ii = 0 := by subst hx₃; wram_simp
  have hI : Inv PF f R0 x.mem F (x₃.regs ii) x₃ := by
    rw [hi₀]
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · wram_simp
      rw [g₂ pF (by decide) (by decide) (by decide)]
      subst hx₁
      wram_simp [hPF]
    · wram_simp
      rw [g₂ lF (by decide) (by decide) (by decide)]
      subst hx₁
      wram_simp [hlF]
    · wram_simp
      rw [g₂ pp (by decide) (by decide) (by decide)]
      subst hx₁
      wram_simp [hpp]
    · wram_simp
      rw [g₂ one (by decide) (by decide) (by decide)]
      subst hx₁
      wram_simp
    · wram_simp
      rw [g₂ zero (by decide) (by decide) (by decide)]
      subst hx₁
      wram_simp
    · wram_simp
      rfl
    · wram_simp
      omega
    · wram_simp [hR0]
      exact h₂list
    · wram_simp [hR0]
      omega
    · wram_simp
      rw [h₂m a (by omega), em₁, Function.update_of_ne (by omega)]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := pp) (N := p)
    (T := bodyTime F.length) (body := body) (fun k y => Inv PF f R0 x.mem F k y)
    (fun y hy => hy.2.2.1) (fun y hy hk => body_step hp hFm hFv (hfit.of_le (by omega)) y hy hk)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpF', hlF', hpp', -, -, -, hfa', ha', hF2', hM'⟩ := hyI
  wram_exec
  refine ⟨?_, by wram_simp; exact hfa', by wram_simp; exact ha', by wram_simp; omega,
    fun a ha => by wram_simp; exact hM' a ha, by wram_simp [hpF'], by wram_simp [hlF'],
    by wram_simp [hpp']⟩
  simp only [List.length_singleton]
  unfold time
  omega

/-- Call `BerlekampXPowW.program` in the bank `0, …, 75` of a file of `m ≥ 76` registers. -/
def call {m : ℕ} (h : 76 ≤ m) (rF rlF rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bF := g pF; let blF := g lF; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bF ← rF; blF ← rlF; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling `X^p mod F`.** `BerlekampXPowW.exec` through `call`, for caller registers outside
the bank: the address of `berlekampXPowMod p F` (at least `f`) in `rres`, the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 76 ≤ m) {rF rlF rp rfr rres : Fin m}
    (hrlF : ∀ i, natBank h i ≠ rlF) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {F : List (ZMod p)} {f : ℕ} (hFm : (toPoly F).Monic)
    (hf : x.regs rfr = f) (hpp : x.regs rp = p) (hFv : ResView x.mem (x.regs rF) F f)
    (hlF : x.regs rlF = F.length) (hfit : Fits w (f + alloc F.length p)) :
    ∃ y, ExecWithin w (call h rF rlF rp rfr rres) x y (time F.length p + 6) ∧
      f ≤ y.regs rres ∧ ResListAt y.mem (y.regs rres) (berlekampXPowMod p F) (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc F.length p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pF) = x.regs rF := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h lF) = F.length := by subst hx₁; wram_simp [hlF]
  have e₃ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₄ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (F := F) (f := f) hFm e₄ e₃
    (by show ResView x₁.mem (x₁.regs (natBank h pF)) F f; rw [em₁, e₁]; exact hFv) e₂ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hF2, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hlist, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampXPowW

end ShortestVectorLIP.WordRAM
