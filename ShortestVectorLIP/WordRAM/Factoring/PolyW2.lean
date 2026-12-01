import ShortestVectorLIP.WordRAM.Factoring.PolyW1

/-!
# Polynomial tools of [LLL82, §3] on the word RAM, II: calling conventions and the product

This file continues `PolyW1.lean`. It packages the programs of `PolyW1.lean` as calls from a
larger register file (`AxpyRes.call`, `TrimRes.call`, `InvRes.call`): the arguments are copied
from the caller's registers into the low bank in which the program runs, and the results are copied
back. Their specifications (`call_exec`) take the caller's registers as parameters, with the single
hypothesis that they lie outside the bank, and keep every other register outside the bank.

It then implements the product of residue lists (`MulRes`), following the recursion of `mul`:
`mul (a_i :: l) b = add (smul a_i b) (0 :: mul l b)`, i.e. `axpyL (axpyL [] 1 P 1) a_i b 0` for
`P = mul l b` (`mul_cons_eq_axpyL`), from the last entry of `a` to the first, with two calls of
`AxpyRes` per entry.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Calling the linear operation from a larger register file -/

namespace AxpyRes

/-- Call `AxpyRes.program` in the bank `0, …, 17` of a file of `n ≥ 18` registers: copy the
arguments from `rpa, rla, rpb, rlb, rc, rk, rp, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 18 ≤ n) (rpa rla rpb rlb rc rk rp rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bc := g cc
  let bk := g kk; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bc ← rc; bk ← rk; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the linear operation.** `AxpyRes.exec` through `call`, for caller registers outside
the bank: the result `axpyL a c b k` is written at the frontier `f`, its address is left in `rres`
and the new frontier `f + L + 1` in `rfr`; every register outside the bank other than `rres` and
`rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 18 ≤ n) {rpa rla rpb rlb rc rk rp rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla)
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrlb : ∀ i, natBank h i ≠ rlb)
    (hrc : ∀ i, natBank h i ≠ rc) (hrk : ∀ i, natBank h i ≠ rk) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {a b : List (ZMod p)} {c : ZMod p} {k f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p) (hc : x.regs rc = c.val) (hk : x.regs rk = k)
    (ha : ResView x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : ResView x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hfit : Fits w (f + (PolyW.axpyL a c b k).length + 1)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rc rk rp rfr rres) x y
        (time (PolyW.axpyL a c b k).length + 10) ∧
      y.regs rres = f ∧
      ResListAt y.mem f (PolyW.axpyL a c b k) (f + (PolyW.axpyL a c b k).length + 1) ∧
      y.regs rfr = f + (PolyW.axpyL a c b k).length + 1 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h cc) = c.val := by subst hx₁; wram_simp [hc]
  have e₄ : x₁.regs (natBank h kk) = k := by subst hx₁; wram_simp [hk]
  have e₅ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₇ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₈ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (AxpyRes.exec hp (x₁.comap (natBank h)) (a := a) (b := b) (c := c) (k := k) (f := f)
    e₁ e₂ e₃ e₄ (by show ResView x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₅]; exact ha) e₆
    (by show ResView x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₇]; exact hb) e₈ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -, -, -, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, ?_, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [← hfr]
    exact hlist
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end AxpyRes

namespace TrimRes

/-- Call `TrimRes.program` in the bank `0, …, 10` of a file of `n ≥ 11` registers: copy the
arguments from `rpa`, `rla`, run, copy the results to `rtl`, `rld`, `rdg`. -/
def call {n : ℕ} (h : 11 ≤ n) (rpa rla rtl rld rdg : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let btl := g tl; let bld := g ld; let bdg := g dg
  ram[ bpa ← rpa; bla ← rla; ⟪program.rename g⟫; rtl ← btl; rld ← bld; rdg ← bdg ]

/-- **Calling the trim.** `TrimRes.exec` through `call`, for caller registers outside the bank:
`(trim l).length`, `(lead l).val` and `deg l` in `rtl`, `rld`, `rdg`; memory is unchanged, and so
is every register outside the bank other than `rtl`, `rld`, `rdg`. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 11 ≤ n) {rpa rla rtl rld rdg : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrtl : ∀ i, natBank h i ≠ rtl)
    (hrld : ∀ i, natBank h i ≠ rld) (h12 : rtl ≠ rld) (h13 : rtl ≠ rdg) (h23 : rld ≠ rdg)
    (hp : p < radix w) (x : Data n) {l : List (ZMod p)} {f : ℕ}
    (hl : ResView x.mem (x.regs rpa) l f) (hla : x.regs rla = l.length) (hfit : Fits w f) :
    ∃ y, ExecWithin w (call h rpa rla rtl rld rdg) x y (time l.length + 5) ∧
      y.regs rtl = (trim l).length ∧ y.regs rld = (lead l).val ∧ y.regs rdg = deg l ∧
      y.mem = x.mem ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rtl → j ≠ rld → j ≠ rdg → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (TrimRes.exec hp (x₁.comap (natBank h)) (l := l) (f := f)
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₁]; exact hl) e₂ hfit)
    renamed (natBank_injective h) with y ⟨⟨htl, hld, hdg, hmem, -, -⟩, hout⟩
  wram_exec [htl, hld, hdg]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hmem, em₁],
    fun j hj h1 h2 h3 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end TrimRes

namespace InvRes

/-- Call `InvRes.program` in the bank `0, …, 7` of a file of `n ≥ 8` registers: copy the
arguments from `rc`, `rp`, run, copy the result to `rri`. -/
def call {n : ℕ} (h : 8 ≤ n) (rc rp rri : Fin n) : Code .standard n :=
  let g := natBank h
  let bc := g cc; let bp := g pp; let bri := g ri
  ram[ bc ← rc; bp ← rp; ⟪program.rename g⟫; rri ← bri ]

/-- **Calling the inverse.** `InvRes.exec` through `call`: `(c⁻¹).val` in `rri`; memory is
unchanged, and so is every register outside the bank other than `rri`. -/
theorem call_exec {n w p : ℕ} [Fact p.Prime] (h : 8 ≤ n) {rc rp rri : Fin n}
    (hrp : ∀ i, natBank h i ≠ rp)
    (hp : p < radix w) (x : Data n) {c : ZMod p} (hc : x.regs rc = c.val) (hpr : x.regs rp = p) :
    ∃ y, ExecWithin w (call h rc rp rri) x y (time p + 3) ∧ y.regs rri = (c⁻¹).val ∧
      y.mem = x.mem ∧ ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rri → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h cc) = c.val := by subst hx₁; wram_simp [hc]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpr]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (InvRes.exec hp (x₁.comap (natBank h)) e₁ e₂)
    renamed (natBank_injective h) with y ⟨⟨hri, hmem, -, -⟩, hout⟩
  wram_exec [hri]
  refine ⟨by wram_simp, by wram_simp [hmem, em₁], fun j hj h1 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end InvRes

/-! ### Level-F facts for the product -/

namespace PolyW

variable {R : Type*} [CommSemiring R]

/-- Addition of coefficient lists is commutative. -/
theorem add_comm_list (a b : List R) : add a b = add b a := by
  apply list_ext_getD
  · rw [length_add, length_add, max_comm]
  · intro i _
    rw [getD_add, getD_add, add_comm]

/-- `axpyL X c b 0 = add X (smul c b)`. -/
theorem axpyL_zero (a : List R) (c : R) (b : List R) : axpyL a c b 0 = add a (smul c b) := by
  rw [axpyL, shift, List.replicate_zero, List.nil_append]

/-- **One step of the product**: `mul (x :: l) b = axpyL (axpyL [] 1 (mul l b) 1) x b 0`. -/
theorem mul_cons_eq_axpyL (x : R) (l b : List R) :
    mul (x :: l) b = axpyL (axpyL [] 1 (mul l b) 1) x b 0 := by
  rw [mul, axpyL_zero, ← shift_eq_axpyL, add_comm_list]
  rfl

/-- The product of a suffix, one entry further. -/
theorem mul_drop_eq_axpyL (a b : List R) {i : ℕ} (hi : i < a.length) :
    mul (a.drop i) b = axpyL (axpyL [] 1 (mul (a.drop (i + 1)) b) 1) (a.getD i 0) b 0 := by
  rw [List.drop_eq_getElem_cons hi, mul_cons_eq_axpyL, List.getD_eq_getElem _ _ hi]

end PolyW

/-! ### The product of residue lists -/

namespace MulRes

/-- Input: the list `a` (a view; preserved). -/
abbrev pa : Fin 35 := 18
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 35 := 19
/-- Input: the list `b` (a view; preserved). -/
abbrev pb : Fin 35 := 20
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 35 := 21
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 35 := 22
/-- The frontier. -/
abbrev frontier : Fin 35 := 23
/-- Output: the address of the product. -/
abbrev res : Fin 35 := 24
/-- Constant one. -/
abbrev one : Fin 35 := 25
/-- Constant zero. -/
abbrev zero : Fin 35 := 26
/-- The loop counter `t`. -/
abbrev tt : Fin 35 := 27
/-- The index `i = |a| − 1 − t`. -/
abbrev ii : Fin 35 := 28
/-- The entry `a_i`. -/
abbrev cv : Fin 35 := 29
/-- The partial product `mul (a.drop (i + 1)) b`. -/
abbrev pP : Fin 35 := 30
/-- Its length. -/
abbrev lP : Fin 35 := 31
/-- The shifted partial product. -/
abbrev pS : Fin 35 := 32
/-- Its length. -/
abbrev lS : Fin 35 := 33
/-- Address scratch. -/
abbrev addr : Fin 35 := 34

/-- The bank of `AxpyRes`. -/
theorem h18 : 18 ≤ 35 := by norm_num

/-- One entry of `a`, from the last to the first: `S = 0 :: P`, then `P = S + a_i b`. -/
def step : Code .standard 35 := ram[
  ii ← la - tt; ii ← ii - one;
  addr ← pa + ii; addr ← addr + one; cv ← *addr;
  ⟪AxpyRes.call h18 pP zero pP lP one one pp frontier pS⟫;
  lS ← *pS;
  ⟪AxpyRes.call h18 pS lS pb lb cv zero pp frontier pP⟫;
  lP ← *pP;
  tt ← tt + one ]

/-- **The product** `mul a b` of residue lists: the empty list at the frontier, then one `step`
per entry of `a`, from the last to the first. -/
def program : Code .standard 35 := ram[
  one ← #1; zero ← #0; pP ← frontier; *pP ← zero; frontier ← frontier + one; lP ← #0; tt ← #0;
  while tt < la do [ ⟪step⟫ ];
  res ← pP ]

/-- The instruction bound of one step. -/
def stepTime (La Lb : ℕ) : ℕ := 58 * (La + Lb) + 112

/-- The cells allocated by one step. -/
def stepAlloc (La Lb : ℕ) : ℕ := 2 * (La + Lb) + 3

/-- The instruction bound: `|a|` steps. -/
def time (La Lb : ℕ) : ℕ := La * (stepTime La Lb + 2) + 10

/-- The cells allocated: the empty list and `|a|` steps. -/
def alloc (La Lb : ℕ) : ℕ := 1 + La * stepAlloc La Lb

/-- A register of the program outside the bank of `AxpyRes`. -/
theorem nb (j : Fin 35) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 hj i

/-- The loop invariant after `t` steps. -/
def Inv {p : ℕ} (A La B Lb P f E : ℕ) (M : ℕ → ℕ) (a b : List (ZMod p)) (t : ℕ)
    (y : Data 35) : Prop :=
  y.regs pa = A ∧ y.regs la = La ∧ y.regs pb = B ∧ y.regs lb = Lb ∧ y.regs pp = P ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs lP = (mul (a.drop (La - t)) b).length ∧
    ResListAt y.mem (y.regs pP) (mul (a.drop (La - t)) b) (y.regs frontier) ∧
    f ≤ y.regs pP ∧ y.regs frontier ≤ f + 1 + t * E ∧
    ∀ q < f, y.mem q = M q

/-- The length of a partial product. -/
theorem length_mul_drop_le {p : ℕ} (a b : List (ZMod p)) (j : ℕ) :
    (mul (a.drop j) b).length ≤ a.length - j + b.length := by
  have := length_mul_le (a.drop j) b
  rw [List.length_drop] at this
  exact this

/-- **One step** keeps the invariant. -/
theorem step_exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) {a b : List (ZMod p)}
    {A B f : ℕ} {M : ℕ → ℕ} (ha : ResView M A a f) (hb : ResView M B b f)
    (hfit : Fits w (f + alloc a.length b.length)) (y : Data 35)
    (hy : Inv A a.length B b.length p f (stepAlloc a.length b.length) M a b (y.regs tt) y)
    (hn : y.regs tt < a.length) :
    ∃ z, ExecWithin w step y z (stepTime a.length b.length) ∧
      Inv A a.length B b.length p f (stepAlloc a.length b.length) M a b (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpa, hla, hpb, hlb, hpp, hone, hzero, hlP, hP, hfP, hFr, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hn hlP hP hFr ⊢
  obtain ⟨Pt, hPt⟩ : ∃ P, y.regs pP = P := ⟨_, rfl⟩
  obtain ⟨Ft, hFt⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hPt, hFt] at hP
  rw [hFt] at hFr
  rw [hPt] at hfP
  set La := a.length with hLa
  set Lb := b.length with hLb
  set E := stepAlloc La Lb with hE
  set Pl := mul (a.drop (La - t)) b with hPl
  set Pn := mul (a.drop (La - t - 1)) b with hPn
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := ha.1
  have hBf := hb.1
  have hPlen : Pl.length ≤ t + Lb := by
    have := length_mul_drop_le a b (La - t)
    rw [← hLa, ← hLb, ← hPl] at this
    omega
  have hPnlen : Pn.length ≤ t + 1 + Lb := by
    have := length_mul_drop_le a b (La - t - 1)
    rw [← hLa, ← hLb, ← hPn] at this
    omega
  have hPtF : Pt + Pl.length < Ft := hP.1
  have hstepE : (t + 1) * E = t * E + E := by ring
  have htE : (t + 1) * E ≤ La * E := Nat.mul_le_mul_right E hn
  have hEv : E = 2 * (La + Lb) + 3 := rfl
  have hallocv : alloc La Lb = 1 + La * E := rfl
  have hread : y.mem (A + (La - t - 1) + 1) = (a.getD (La - t - 1) 0).val := by
    rw [hM _ (by omega), show A + (La - t - 1) + 1 = A + 1 + (La - t - 1) by omega,
      ha.2 _ (by omega)]
  have hval1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
  have hfA : Fits w (A + (La - t - 1) + 1) := hfit.of_le (by omega)
  have hfn : Fits w (t + 1) := hfit.of_le (by omega)
  unfold step
  wram_exec [hla, htv, hone, hpa, hread]
  refine WP.name fun y₁ hy₁ => ?_
  have k₁ : y₁.regs pP = Pt ∧ y₁.regs zero = 0 ∧ y₁.regs lP = Pl.length ∧ y₁.regs one = 1 ∧
      y₁.regs pp = p ∧ y₁.regs frontier = Ft ∧ y₁.mem = y.mem ∧
      y₁.regs cv = (a.getD (La - t - 1) 0).val := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPt, hzero, hlP, hone, hpp, hFt, hread]
  obtain ⟨k₁P, k₁z, k₁lP, k₁one, k₁pp, k₁F, k₁m, k₁cv⟩ := k₁
  have hSlen : (PolyW.axpyL ([] : List (ZMod p)) 1 Pl 1).length = Pl.length + 1 := by
    rw [PolyW.length_axpyL]
    simp
    omega
  wram_call (AxpyRes.call_exec h18 (nb zero) (nb pP) (nb lP) (nb one) (nb one) (nb pp)
    (nb frontier) (nb pS) (by decide) hp y₁ (a := ([] : List (ZMod p))) (b := Pl) (c := 1)
    (k := 1) (f := Ft) k₁F k₁pp (by rw [k₁one, hval1]) k₁one
    (by rw [k₁P]; exact ⟨by simp; omega, by simp⟩)
    (by rw [k₁z]; rfl) (by rw [k₁P, k₁m]; exact hP.toView) k₁lP
    (hfit.of_le (by rw [hSlen]; omega)))
    with y₂ ⟨h₂S, h₂list, h₂F, h₂m, h₂r⟩
  rw [hSlen] at h₂list h₂F
  set S := PolyW.axpyL ([] : List (ZMod p)) 1 Pl 1 with hS
  have g₂ : ∀ j : Fin 35, 18 ≤ j.val → j ≠ pS → j ≠ frontier → y₂.regs j = y₁.regs j :=
    fun j hj h1 h2 => h₂r j (nb j hj) h1 h2
  have k₂ : y₂.regs pb = B ∧ y₂.regs lb = Lb ∧ y₂.regs cv = (a.getD (La - t - 1) 0).val ∧
      y₂.regs zero = 0 ∧ y₂.regs pp = p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide) (by decide)]
    · subst hy₁; wram_simp [hpb]
    · subst hy₁; wram_simp [hlb]
    · exact k₁cv
    · exact k₁z
    · exact k₁pp
  obtain ⟨k₂pb, k₂lb, k₂cv, k₂z, k₂pp⟩ := k₂
  have hlenS : y₂.mem Ft = S.length := by
    rw [h₂list.2.1, hSlen]
  have hFtf : f ≤ Ft := by omega
  have hm₂ : ∀ q < f, y₂.mem q = M q := fun q hq => by
    rw [h₂m q (by omega), k₁m, hM q hq]
  have hS₁ : S.length = Pl.length + 1 := hSlen
  wram_exec [h₂S, hlenS]
  refine WP.name fun y₃ hy₃ => ?_
  have k₃ : y₃.regs pS = Ft ∧ y₃.regs lS = S.length ∧ y₃.regs pb = B ∧ y₃.regs lb = Lb ∧
      y₃.regs cv = (a.getD (La - t - 1) 0).val ∧ y₃.regs zero = 0 ∧ y₃.regs pp = p ∧
      y₃.regs frontier = Ft + (Pl.length + 1) + 1 ∧ y₃.mem = y₂.mem := by
    subst hy₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [h₂S, hlenS, k₂pb, k₂lb, k₂cv, k₂z, k₂pp, h₂F]
  obtain ⟨k₃S, k₃lS, k₃pb, k₃lb, k₃cv, k₃z, k₃pp, k₃F, k₃m⟩ := k₃
  set Pn' := PolyW.axpyL S (a.getD (La - t - 1) 0) b 0 with hPn'
  have hPn'eq : Pn' = Pn := by
    rw [hPn', hS, hPl, hPn, PolyW.mul_drop_eq_axpyL a b (by omega : La - t - 1 < a.length),
      show La - t - 1 + 1 = La - t by omega]
  have hPn'len : Pn'.length = Pn.length := by rw [hPn'eq]
  wram_call (AxpyRes.call_exec h18 (nb lS) (nb pb) (nb lb) (nb cv) (nb zero) (nb pp)
    (nb frontier) (nb pP) (by decide) hp y₃ (a := S) (b := b)
    (c := a.getD (La - t - 1) 0) (k := 0) (f := Ft + (Pl.length + 1) + 1) k₃F k₃pp k₃cv k₃z
    (by rw [k₃S, k₃m]; exact h₂list.toView) k₃lS
    (by rw [k₃pb, k₃m]; exact (hb.mono_mem fun q hq => hm₂ q hq).mono (by omega)) k₃lb
    (hfit.of_le (by rw [hPn'len]; omega)))
    with y₄ ⟨h₄P, h₄list, h₄F, h₄m, h₄r⟩
  rw [← hPn', hPn'eq] at h₄list h₄F
  have g₄ : ∀ j : Fin 35, 18 ≤ j.val → j ≠ pP → j ≠ frontier → y₄.regs j = y₃.regs j :=
    fun j hj h1 h2 => h₄r j (nb j hj) h1 h2
  have hthru : ∀ j : Fin 35, 18 ≤ j.val → j ≠ pP → j ≠ frontier → j ≠ pS → j ≠ lS →
      j ≠ ii → j ≠ addr → j ≠ cv → y₄.regs j = y.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇
    rw [g₄ j hj b₁ b₂]
    subst hy₃
    wram_simp
    rw [g₂ j hj b₃ b₂]
    subst hy₁
    wram_simp
  have hlenP : y₄.mem (Ft + (Pl.length + 1) + 1) = Pn.length := h₄list.2.1
  have hfn' : Fits w (t + 1) := hfn
  have r₁ : y₄.regs tt = t := by
    rw [hthru tt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), htv]
  have r₂ : y₄.regs pa = A := by
    rw [hthru pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpa]
  have r₃ : y₄.regs la = La := by
    rw [hthru la (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hla]
  have r₄ : y₄.regs pb = B := by
    rw [hthru pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpb]
  have r₅ : y₄.regs lb = Lb := by
    rw [hthru lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hlb]
  have r₆ : y₄.regs pp = p := by
    rw [hthru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpp]
  have r₇ : y₄.regs one = 1 := by
    rw [hthru one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hone]
  have r₈ : y₄.regs zero = 0 := by
    rw [hthru zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hzero]
  wram_exec [h₄P, hlenP, r₁, r₇]
  refine ⟨?_, ?_, by wram_simp [r₁]⟩
  · rw [hS₁, hPn'len]
    unfold AxpyRes.time stepTime
    omega
  unfold Inv
  have e₁ : La - (t + 1) = La - t - 1 := by omega
  wram_simp [r₂, r₃, r₄, r₅, r₆, r₇, r₈, h₄P, h₄F, e₁, hlenP]
  refine ⟨rfl, h₄list, by omega, by omega, fun q hq => ?_⟩
  rw [h₄m q (by omega), k₃m, hm₂ q hq]

/-- **The product of residue lists.** For views of residue lists `a` at `pa` and `b` at `pb`
below the frontier `f`, with their lengths in `la` and `lb`, and the modulus `1 < p < radix w`
in `pp`, the program writes `mul a b` at an address `≥ f` left in `res`, below the new frontier,
within `time |a| |b| = |a| (58 (|a| + |b|) + 114) + 10` instructions and
`alloc |a| |b| = 1 + |a| (2 (|a| + |b|) + 3)` cells. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 35)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ResView x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : ResView x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length) ∧ f ≤ y.regs res ∧
      ResListAt y.mem (y.regs res) (mul a b) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.length b.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pp = p := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := ha.1
  have hfit1 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A a.length B b.length p f (stepAlloc a.length b.length) x.mem a b
      (x₀.regs tt) x₀ := by
    subst hx₀
    unfold Inv
    have hnil : mul (List.drop a.length a) b = [] := by rw [List.drop_length]; rfl
    wram_simp [hA, hla, hB, hlb, hpp, hf, hnil]
    refine ⟨rfl, ⟨by simp, by simp, fun i hi => by simp at hi⟩, le_rfl, by omega, fun q hq => ?_⟩
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega)]
  have hi₀ : x₀.regs tt = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := la) (N := a.length)
    (T := stepTime a.length b.length) (body := step)
    (fun t y => Inv A a.length B b.length p f (stepAlloc a.length b.length) x.mem a b t y)
    (fun y hy => hy.2.1) (fun y hy hn => step_exec hp hp1 ha hb hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hpb', hlb', hpp', -, -, -, hP', hfP', hF', hM'⟩ := hyI
  rw [Nat.sub_self, List.drop_zero] at hP'
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hfP', by wram_simp; exact hP',
    by wram_simp; unfold alloc; omega, fun q hq => by wram_simp [hM' q hq], by wram_simp [hpa'],
    by wram_simp [hla'], by wram_simp [hpb'], by wram_simp [hlb'], by wram_simp [hpp']⟩

/-- Call `MulRes.program` in the bank `0, …, 34` of a file of `n ≥ 35` registers. -/
def call {n : ℕ} (h : 35 ≤ n) (rpa rla rpb rlb rp rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bp := g pp
  let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the product.** `MulRes.exec` through `call`, for caller registers outside the bank:
the address of `mul a b` in `rres` (at least `f`), the new frontier in `rfr`; every register
outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 35 ≤ n) {rpa rla rpb rlb rp rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ResView x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : ResView x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rp rfr rres) x y (time a.length b.length + 8) ∧
      f ≤ y.regs rres ∧ ResListAt y.mem (y.regs rres) (mul a b) (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc a.length b.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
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
  wram_call (MulRes.exec hp hp1 (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₃]; exact ha) e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₅]; exact hb) e₆ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hlist, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end MulRes

end ShortestVectorLIP.WordRAM
