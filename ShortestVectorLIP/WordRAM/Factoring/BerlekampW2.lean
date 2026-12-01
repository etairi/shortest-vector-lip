import ShortestVectorLIP.WordRAM.Factoring.BerlekampW1
import ShortestVectorLIP.WordRAM.Factoring.PolyW2

/-!
# Berlekamp's algorithm on the word RAM, II: calling `φ_j`, the unit vectors

This file continues `BerlekampW1.lean` (Berlekamp's algorithm `berlekamp p f` of
`Factoring/Berlekamp.lean`, the second step of the factoring algorithm (3.5) of [LLL82, §3]).

* `BerlekampPhiW.call`: the functional `φ_j` of `BerlekampW1.lean` called from a larger register
  file (bank `0, …, 15`), in the calling convention of `PolyW2.lean`.
* `BerlekampUnitVecsW.program`: the unit vectors `berlekampUnitVecs n = [X^0, …, X^{n−1}]` as a
  list of residue lists (`ResListListAt`) at the frontier: the table of `n` pointers, a cell
  holding the list `[1]`, then `X^i = axpyL [] 1 [1] i` for `i < n` (`AxpyRes.call`), within
  `time n = n (29 n + 29) + 11` instructions and `alloc n = n + 2 + n (n + 1)` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

/-! ### Calling the functional `φ_j` -/

namespace BerlekampPhiW

/-- Call `BerlekampPhiW.program` in the bank `0, …, 15` of a file of `n ≥ 16` registers: copy the
arguments from `rq, rj, rc, rlc, rp`, run, copy the result to `rout`. -/
def call {n : ℕ} (h : 16 ≤ n) (rq rj rc rlc rp rout : Fin n) : Code .standard n :=
  let g := natBank h
  let bq := g pq; let bj := g jj; let bc := g pc; let blc := g lc; let bp := g pp
  let bout := g out
  ram[ bq ← rq; bj ← rj; bc ← rc; blc ← rlc; bp ← rp; ⟪program.rename g⟫; rout ← bout ]

/-- **Calling the functional.** `BerlekampPhiW.exec` through `call`, for caller registers outside
the bank: `(berlekampPhi Q j c).val` in `rout`; memory is unchanged, and so is every register
outside the bank other than `rout`. -/
theorem call_exec {n w p : ℕ} [Fact p.Prime] (h : 16 ≤ n) {rq rj rc rlc rp rout : Fin n}
    (hrj : ∀ i, natBank h i ≠ rj) (hrc : ∀ i, natBank h i ≠ rc)
    (hrlc : ∀ i, natBank h i ≠ rlc) (hrp : ∀ i, natBank h i ≠ rp)
    (hp : p < radix w) (x : Data n) {Q : List (List (ZMod p))} {c : List (ZMod p)} {j f : ℕ}
    (hQ : ResListListAt x.mem (x.regs rq) Q f) (hj : x.regs rj = j)
    (hc : ResView x.mem (x.regs rc) c f) (hlc : x.regs rlc = c.length) (hpp : x.regs rp = p)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w (call h rq rj rc rlc rp rout) x y (time Q.length + 6) ∧
      y.regs rout = (berlekampPhi Q j c).val ∧ y.mem = x.mem ∧
      ∀ i, (∀ k, natBank h k ≠ i) → i ≠ rout → y.regs i = x.regs i := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pq) = x.regs rq := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h jj) = j := by subst hx₁; wram_simp [hj]
  have e₃ : x₁.regs (natBank h pc) = x.regs rc := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h lc) = c.length := by subst hx₁; wram_simp [hlc]
  have e₅ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have ex : ∀ i, (∀ k, natBank h k ≠ i) → x₁.regs i = x.regs i := by
    intro i hi; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (Q := Q) (c := c) (j := j) (f := f)
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pq)) Q f; rw [em₁, e₁]; exact hQ) e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pc)) c f; rw [em₁, e₃]; exact hc) e₄ e₅ hfit)
    renamed (natBank_injective h) with y ⟨⟨hout, hmem, -, -, -, -, -⟩, hframe⟩
  wram_exec [hout]
  refine ⟨by wram_simp, by wram_simp [hmem, em₁], fun i hi h1 => ?_⟩
  wram_simp
  rw [hframe i hi, ex i hi]

end BerlekampPhiW

/-! ### The unit vectors -/

namespace BerlekampUnitVecsW

/-- Input: the number `n` of unit vectors (preserved). -/
abbrev nn : Fin 28 := 18
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 28 := 19
/-- The frontier. -/
abbrev frontier : Fin 28 := 20
/-- Output: the address of the table. -/
abbrev res : Fin 28 := 21
/-- Constant one. -/
abbrev one : Fin 28 := 22
/-- Constant zero. -/
abbrev zero : Fin 28 := 23
/-- The loop index `i`. -/
abbrev ii : Fin 28 := 24
/-- Address scratch. -/
abbrev addr : Fin 28 := 25
/-- The base of the view of the list `[1]`. -/
abbrev pone : Fin 28 := 26
/-- The address of the new unit vector. -/
abbrev ptr : Fin 28 := 27

/-- The bank of `AxpyRes`. -/
theorem h18 : 18 ≤ 28 := by norm_num

/-- A register of the program outside the bank of `AxpyRes`. -/
theorem nb (j : Fin 28) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 hj i

/-- The pointer of the new unit vector into the table, and the next index. -/
def store : Code .standard 28 := ram[
  addr ← res + ii; addr ← addr + one; *addr ← ptr; ii ← ii + one ]

/-- One unit vector: `X^i = axpyL [] 1 [1] i` at the frontier, and its pointer in the table. -/
def body : Code .standard 28 := ram[
  ⟪AxpyRes.call h18 res zero pone one one ii pp frontier ptr⟫; ⟪store⟫ ]

/-- **The unit vectors** `1, X, …, X^{n−1}`: the table at the frontier (length cell and `n`
pointer cells), the cell holding `[1]`, then one `body` per unit vector. -/
def program : Code .standard 28 := ram[
  one ← #1; zero ← #0;
  res ← frontier; *res ← nn;
  pone ← res + nn; addr ← pone + one; *addr ← one;
  frontier ← addr + one;
  ii ← #0;
  while ii < nn do [ ⟪body⟫ ] ]

/-- The instruction bound for `n` unit vectors. -/
def time (n : ℕ) : ℕ := n * (29 * n + 29) + 11

/-- The cells allocated for `n` unit vectors: the table, the list `[1]` and the vectors. -/
def alloc (n : ℕ) : ℕ := n + 2 + n * (n + 1)

/-- The loop invariant after `k` unit vectors. -/
def Inv {p : ℕ} [Fact p.Prime] (n R : ℕ) (M₀ : ℕ → ℕ) (k : ℕ) (y : Data 28) : Prop :=
  y.regs nn = n ∧ y.regs pp = p ∧ y.regs res = R ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs pone = R + n ∧ R + n + 2 ≤ y.regs frontier ∧
    y.regs frontier ≤ R + n + 2 + k * (n + 1) ∧
    (∀ a < R, y.mem a = M₀ a) ∧ y.mem R = n ∧ y.mem (R + n + 1) = 1 ∧
    BerlekampW.TablePrefix y.mem R n (berlekampUnitVecs n : List (List (ZMod p))) k
      (y.regs frontier)

/-- **Storing a pointer** `P` into the table cell `R + 1 + k`. -/
theorem store_exec {w : ℕ} (y : Data 28) {R k P : ℕ} (hres : y.regs res = R)
    (hii : y.regs ii = k) (hone : y.regs one = 1) (hptr : y.regs ptr = P)
    (hfit : Fits w (R + k + 1)) :
    ∃ z, ExecWithin w store y z 4 ∧ z.regs ii = k + 1 ∧
      z.mem = Function.update y.mem (R + 1 + k) P ∧
      ∀ r : Fin 28, r ≠ addr → r ≠ ii → z.regs r = y.regs r := by
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold store
  wram_exec [hres, hii, hone, hptr]
  refine ⟨by wram_simp, ?_, fun r h1 h2 => by wram_simp⟩
  wram_simp
  rw [show R + k + 1 = R + 1 + k by omega]

/-- **One unit vector** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {n R : ℕ} {M₀ : ℕ → ℕ}
    (hfit : Fits w (R + alloc n)) (y : Data 28) (hy : Inv (p := p) n R M₀ (y.regs ii) y)
    (hk : y.regs ii < n) :
    ∃ z, ExecWithin w body y z (29 * n + 27) ∧ Inv (p := p) n R M₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨hnn, hpp, hres, hone, hzero, hpone, hF1, hF2, hM, hlen, h1cell, hT⟩ := hy
  obtain ⟨k, hkv⟩ : ∃ k, y.regs ii = k := ⟨_, rfl⟩
  rw [hkv] at hk hF2 hT ⊢
  obtain ⟨Fk, hFk⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFk] at hF1 hF2 hT
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hax : PolyW.axpyL ([] : List (ZMod p)) 1 [1] k = shift k [1] :=
    (PolyW.shift_eq_axpyL k [1]).symm
  have hlenax : (PolyW.axpyL ([] : List (ZMod p)) 1 [1] k).length = k + 1 := by
    rw [hax, length_shift]
    rfl
  have hkn : (k + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hk
  have hstep : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := by ring
  have hallocv : alloc n = n + 2 + n * (n + 1) := rfl
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (AxpyRes.call_exec h18 (nb zero) (nb pone) (nb one) (nb one) (nb ii) (nb pp)
    (nb frontier) (nb ptr) (by decide) hp y (a := ([] : List (ZMod p))) (b := [1]) (c := 1)
    (k := k) (f := Fk) hFk hpp (by rw [hone, hval1]) hkv
    (by rw [hres]; exact BerlekampW.resView_nil (by omega)) (by rw [hzero]; rfl)
    (by
      rw [hpone]
      refine ⟨by simp only [List.length_singleton]; omega, fun i hi => ?_⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      rw [Nat.add_zero, h1cell]
      simp [hval1])
    (by rw [hone]; rfl) (hfit.of_le (by rw [hlenax]; omega)))
    with y₁ ⟨h₁ptr, h₁list, h₁F, h₁m, h₁r⟩
  rw [hlenax] at h₁list h₁F
  have g₁ : ∀ j : Fin 28, 18 ≤ j.val → j ≠ ptr → j ≠ frontier → y₁.regs j = y.regs j :=
    fun j hj h1 h2 => h₁r j (nb j hj) h1 h2
  have k₁ : y₁.regs res = R ∧ y₁.regs ii = k ∧ y₁.regs one = 1 ∧ y₁.regs nn = n ∧
      y₁.regs pp = p ∧ y₁.regs zero = 0 ∧ y₁.regs pone = R + n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide) (by decide) (by decide)]
    exacts [hres, hkv, hone, hnn, hpp, hzero, hpone]
  obtain ⟨k₁res, k₁ii, k₁one, k₁nn, k₁pp, k₁zero, k₁pone⟩ := k₁
  wram_call (store_exec y₁ k₁res k₁ii k₁one h₁ptr (hfit.of_le (by omega)))
    with z ⟨hzii, hzm, hzr⟩
  have hU : (berlekampUnitVecs n : List (List (ZMod p))).getD k [] =
      PolyW.axpyL ([] : List (ZMod p)) 1 [1] k := by
    rw [BerlekampW.unitVecs_getD hk, hax]
  have hT₁ : BerlekampW.TablePrefix y₁.mem R n (berlekampUnitVecs n : List (List (ZMod p))) k
      (Fk + (k + 1) + 1) :=
    (hT.mono_mem fun a ha => h₁m a ha).mono (by omega)
  have hpush := hT₁.push (P := Fk) (by rw [BerlekampW.length_unitVecs]; exact hk) hk
    (Or.inr (by omega)) (by rw [hU]; exact h₁list)
  rw [← hzm] at hpush
  have z₁ : ∀ r : Fin 28, 18 ≤ r.val → r ≠ addr → r ≠ ii → r ≠ ptr → r ≠ frontier →
      z.regs r = y.regs r := fun r hr h1 h2 h3 h4 => by rw [hzr r h1 h2, g₁ r hr h3 h4]
  have hzF : z.regs frontier = Fk + (k + 1) + 1 := by rw [hzr _ (by decide) (by decide), h₁F]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩, hzii⟩
  · rw [hlenax]
    unfold AxpyRes.time
    omega
  · rw [z₁ nn (by decide) (by decide) (by decide) (by decide) (by decide), hnn]
  · rw [z₁ pp (by decide) (by decide) (by decide) (by decide) (by decide), hpp]
  · rw [z₁ res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  · rw [z₁ one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  · rw [z₁ zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  · rw [z₁ pone (by decide) (by decide) (by decide) (by decide) (by decide), hpone]
  · rw [hzF]
    omega
  · rw [hzF]
    omega
  · rw [hzm, Function.update_of_ne (by omega), h₁m a (by omega), hM a ha]
  · rw [hzm, Function.update_of_ne (by omega), h₁m R (by omega), hlen]
  · rw [hzm, Function.update_of_ne (by omega), h₁m _ (by omega), h1cell]
  · rw [hzF]
    exact hpush

/-- **The unit vectors on the word RAM.** For `n` in `nn`, a prime `p < radix w` in `pp` and the
frontier `f`, the program writes the list of residue lists `berlekampUnitVecs n = [1, X, …,
X^{n−1}]` at `f` (a `ResListListAt`), leaves `f` in `res` and moves the frontier by at most
`alloc n = n + 2 + n (n + 1)`, within `time n = n (29 n + 29) + 11` instructions. Memory below
`f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 28) {n f : ℕ}
    (hf : x.regs frontier = f) (hn : x.regs nn = n) (hpp : x.regs pp = p)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      ResListListAt y.mem f (berlekampUnitVecs n : List (List (ZMod p))) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs nn = n ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hallocv : alloc n = n + 2 + n * (n + 1) := rfl
  have hf2 : Fits w (f + n + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun x₀ hx₀ => ?_
  have e₁ : x₀.regs nn = n := by subst hx₀; wram_simp [hn]
  have e₂ : x₀.regs pp = p := by subst hx₀; wram_simp [hpp]
  have e₃ : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have e₄ : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e₅ : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have e₆ : x₀.regs pone = f + n := by subst hx₀; wram_simp [hf, hn]
  have e₇ : x₀.regs frontier = f + n + 1 + 1 := by subst hx₀; wram_simp [hf, hn]
  have em : x₀.mem = Function.update (Function.update x.mem f n) (f + n + 1) 1 := by
    subst hx₀
    simp only [Data.write_mem, Data.set_mem]
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI : Inv (p := p) n f x.mem (x₀.regs ii) x₀ := by
    rw [hi₀]
    refine ⟨e₁, e₂, e₃, e₄, e₅, e₆, by rw [e₇], by rw [e₇]; omega, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [em, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [em, Function.update_of_ne (by omega), Function.update_self]
    · rw [em, Function.update_self]
    · rw [e₇]
      exact BerlekampW.TablePrefix.empty _ (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := 29 * n + 27) (body := body) (fun k y => Inv (p := p) n f x.mem k y)
    (fun y hy => hy.1) (fun y hy hk => body_step hp (hfit.of_le le_rfl) y hy hk) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hnn', hpp', hres', -, -, -, hF1', hF2', hM', hlen', -, hT'⟩ := hyI
  have ht : n * (29 * n + 27 + 2) = n * (29 * n + 29) := by ring
  refine ⟨by unfold time; omega, hres', ?_, by omega, by omega, hM', hnn', hpp'⟩
  have hL : (berlekampUnitVecs n : List (List (ZMod p))).length = n :=
    BerlekampW.length_unitVecs n
  have hT'' : BerlekampW.TablePrefix y.mem f n (berlekampUnitVecs n : List (List (ZMod p)))
      (berlekampUnitVecs n : List (List (ZMod p))).length (y.regs frontier) := by
    rw [hL]
    exact hT'
  exact hT''.toResListListAt (by rw [hlen', hL])

/-- Call `BerlekampUnitVecsW.program` in the bank `0, …, 27` of a file of `m ≥ 28` registers:
copy the arguments from `rn, rp, rfr`, run, copy the table address to `rres` and the new frontier
to `rfr`. -/
def call {m : ℕ} (h : 28 ≤ m) (rn rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bn := g nn; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bn ← rn; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the unit vectors.** `BerlekampUnitVecsW.exec` through `call`, for caller registers
outside the bank: the table of `berlekampUnitVecs n` at the frontier `f`, its address in `rres`,
the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 28 ≤ m) {rn rp rfr rres : Fin m}
    (hrp : ∀ i, natBank h i ≠ rp) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {n f : ℕ} (hf : x.regs rfr = f) (hn : x.regs rn = n)
    (hpp : x.regs rp = p) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (call h rn rp rfr rres) x y (time n + 5) ∧ y.regs rres = f ∧
      ResListListAt y.mem f (berlekampUnitVecs n : List (List (ZMod p))) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h nn) = n := by subst hx₁; wram_simp [hn]
  have e₃ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (n := n) (f := f) e₁ e₂ e₃ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hF1, hF2, hmem, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; exact hlist, by wram_simp; exact hF1,
    by wram_simp; exact hF2, fun a ha => by wram_simp; rw [hmem a ha, em₁],
    fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampUnitVecsW

end ShortestVectorLIP.WordRAM
