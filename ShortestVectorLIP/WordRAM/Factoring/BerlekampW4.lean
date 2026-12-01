import ShortestVectorLIP.WordRAM.Factoring.BerlekampW3

/-!
# Berlekamp's algorithm on the word RAM, IV: the kernel of `Q − I`

This file continues `BerlekampW3.lean` with the kernel computation of Berlekamp's algorithm
([LLL82, §3], `Factoring/Berlekamp.lean`, [vzGG, Algorithm 14.31, step 3]) from the rows `Q`:
`berlekampKernelLoop (berlekampPhi Q) |Q| (berlekampUnitVecs |Q|)`, the unit vectors
`1, X, …, X^{|Q|−1}` (`BerlekampUnitVecsW.call`) followed by the `|Q|` elimination steps against
the functionals `φ_0, …, φ_{|Q|−1}` (`BerlekampKerStepW.call`). For the Petr–Berlekamp rows
`Q = berlekampRows p F` (`|Q| = deg F`) this is `berlekampKernel p F` (`kernelOfRows_rows`).

Every vector has at most `n = |Q|` coefficients and there are at most `n` of them
(`length_berlekampKernelLoop_le`), so each step costs at most `BerlekampKerStepW.time n n n p`
instructions and `BerlekampKerStepW.alloc n n` cells; the kernel costs
`time n p = n (BerlekampKerStepW.time n n n p + 10) + BerlekampUnitVecsW.time n + 11` instructions
and `alloc n = BerlekampUnitVecsW.alloc n + n · BerlekampKerStepW.alloc n n` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

/-- The kernel computation from the rows `Q`: the elimination loop over the `|Q|` functionals
`berlekampPhi Q j`, from the unit vectors. -/
def kernelOfRows {p : ℕ} [Fact p.Prime] (Q : List (List (ZMod p))) : List (List (ZMod p)) :=
  berlekampKernelLoop (berlekampPhi Q) Q.length (berlekampUnitVecs Q.length)

/-- For the Petr–Berlekamp rows, the kernel computation is `berlekampKernel`. -/
theorem kernelOfRows_rows {p : ℕ} [Fact p.Prime] (F : List (ZMod p)) :
    kernelOfRows (berlekampRows p F) = berlekampKernel p F := by
  rw [kernelOfRows, length_berlekampRows]
  rfl

/-- After `j` elimination steps from the unit vectors `1, …, X^{n−1}`: at most `n` vectors, each
with at most `n` coefficients. -/
theorem kernelLoop_unitVecs_length {p : ℕ} [Fact p.Prime] (Φ : ℕ → List (ZMod p) → ZMod p)
    (j n : ℕ) :
    (berlekampKernelLoop Φ j (berlekampUnitVecs n)).length ≤ n ∧
      ∀ c ∈ berlekampKernelLoop Φ j (berlekampUnitVecs n), c.length ≤ n := by
  obtain ⟨h1, h2⟩ := berlekampUnitVecs_length (K := ZMod p) n
  obtain ⟨h3, h4⟩ := length_berlekampKernelLoop_le Φ j (berlekampUnitVecs n)
  exact ⟨h3.trans h1.le, h4 n h2⟩

end BerlekampW

namespace BerlekampKernelW

/-- Input: the rows `Q` (preserved). -/
abbrev pq : Fin 47 := 39
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 47 := 40
/-- The frontier. -/
abbrev frontier : Fin 47 := 41
/-- Output: the address of the table of kernel vectors. -/
abbrev res : Fin 47 := 42
/-- The number `n = |Q|` of rows. -/
abbrev nq : Fin 47 := 43
/-- The loop index `j`. -/
abbrev jj : Fin 47 := 44
/-- Constant one. -/
abbrev one : Fin 47 := 45
/-- The current list of vectors. -/
abbrev pB : Fin 47 := 46

/-- The bank of `BerlekampKerStepW`. -/
theorem h39 : 39 ≤ 47 := by norm_num
/-- The bank of `BerlekampUnitVecsW`. -/
theorem h28 : 28 ≤ 47 := by norm_num

/-- A register outside the bank of `BerlekampKerStepW`. -/
theorem nb39 (j : Fin 47) (hj : 39 ≤ j.val := by decide) : ∀ i, natBank h39 i ≠ j :=
  fun i => natBank_ne h39 hj i

/-- A register outside the bank of `BerlekampUnitVecsW`. -/
theorem nb28 (j : Fin 47) (hj : 39 ≤ j.val := by decide) : ∀ i, natBank h28 i ≠ j :=
  fun i => natBank_ne h28 (by omega) i

/-- The next functional. -/
def incr : Code .standard 47 := ram[ jj ← jj + one ]

/-- One elimination step, against `φ_j`. -/
def body : Code .standard 47 := ram[
  ⟪BerlekampKerStepW.call h39 pq jj pB pp frontier pB⟫; ⟪incr⟫ ]

/-- **The kernel of `Q − I`** from the rows `Q`: the unit vectors, then `|Q|` elimination steps. -/
def program : Code .standard 47 := ram[
  one ← #1; nq ← *pq;
  ⟪BerlekampUnitVecsW.call h28 nq pp frontier pB⟫;
  jj ← #0;
  while jj < nq do [ ⟪body⟫ ];
  res ← pB ]

/-- The instruction bound of one step, for `n` rows and the prime `p`. -/
def stepTime (n p : ℕ) : ℕ := BerlekampKerStepW.time n n n p + 8

/-- The instruction bound for `n` rows and the prime `p`. -/
def time (n p : ℕ) : ℕ := n * (stepTime n p + 2) + BerlekampUnitVecsW.time n + 11

/-- The cells allocated for `n` rows. -/
def alloc (n : ℕ) : ℕ := BerlekampUnitVecsW.alloc n + n * BerlekampKerStepW.alloc n n

/-- **The next functional.** -/
theorem incr_exec {w : ℕ} (y : Data 47) {n : ℕ} (hjj : y.regs jj = n) (hone : y.regs one = 1)
    (hfit : Fits w (n + 1)) :
    ∃ z, ExecWithin w incr y z 1 ∧ z.regs jj = n + 1 ∧ z.mem = y.mem ∧
      ∀ r : Fin 47, r ≠ jj → z.regs r = y.regs r := by
  unfold incr
  wram_exec [hjj, hone]
  exact ⟨by wram_simp, by wram_simp, fun r h1 => by wram_simp⟩

/-- The loop invariant after `j` steps. -/
def Inv {p : ℕ} [Fact p.Prime] (A R : ℕ) (M₀ : ℕ → ℕ) (Q : List (List (ZMod p))) (j : ℕ)
    (y : Data 47) : Prop :=
  y.regs pq = A ∧ y.regs pp = p ∧ y.regs nq = Q.length ∧ y.regs one = 1 ∧
    R ≤ y.regs pB ∧ R ≤ y.regs frontier ∧
    y.regs frontier ≤ R + BerlekampUnitVecsW.alloc Q.length +
      j * BerlekampKerStepW.alloc Q.length Q.length ∧
    (∀ a < R, y.mem a = M₀ a) ∧
    ResListListAt y.mem (y.regs pB)
      (berlekampKernelLoop (berlekampPhi Q) j (berlekampUnitVecs Q.length)) (y.regs frontier)

/-- `BerlekampKerStepW.alloc` is monotone in the number of vectors. -/
theorem kerStep_alloc_mono {N N' L : ℕ} (h : N ≤ N') :
    BerlekampKerStepW.alloc N L ≤ BerlekampKerStepW.alloc N' L := by
  unfold BerlekampKerStepW.alloc
  have := Nat.mul_le_mul_right (L + 1) h
  omega

/-- `BerlekampKerStepW.time` is monotone in the number of vectors. -/
theorem kerStep_time_mono {Nq N N' L p : ℕ} (h : N ≤ N') :
    BerlekampKerStepW.time Nq N L p ≤ BerlekampKerStepW.time Nq N' L p := by
  unfold BerlekampKerStepW.time
  have := Nat.mul_le_mul_right (BerlekampKerStepW.bodyTime Nq L p + 2) h
  omega

/-- **One elimination step** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {A R : ℕ} {M₀ : ℕ → ℕ}
    {Q : List (List (ZMod p))} (hQ : ResListListAt M₀ A Q R)
    (hfit : Fits w (R + alloc Q.length)) (y : Data 47) (hy : Inv A R M₀ Q (y.regs jj) y)
    (hj : y.regs jj < Q.length) :
    ∃ z, ExecWithin w body y z (stepTime Q.length p) ∧ Inv A R M₀ Q (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hpq, hpp, hnq, hone, hRB, hRF, hF2, hM, hB⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hjv] at hj hF2 hB ⊢
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hRF hF2 hB
  obtain ⟨hBjlen, hBjL⟩ := BerlekampW.kernelLoop_unitVecs_length (berlekampPhi Q) j Q.length
  have hE := kerStep_alloc_mono (L := Q.length) hBjlen
  have hT := kerStep_time_mono (Nq := Q.length) (L := Q.length) (p := p) hBjlen
  have hjn : (j + 1) * BerlekampKerStepW.alloc Q.length Q.length ≤
      Q.length * BerlekampKerStepW.alloc Q.length Q.length := Nat.mul_le_mul_right _ hj
  have hsucc : (j + 1) * BerlekampKerStepW.alloc Q.length Q.length =
      j * BerlekampKerStepW.alloc Q.length Q.length +
        BerlekampKerStepW.alloc Q.length Q.length := by ring
  have hallocv : alloc Q.length = BerlekampUnitVecsW.alloc Q.length +
      Q.length * BerlekampKerStepW.alloc Q.length Q.length := rfl
  have hQy : ResListListAt y.mem A Q F := (hQ.mono_mem fun a ha => hM a ha).mono hRF
  have hUa : Q.length ≤ BerlekampUnitVecsW.alloc Q.length := by
    unfold BerlekampUnitVecsW.alloc
    omega
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (BerlekampKerStepW.call_exec h39 (nb39 jj) (nb39 pB) (nb39 pp) (nb39 frontier)
    (nb39 pB) (by decide) hp y (Q := Q)
    (B := berlekampKernelLoop (berlekampPhi Q) j (berlekampUnitVecs Q.length)) (j := j) (f := F)
    (L := Q.length) hF (by rw [hpq]; exact hQy) hjv hB hBjL hpp (hfit.of_le (by omega)))
    with y₁ ⟨h₁B, h₁list, h₁F1, h₁F2, h₁m, h₁r⟩
  have g₁ : ∀ r : Fin 47, 39 ≤ r.val → r ≠ pB → r ≠ frontier → y₁.regs r = y.regs r :=
    fun r hr h1 h2 => h₁r r (nb39 r hr) h1 h2
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_call (incr_exec y₁ (n := j) (by rw [g₁ jj (by decide) (by decide) (by decide), hjv])
    (by rw [g₁ one (by decide) (by decide) (by decide), hone]) hfj)
    with z ⟨hzj, hzm, hzr⟩
  have hzB : z.regs pB = F := by rw [hzr pB (by decide), h₁B]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_⟩, hzj⟩
  · unfold stepTime
    omega
  · rw [hzr pq (by decide), g₁ pq (by decide) (by decide) (by decide), hpq]
  · rw [hzr pp (by decide), g₁ pp (by decide) (by decide) (by decide), hpp]
  · rw [hzr nq (by decide), g₁ nq (by decide) (by decide) (by decide), hnq]
  · rw [hzr one (by decide), g₁ one (by decide) (by decide) (by decide), hone]
  · rw [hzB]
    exact hRF
  · rw [hzr frontier (by decide)]
    omega
  · rw [hzr frontier (by decide)]
    omega
  · rw [hzm, h₁m a (by omega), hM a ha]
  · rw [hzB, hzm, hzr frontier (by decide), BerlekampW.kernelLoop_succ]
    exact h₁list

/-- **The kernel computation on the word RAM.** For rows `Q` at `pq` (a list of residue lists
below the frontier `f`) and a prime `p < radix w` in `pp`, the program writes the list of kernel
vectors `kernelOfRows Q = berlekampKernelLoop (berlekampPhi Q) |Q| (berlekampUnitVecs |Q|)` at an
address `≥ f` left in `res` (a `ResListListAt`), moving the frontier by at most `alloc |Q|`, within
`time |Q| p` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 47)
    {Q : List (List (ZMod p))} {f : ℕ} (hf : x.regs frontier = f)
    (hQ : ResListListAt x.mem (x.regs pq) Q f) (hpp : x.regs pp = p)
    (hfit : Fits w (f + alloc Q.length)) :
    ∃ y, ExecWithin w program x y (time Q.length p) ∧
      ResListListAt y.mem (y.regs res) (BerlekampW.kernelOfRows Q) (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Q.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pq = x.regs pq ∧ y.regs pp = p := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pq = A := ⟨_, rfl⟩
  rw [hA] at hQ ⊢
  have hnq : x.mem A = Q.length := hQ.2.1
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hallocv : alloc Q.length = BerlekampUnitVecsW.alloc Q.length +
      Q.length * BerlekampKerStepW.alloc Q.length Q.length := rfl
  unfold program
  wram_exec [hA, hnq]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (BerlekampUnitVecsW.call_exec h28 (nb28 pp) (nb28 frontier) (nb28 pB) (by decide)
    hp x₁ (n := Q.length) (f := f) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hnq]) (by subst hx₁; wram_simp [hpp]) (hfit.of_le (by omega)))
    with x₂ ⟨h₂B, h₂list, h₂F1, h₂F2, h₂m, h₂r⟩
  have g₂ : ∀ r : Fin 47, 39 ≤ r.val → r ≠ pB → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => h₂r r (nb28 r hr) h1 h2
  have k₂ : x₂.regs pq = A ∧ x₂.regs pp = p ∧ x₂.regs nq = Q.length ∧ x₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide) (by decide)] <;> subst hx₁ <;>
      wram_simp [hA, hpp, hnq]
  obtain ⟨k₂pq, k₂pp, k₂nq, k₂one⟩ := k₂
  have em₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [h₂m a ha]; subst hx₁; rfl
  wram_exec
  refine WP.name fun x₃ hx₃ => ?_
  have e₁ : x₃.regs pq = A := by subst hx₃; wram_simp [k₂pq]
  have e₂ : x₃.regs pp = p := by subst hx₃; wram_simp [k₂pp]
  have e₃ : x₃.regs nq = Q.length := by subst hx₃; wram_simp [k₂nq]
  have e₄ : x₃.regs one = 1 := by subst hx₃; wram_simp [k₂one]
  have e₅ : x₃.regs pB = f := by subst hx₃; wram_simp [h₂B]
  have e₆ : x₃.regs frontier = x₂.regs frontier := by subst hx₃; wram_simp
  have e₇ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hj₀ : x₃.regs jj = 0 := by subst hx₃; wram_simp
  have hI : Inv A f x.mem Q (x₃.regs jj) x₃ := by
    rw [hj₀]
    refine ⟨e₁, e₂, e₃, e₄, by rw [e₅], by rw [e₆]; exact h₂F1, by rw [e₆]; omega,
      fun a ha => by rw [e₇]; exact em₂ a ha, ?_⟩
    rw [e₅, e₆, e₇, BerlekampW.kernelLoop_zero]
    exact h₂list
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := nq) (N := Q.length)
    (T := stepTime Q.length p) (body := body) (fun j y => Inv A f x.mem Q j y)
    (fun y hy => hy.2.2.1) (fun y hy hj => body_step hp hQ hfit y hy hj) (by omega) hI
  rw [hj₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpq', hpp', -, -, hRB', hRF', hF2', hM', hB'⟩ := hyI
  wram_exec
  refine ⟨?_, ?_, by wram_simp; exact hRB', by wram_simp; exact hRF', by wram_simp; omega,
    fun a ha => by wram_simp; exact hM' a ha, by wram_simp [hpq'], by wram_simp [hpp']⟩
  · unfold time
    omega
  · wram_simp
    exact hB'

/-- Call `BerlekampKernelW.program` in the bank `0, …, 46` of a file of `m ≥ 47` registers: copy
the arguments from `rq, rp, rfr`, run, copy the address of the kernel vectors to `rres` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 47 ≤ m) (rq rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bq := g pq; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bq ← rq; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the kernel computation.** `BerlekampKernelW.exec` through `call`, for caller
registers outside the bank: the list of kernel vectors `kernelOfRows Q` at an address `≥ f` in
`rres`, the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 47 ≤ m) {rq rp rfr rres : Fin m}
    (hrp : ∀ i, natBank h i ≠ rp) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {Q : List (List (ZMod p))} {f : ℕ}
    (hf : x.regs rfr = f) (hQ : ResListListAt x.mem (x.regs rq) Q f) (hpp : x.regs rp = p)
    (hfit : Fits w (f + alloc Q.length)) :
    ∃ y, ExecWithin w (call h rq rp rfr rres) x y (time Q.length p + 6) ∧
      ResListListAt y.mem (y.regs rres) (BerlekampW.kernelOfRows Q) (y.regs rfr) ∧
      f ≤ y.regs rres ∧ f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc Q.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ i, (∀ k, natBank h k ≠ i) → i ≠ rres → i ≠ rfr → y.regs i = x.regs i := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pq) = x.regs rq := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ i, (∀ k, natBank h k ≠ i) → x₁.regs i = x.regs i := by
    intro i hi; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (Q := Q) (f := f) e₃
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pq)) Q f; rw [em₁, e₁]; exact hQ) e₂
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hR, hF1, hF2, hmem, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hR,
    by wram_simp; exact hF1, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun i hi h1 h2 => ?_⟩
  wram_simp
  rw [hout i hi, ex i hi]

end BerlekampKernelW

end ShortestVectorLIP.WordRAM
