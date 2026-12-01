import ShortestVectorLIP.WordRAM.FactorLLL82.Step35
import ShortestVectorLIP.WordRAM.FactorLLL82.SqfPrep

/-!
# Steps 2–3 of algorithm (3.5) of [LLL82] on the word RAM

For `f′` with `R(f′, f′′) ≠ 0`, steps 2–3 of algorithm (3.5) ([LLL82, (3.5)]) choose the smallest
prime `p` not dividing `R(f′, f′′)`, factor `(f′ mod p)` by Berlekamp's algorithm and run
`deg f′` passes of the third step from `([], f′, berlekamp p (f′ mod p))`; the factors found are
the result (`Factoring.factorSqf`). This file runs them on the word RAM. No numbered statement of
the paper is proved here.

## The program

`FactorSqfW.program` (`238` registers): `SqfPrepW` (the prime and Berlekamp's factorization), the
empty list of factors found (`NilW`), `deg f′` (`TrimZ`), and a loop of `deg f′` passes of
`Step35W.program`, run in place on the registers `0, …, 229` (its state registers are the state
registers of this program). The result is the list of factors found.

## Costs

In the uniform size bound `S` (`FacBound`) of the input `f₀` of algorithm (3.5), the program runs
within `time S = SqfPrepW.time S + TrimZ.time S + S (Step35W.time S + 4) + 40` instructions and
allocates at most `alloc S = SqfPrepW.alloc S + S · Step35W.alloc S + 3` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace FactorSqfW

/-! ### Level-F facts -/

/-- **Berlekamp's algorithm finds at most `deg F` factors.** -/
theorem length_berlekamp_le {p : ℕ} [Fact p.Prime] {F : List (ZMod p)}
    (hF : 0 < (toPoly F).natDegree) (hsq : Squarefree (toPoly F)) :
    (berlekamp p F).length ≤ (toPoly F).natDegree := by
  have hI := berlekampInv_berlekamp hF hsq
  have h1 := length_le_of_berlekampInv hI
  rw [← hI.2.1, (berlekamp_spec hF hsq).2.1] at h1
  have hF0 : toPoly F ≠ 0 := fun h => by rw [h, natDegree_zero] at hF; exact lt_irrefl 0 hF
  rwa [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hF0))] at h1

/-- The passes add at most one factor each. -/
theorem length_iterate_fst_le (p : ℕ) [Fact p.Prime]
    (s : List (List ℤ) × List ℤ × List (List (ZMod p))) (i : ℕ) :
    ((step35 p)^[i] s).1.length ≤ s.1.length + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := Step35W.length_step35_fst_le p ((step35 p)^[i] s)
    omega

/-- The passes do not lengthen the list of modular factors. -/
theorem length_iterate_facs_le (p : ℕ) [Fact p.Prime]
    (s : List (List ℤ) × List ℤ × List (List (ZMod p))) (i : ℕ) :
    ((step35 p)^[i] s).2.2.length ≤ s.2.2.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (Step35W.length_step35_facs_le p _).trans ih

/-- `factorSqf` with the prime `p = smallPrime |R(f, f′)|` named. -/
theorem factorSqf_eq {f : List ℤ} {p : ℕ} [Fact p.Prime] (hp : smallPrime (discrResAbs f) = p) :
    factorSqf f = ((step35 p)^[deg f] ([], f, berlekamp p (toZMod p f))).1 := by
  subst hp
  rw [factorSqf, dite_eq_left ((primeTest_iff _).2 Fact.out)]

/-! ### The program -/

/-- State: the factors found (`Step35W.pF1`). -/
abbrev pF1 : Fin 238 := 209
/-- State: the remaining factor (`Step35W.pf2`). -/
abbrev pf2 : Fin 238 := 210
/-- State: the modular factors (`Step35W.pfacs`). -/
abbrev pfacs : Fin 238 := 211
/-- The prime `p` (`Step35W.pp`). -/
abbrev pp : Fin 238 := 212
/-- The radix (preserved; `Step35W.beta`). -/
abbrev beta : Fin 238 := 213
/-- The half width `w / 2` (preserved; `Step35W.half`). -/
abbrev half : Fin 238 := 214
/-- The frontier (`Step35W.frontier`). -/
abbrev frontier : Fin 238 := 215
/-- Input: the polynomial `f′` (preserved). -/
abbrev pf : Fin 238 := 230
/-- Output: the address of the list of the factors. -/
abbrev res : Fin 238 := 231
/-- The length of `f′`. -/
abbrev lf : Fin 238 := 232
/-- `|trim f′|` (scratch). -/
abbrev tl : Fin 238 := 233
/-- The pointer to the leading coefficient (scratch). -/
abbrev ld : Fin 238 := 234
/-- `deg f′`, the number of passes. -/
abbrev dg : Fin 238 := 235
/-- The pass counter. -/
abbrev cnt : Fin 238 := 236
/-- Constant one. -/
abbrev one : Fin 238 := 237

/-- The bank of `NilW`. -/
theorem h4 : 4 ≤ 238 := by norm_num
/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 238 := by norm_num
/-- The bank of `SqfPrepW`. -/
theorem h180 : 180 ≤ 238 := by norm_num
/-- The registers of `Step35W`. -/
theorem h230 : 230 ≤ 238 := by norm_num

/-- A register at or above `k` is outside the bank `0, …, k − 1`. -/
theorem nb {k : ℕ} (h : k ≤ 238) (j : Fin 238) (hj : k ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h hj i

/-- One pass of the third step, in place, and the pass counter. -/
def body : Code .standard 238 := ram[ ⟪Step35W.program.rename (natBank h230)⟫; cnt ← cnt + one ]

/-- **Steps 2–3 of (3.5).** -/
def program : Code .standard 238 := ram[
  ⟪SqfPrepW.call h180 pf beta half frontier pp pfacs⟫;
  ⟪NilW.call h4 frontier pF1⟫;
  pf2 ← pf; lf ← *pf;
  ⟪TrimZ.call h13 pf lf frontier tl ld dg⟫;
  cnt ← #0; one ← #1;
  while cnt < dg do [ ⟪body⟫ ];
  res ← pF1 ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ := SqfPrepW.time S + TrimZ.time S + S * (Step35W.time S + 4) + 40

/-- The cells allocated in the uniform size bound `S`. -/
def alloc (S : ℕ) : ℕ := SqfPrepW.alloc S + S * Step35W.alloc S + 3

/-- The loop invariant after `i` passes: the number of passes `n` in `dg`, the state
`(step35 p)^[i] s₀` in the state registers, the frontier in `[F₀, F₀ + i A]`, memory below `F₀`
unchanged, and the constant registers. -/
def Inv (w p : ℕ) [Fact p.Prime] (s₀ : List (List ℤ) × List ℤ × List (List (ZMod p)))
    (Pf F₀ A n : ℕ) (M₀ : ℕ → ℕ) (i : ℕ) (y : Data 238) : Prop :=
  y.regs dg = n ∧
    IntListListAt w y.mem (y.regs pF1) ((step35 p)^[i] s₀).1 (y.regs frontier) ∧
    IntListAt w y.mem (y.regs pf2) ((step35 p)^[i] s₀).2.1 (y.regs frontier) ∧
    ZModListListAt w y.mem (y.regs pfacs) ((step35 p)^[i] s₀).2.2 (y.regs frontier) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * A ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    y.regs pp = p ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pf = Pf ∧
    y.regs one = 1

set_option maxHeartbeats 4000000 in
/-- **One pass** keeps the invariant (`Step35W.exec` in place). -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hw : 2 ≤ w) {f₀ f' : List ℤ}
    {s₀ : List (List ℤ) × List ℤ × List (List (ZMod p))} {S Pf F₀ n : ℕ} {M₀ : ℕ → ℕ}
    (hf₀ : (toPoly f₀).IsPrimitive) (hf' : (toPoly f').IsPrimitive)
    (hf'f₀ : toPoly f' ∣ toPoly f₀) (hlen : f'.length ≤ f₀.length)
    (hsq : Squarefree (polyMod p (toPoly f')))
    (hlc : (Int.castRingHom (ZMod p)) (toPoly f').leadingCoeff ≠ 0)
    (hp : p ≤ pBound (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hinit : SzInv p f' s₀) (hs₀ : s₀.1 = []) (hB : s₀.2.2.length ≤ S) (hn : n ≤ S)
    (hfit : Fits w (F₀ + n * Step35W.alloc S)) (y : Data 238)
    (hy : Inv w p s₀ Pf F₀ (Step35W.alloc S) n M₀ (y.regs cnt) y) (hi : y.regs cnt < n) :
    ∃ z, ExecWithin w body y z (Step35W.time S + 1) ∧
      Inv w p s₀ Pf F₀ (Step35W.alloc S) n M₀ (y.regs cnt + 1) z ∧
      z.regs cnt = y.regs cnt + 1 := by
  obtain ⟨i, hiv⟩ : ∃ i, y.regs cnt = i := ⟨_, rfl⟩
  rw [hiv] at hy hi ⊢
  obtain ⟨hdg, hF1, hf2, hfacs, hlo, hhi, hM, hpp, hbeta, hhalf, hpf, hone⟩ := hy
  have hsz := sz_inv_iterate hf' hlc hsq hinit i
  have hl1 : ((step35 p)^[i] s₀).1.length ≤ S := by
    have := length_iterate_fst_le p s₀ i
    rw [hs₀] at this
    simp only [List.length_nil, Nat.zero_add] at this
    omega
  have hl2 : ((step35 p)^[i] s₀).2.2.length ≤ S := (length_iterate_facs_le p s₀ i).trans hB
  have hA1 : 1 ≤ Step35W.alloc S := by unfold Step35W.alloc; omega
  have hmul : (i + 1) * Step35W.alloc S ≤ n * Step35W.alloc S := Nat.mul_le_mul_right _ hi
  have hsucc : (i + 1) * Step35W.alloc S = i * Step35W.alloc S + Step35W.alloc S :=
    Nat.succ_mul _ _
  have hnA : n ≤ n * Step35W.alloc S := Nat.le_mul_of_pos_right n hA1
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  have hstep := Step35W.exec hw (y.comap (natBank h230)) (f₀ := f₀) (f' := f') (p := p)
    (F := y.regs frontier) (S := S) (s := (step35 p)^[i] s₀) hf₀ hf' hf'f₀ hlen hsq hp hS hsz
    hl1 hl2 hbeta hhalf rfl hpp hF1 hf2 hfacs (hfit.of_le (by omega))
  wram_call hstep renamed (natBank_injective h230) with z
    ⟨⟨hF1', hf2', hfacs', hlo', hhi', hM', hpp', hbeta', hhalf'⟩, hout⟩
  have hF1'' : IntListListAt w z.mem (z.regs pF1) (step35 p ((step35 p)^[i] s₀)).1
      (z.regs frontier) := hF1'
  have hf2'' : IntListAt w z.mem (z.regs pf2) (step35 p ((step35 p)^[i] s₀)).2.1
      (z.regs frontier) := hf2'
  have hfacs'' : ZModListListAt w z.mem (z.regs pfacs) (step35 p ((step35 p)^[i] s₀)).2.2
      (z.regs frontier) := hfacs'
  have hlo'' : y.regs frontier ≤ z.regs frontier := hlo'
  have hhi'' : z.regs frontier ≤ y.regs frontier + Step35W.alloc S := hhi'
  have hM'' : ∀ a < y.regs frontier, z.mem a = y.mem a := hM'
  have hpp'' : z.regs pp = p := hpp'
  have hbeta'' : z.regs beta = radix w := hbeta'
  have hhalf'' : z.regs half = w / 2 := hhalf'
  have hcnt' : z.regs cnt = i := by rw [hout cnt (nb h230 cnt), hiv]
  have hone' : z.regs one = 1 := by rw [hout one (nb h230 one), hone]
  have hdg' : z.regs dg = n := by rw [hout dg (nb h230 dg), hdg]
  have hpf' : z.regs pf = Pf := by rw [hout pf (nb h230 pf), hpf]
  wram_exec [hcnt', hone']
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  rw [Function.iterate_succ_apply']
  wram_simp [hdg', hpp'', hbeta'', hhalf'', hpf', hone']
  refine ⟨hF1'', hf2'', hfacs'', by omega, by omega, fun a ha => ?_⟩
  rw [hM'' a (by omega), hM a ha]

set_option maxHeartbeats 4000000 in
/-- **Steps 2–3 of (3.5) on the word RAM.** For an argument `f′` of `factorSqf` (`IntListAt` at
`pf` below the frontier `F`), primitive of positive degree with `R(f′, f′′) ≠ 0`, satisfying the
hypotheses of `Factoring.sz_callsSqf_bound` for the input `f₀` of algorithm (3.5) with the uniform
size bound `S`, the program writes `factorSqf f′` (`IntListListAt`) and leaves its address in `res`,
within `time S` instructions; the frontier stays in `[F, F + alloc S]`. Memory below `F`, `pf`,
the radix and the half width are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 238) {f₀ f' : List ℤ} {F S : ℕ}
    (hf₀ : (toPoly f₀).IsPrimitive) (hn : 0 < deg f₀)
    (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f') (hR : discrResAbs f' ≠ 0)
    (hf'f₀ : toPoly f' ∣ toPoly f₀) (hlen : f'.length ≤ f₀.length)
    (hnorm : normOne f' ≤ 2 ^ (2 * deg f₀ + Nat.log 2 (normOne f₀) + 1))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpf : IntListAt w x.mem (x.regs pf) f' F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧
      IntListListAt w y.mem (y.regs res) (factorSqf f') (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pf = x.regs pf ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  -- Level F: the prime, the start of the third step, the sizes
  have hf₀0 : toPoly f₀ ≠ 0 := hf₀.ne_zero
  have hn'f : deg f' ≤ deg f₀ := by
    rw [deg_eq, deg_eq]; exact natDegree_le_of_dvd hf'f₀ hf₀0
  have hDN := sz_discr_le (by omega) hn'f hnorm
  have hpB := sz_smallPrime_le hR hDN
  obtain ⟨hpp, hdegp, hsqp, -⟩ := smallPrime_discrResAbs_spec hn' hR
  obtain ⟨p, hpe⟩ : ∃ p, smallPrime (discrResAbs f') = p := ⟨_, rfl⟩
  rw [hpe] at hpp hdegp hsqp hpB
  have : Fact p.Prime := ⟨hpp⟩
  have hdegp' : (polyMod p (toPoly f')).natDegree = deg f' := by
    have h := hdegp; rw [toPoly_toZMod] at h; exact h
  have hsqp' : Squarefree (polyMod p (toPoly f')) := by
    have h := hsqp; rw [toPoly_toZMod] at h; exact h
  have hlc : (Int.castRingHom (ZMod p)) (toPoly f').leadingCoeff ≠ 0 :=
    leadingCoeff_map_ne_zero_of_natDegree (by rw [← deg_eq]; exact hn') (by rw [hdegp', deg_eq])
  have hinit := sz_inv_init hn' hdegp' hsqp'
  have hB : (berlekamp p (toZMod p f')).length ≤ deg f' := by
    have := length_berlekamp_le (p := p) (F := toZMod p f') (by rw [hdegp]; exact hn') hsqp
    rwa [hdegp] at this
  have hnS := hS.n_le
  have hLS := hS.L_le
  rw [factorSqf_eq hpe]
  have hfit' := hfit
  unfold alloc at hfit'
  obtain ⟨Pf, hPf⟩ : ∃ q, x.regs pf = q := ⟨_, rfl⟩
  rw [hPf] at hpf
  have hPfF : Pf + f'.length < F := hpf.1
  unfold program
  -- the prime and Berlekamp's factorization
  refine WP.exists_execWithin (WP.seq ?_)
  have hc1 := SqfPrepW.call_exec h180 (nb h180 beta) (nb h180 half) (nb h180 frontier)
    (nb h180 pp) (nb h180 pfacs) (by decide) (by decide) (by decide) hw x (rf := pf)
    (f := f₀) (f' := f') (p := p) (F := F) (S := S) hf₀ hn hR hf'f₀ hlen hnorm hS hpe hbeta
    hhalf hfr (by rw [hPf]; exact hpf) (hfit'.of_le (by omega))
  wram_call hc1 with y₁ ⟨hp₁, hfacs₁, hF₁lo, hF₁hi, hm₁, hout₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Pfacs, hPfacs⟩ : ∃ q, y₁.regs pfacs = q := ⟨_, rfl⟩
  rw [hF₁e, hPfacs] at hfacs₁
  rw [hF₁e] at hF₁lo hF₁hi
  have g₁ : ∀ r : Fin 238, 180 ≤ r.val → r ≠ pp → r ≠ pfacs → r ≠ frontier →
      y₁.regs r = x.regs r := fun r hr b₁ b₂ b₃ => hout₁ r (nb h180 r hr) b₁ b₂ b₃
  -- the empty list of factors found
  refine WP.seq ?_
  have hc2 := NilW.call_exec h4 (nb h4 pF1) (by decide) hw y₁ (rfr := frontier) (f := F₁) hF₁e
    (hfit'.of_le (by omega))
  wram_call hc2 with y₂ ⟨hres₂, hnil₂, hF₂, hm₂, hout₂⟩
  have g₂ : ∀ r : Fin 238, 4 ≤ r.val → r ≠ pF1 → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr b₁ b₂ => hout₂ r (nb h4 r hr) b₁ b₂
  have hPf₂ : y₂.regs pf = Pf := by
    rw [g₂ pf (by decide) (by decide) (by decide),
      g₁ pf (by decide) (by decide) (by decide) (by decide), hPf]
  have hm₂x : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]
  have hlf : y₂.mem Pf = f'.length := by rw [hm₂x Pf (by omega)]; exact hpf.2.1
  -- `deg f′`
  wram_exec [hPf₂, hlf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin 238, r ≠ pf2 → r ≠ lf → x₃.regs r = y₂.regs r := by
    intro r b₁ b₂; subst hx₃; wram_simp
  have hpf2₃ : x₃.regs pf2 = Pf := by subst hx₃; wram_simp [hPf₂]
  have hc3 := TrimZ.call_exec h13 (nb h13 lf) (nb h13 frontier) (nb h13 tl) (nb h13 ld)
    (nb h13 dg) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x₃
    (rpa := pf) (l := f') (f := F₁ + 1)
    (by rw [g₃ frontier (by decide) (by decide), hF₂])
    (by rw [em₃, g₃ pf (by decide) (by decide), hPf₂]
        exact ((hpf.mono_mem hm₂x).mono (by omega)).toView)
    (by subst hx₃; wram_simp [hPf₂, hlf]) (hfit'.of_le (by omega))
  wram_call hc3 with y₄ ⟨-, hdg₄, -, hF₄, hm₄, hout₄⟩
  have g₄ : ∀ r : Fin 238, 13 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dg → r ≠ frontier →
      y₄.regs r = x₃.regs r := fun r hr b₁ b₂ b₃ b₄ => hout₄ r (nb h13 r hr) b₁ b₂ b₃ b₄
  -- the passes
  wram_exec
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ r : Fin 238, r ≠ cnt → r ≠ one → x₅.regs r = y₄.regs r := by
    intro r b₁ b₂; subst hx₅; wram_simp
  have hcnt₀ : x₅.regs cnt = 0 := by subst hx₅; wram_simp
  have hone₅ : x₅.regs one = 1 := by subst hx₅; wram_simp
  have hr5 (r : Fin 238) (hr : 180 ≤ r.val := by decide) (b₁ : r ≠ cnt := by decide)
      (b₂ : r ≠ one := by decide) (b₃ : r ≠ tl := by decide) (b₄ : r ≠ ld := by decide)
      (b₅ : r ≠ dg := by decide) (b₆ : r ≠ frontier := by decide) (b₇ : r ≠ pf2 := by decide)
      (b₈ : r ≠ lf := by decide) (b₉ : r ≠ pF1 := by decide) (c₁ : r ≠ pp := by decide)
      (c₂ : r ≠ pfacs := by decide) : x₅.regs r = x.regs r := by
    rw [g₅ r b₁ b₂, g₄ r (by omega) b₃ b₄ b₅ b₆, g₃ r b₇ b₈, g₂ r (by omega) b₉ b₆,
      g₁ r hr c₁ c₂ b₆]
  have hm₅₂ : ∀ a < F₁ + 1, x₅.mem a = y₂.mem a := fun a ha => by rw [em₅, hm₄ a ha, em₃]
  have hm₅₁ : ∀ a < F₁, x₅.mem a = y₁.mem a := fun a ha => by
    rw [hm₅₂ a (by omega), hm₂ a ha]
  have hm₅x : ∀ a < F, x₅.mem a = x.mem a := fun a ha => by
    rw [hm₅₁ a (by omega), hm₁ a ha]
  have hfr₅ : x₅.regs frontier = F₁ + 3 := by
    rw [g₅ frontier (by decide) (by decide), hF₄]
  have hI : Inv w p ([], f', berlekamp p (toZMod p f')) Pf (F₁ + 3) (Step35W.alloc S) (deg f')
      x₅.mem (x₅.regs cnt) x₅ := by
    rw [hcnt₀]
    unfold Inv
    simp only [Function.iterate_zero_apply]
    rw [hfr₅]
    refine ⟨?_, ?_, ?_, ?_, le_rfl, by omega, fun _ _ => trivial, ?_, ?_, ?_, ?_, hone₅⟩
    · rw [g₅ dg (by decide) (by decide), hdg₄]
    · rw [g₅ pF1 (by decide) (by decide),
        g₄ pF1 (by decide) (by decide) (by decide) (by decide) (by decide),
        g₃ pF1 (by decide) (by decide), hres₂]
      exact Step35W.listList_mono (hnil₂.mono_mem hm₅₂) (by omega)
    · rw [g₅ pf2 (by decide) (by decide),
        g₄ pf2 (by decide) (by decide) (by decide) (by decide) (by decide), hpf2₃]
      exact (hpf.mono_mem hm₅x).mono (by omega)
    · rw [g₅ pfacs (by decide) (by decide),
        g₄ pfacs (by decide) (by decide) (by decide) (by decide) (by decide),
        g₃ pfacs (by decide) (by decide), g₂ pfacs (by decide) (by decide) (by decide), hPfacs]
      exact Step35W.zmodList_mono (hfacs₁.mono_mem hm₅₁) (by omega)
    · rw [g₅ pp (by decide) (by decide),
        g₄ pp (by decide) (by decide) (by decide) (by decide) (by decide),
        g₃ pp (by decide) (by decide), g₂ pp (by decide) (by decide) (by decide), hp₁]
    · rw [hr5 beta, hbeta]
    · rw [hr5 half, hhalf]
    · rw [hr5 pf, hPf]
  have hBS : (([] : List (List ℤ)), f', berlekamp p (toZMod p f')).2.2.length ≤ S := by
    show (berlekamp p (toZMod p f')).length ≤ S
    omega
  have hmS := Nat.mul_le_mul_right (Step35W.alloc S) (show deg f' ≤ S by omega)
  have hfitL : Fits w (F₁ + 3 + deg f' * Step35W.alloc S) := hfit'.of_le (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := cnt) (limit := dg) (N := deg f')
    (T := Step35W.time S + 1) (body := body)
    (fun i y => Inv w p ([], f', berlekamp p (toZMod p f')) Pf (F₁ + 3) (Step35W.alloc S)
      (deg f') x₅.mem i y)
    (fun y hy => hy.1)
    (fun y hy hi => body_step hw hf₀ hf' hf'f₀ hlen hsqp' hlc hpB hS hinit rfl hBS
      (by omega) hfitL y hy hi)
    (by rw [hcnt₀]; omega) hI
  rw [hcnt₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, hF1y, -, -, hloy, hhiy, hMy, -, hbetay, hhalfy, hpfy, -⟩ := hyI
  have hTf : TrimZ.time f'.length ≤ TrimZ.time S := by unfold TrimZ.time; omega
  have hmT : deg f' * (Step35W.time S + 1 + 2) ≤ S * (Step35W.time S + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hNil : NilW.time = 5 := rfl
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · unfold time
    omega
  · wram_simp
    exact hF1y
  · wram_simp
    omega
  · wram_simp
    unfold alloc
    omega
  · wram_simp
    rw [hMy a (by omega), hm₅x a ha]
  · wram_simp [hpfy, hPf]
  · wram_simp [hbetay]
  · wram_simp [hhalfy]

/-- Call `FactorSqfW.program` in the bank `0, …, 237` of a file of `m ≥ 238` registers: copy the
arguments, run, copy the result and the new frontier back. -/
def call {m : ℕ} (h : 238 ≤ m) (rf rbeta rhalf rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let bbeta := g beta; let bhalf := g half; let bfr := g frontier
  let bres := g res
  ram[ bf ← rf; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling steps 2–3 of (3.5).** `FactorSqfW.exec` through `call`, for caller registers outside
the bank: `factorSqf f′` at `rres`, the new frontier in `rfr`; every register outside the bank other
than these is unchanged. -/
theorem call_exec {m w : ℕ} (h : 238 ≤ m) {rf rbeta rhalf rfr rres : Fin m}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (d : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {f₀ f' : List ℤ} {F S : ℕ}
    (hf₀ : (toPoly f₀).IsPrimitive) (hn : 0 < deg f₀)
    (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f') (hR : discrResAbs f' ≠ 0)
    (hf'f₀ : toPoly f' ∣ toPoly f₀) (hlen : f'.length ≤ f₀.length)
    (hnorm : normOne f' ≤ 2 ^ (2 * deg f₀ + Nat.log 2 (normOne f₀) + 1))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hpf : IntListAt w x.mem (x.regs rf) f' F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w (call h rf rbeta rhalf rfr rres) x y (time S + 6) ∧
      IntListListAt w y.mem (y.regs rres) (factorSqf f') (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = F := by subst hx₁; wram_simp [hfr]
  have e₂ : x₁.regs (natBank h pf) = x.regs rf := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (FactorSqfW.exec hw (x₁.comap (natBank h)) (f₀ := f₀) (f' := f') (F := F) hf₀ hn
    hf' hn' hR hf'f₀ hlen hnorm hS e₃ e₄ e₁
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pf)) f' F; rw [em₁, e₂]; exact hpf) hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hF₁, by wram_simp; exact hF₂,
    fun q hq => ?_, fun j hj b₁ b₂ => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end FactorSqfW

end ShortestVectorLIP.WordRAM
