import ShortestVectorLIP.WordRAM.FactorLLL82.Alg33
import ShortestVectorLIP.WordRAM.FactorLLL82.Filter
import ShortestVectorLIP.WordRAM.FactorLLL82.ListOps
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW5

/-!
# One pass of the third step of algorithm (3.5) of [LLL82] on the word RAM

The third step of algorithm (3.5) ([LLL82, (3.5)]) repeats, while `deg f₂ > 0`, the following
pass on the state `(F₁, f₂, facs)` (`Factoring.step35`): take the first irreducible factor `h` of
`(f₂ mod p)` in the list `facs`, compute the irreducible factor `h₀` of `f₂` with `h | (h₀ mod p)`
by algorithm (3.3), add `h₀` to the factors found `F₁`, replace `f₂` by `f₂ / h₀`, and delete from
`facs` the factors dividing `(h₀ mod p)`. If `deg f₂ = 0` or `facs` is empty, the pass does
nothing. This file runs one pass on the word RAM. No numbered statement of the paper is proved
here.

## The program

`Step35W.program` (`230` registers; `Alg33W` in the bank `0, …, 208`, the other callees in lower
banks): with the state at `pF1` (`IntListListAt`), `pf2` (`IntListAt`) and `pfacs`
(`ZModListListAt`), the prime in `pp`, it computes `deg f₂` (`TrimZ`), tests it and `|facs|` for
zero, and otherwise calls `Alg33W` on `f₂` and the first factor, `ConsW` for `h₀ :: F₁`,
`DivExactZW` for `f₂ / h₀` and `FilterDvdW` for the new list of modular factors, and points the
state registers to the new values. Nothing below the frontier is written.

## Costs

In the uniform size bound `S` (`FacBound`) of the input `f₀` of algorithm (3.5), with at most `S`
factors found and `S` modular factors, a pass runs within `time S` instructions and allocates at
most `alloc S` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace Step35W

/-! ### Level-F facts -/

/-- A pass adds at most one factor. -/
theorem length_step35_fst_le (p : ℕ) [Fact p.Prime]
    (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    (step35 p s).1.length ≤ s.1.length + 1 := by
  rcases sz_step_cases p s with ⟨h1, -⟩ | ⟨hb, rest, -, -, h1, -⟩
  · rw [h1]; omega
  · rw [h1]; simp

/-- A pass does not lengthen the list of modular factors. -/
theorem length_step35_facs_le (p : ℕ) [Fact p.Prime]
    (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    (step35 p s).2.2.length ≤ s.2.2.length := by
  rcases sz_step_cases p s with ⟨h1, -⟩ | ⟨hb, rest, -, -, h1, -⟩
  · rw [h1]
  · rw [h1]; exact List.length_filter_le _ _

/-! ### The program -/

/-- State: the factors found `F₁`. -/
abbrev pF1 : Fin 230 := 209
/-- State: the remaining factor `f₂`. -/
abbrev pf2 : Fin 230 := 210
/-- State: the modular factors. -/
abbrev pfacs : Fin 230 := 211
/-- The prime `p` (preserved). -/
abbrev pp : Fin 230 := 212
/-- The radix (preserved). -/
abbrev beta : Fin 230 := 213
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 230 := 214
/-- The frontier. -/
abbrev frontier : Fin 230 := 215
/-- The length of `f₂`. -/
abbrev lf2 : Fin 230 := 216
/-- `|trim f₂|` (scratch). -/
abbrev tl : Fin 230 := 217
/-- The pointer to the leading coefficient (scratch). -/
abbrev ld : Fin 230 := 218
/-- `deg f₂`. -/
abbrev dg : Fin 230 := 219
/-- The number of modular factors. -/
abbrev nf : Fin 230 := 220
/-- Address scratch. -/
abbrev addr : Fin 230 := 221
/-- The pointer to the first modular factor. -/
abbrev hb : Fin 230 := 222
/-- The pointer to `h₀`. -/
abbrev h0 : Fin 230 := 223
/-- The length of `h₀`. -/
abbrev lh0 : Fin 230 := 224
/-- The new list of factors found. -/
abbrev nF1 : Fin 230 := 225
/-- The new `f₂`. -/
abbrev nf2 : Fin 230 := 226
/-- The new list of modular factors. -/
abbrev nfacs : Fin 230 := 227
/-- Constant one. -/
abbrev one : Fin 230 := 228
/-- Constant zero. -/
abbrev zero : Fin 230 := 229

/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 230 := by norm_num
/-- The bank of `ConsW`. -/
theorem h15 : 15 ≤ 230 := by norm_num
/-- The bank of `DivExactZW`. -/
theorem h84 : 84 ≤ 230 := by norm_num
/-- The bank of `FilterDvdW`. -/
theorem h93 : 93 ≤ 230 := by norm_num
/-- The bank of `Alg33W`. -/
theorem h209 : 209 ≤ 230 := by norm_num

/-- A register at or above `k` is outside the bank `0, …, k − 1`. -/
theorem nb {k : ℕ} (h : k ≤ 230) (j : Fin 230) (hj : k ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h hj i

/-- Raising the bound of a list of integer lists. -/
theorem listList_mono {w : ℕ} {m : ℕ → ℕ} {q : ℕ} {L : List (List ℤ)} {f f' : ℕ}
    (h : IntListListAt w m q L f) (hf : f ≤ f') : IntListListAt w m q L f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- Raising the bound of a list of lists over `ZMod p`. -/
theorem zmodList_mono {w p : ℕ} {m : ℕ → ℕ} {q : ℕ} {L : List (List (ZMod p))} {f f' : ℕ}
    (h : ZModListListAt w m q L f) (hf : f ≤ f') : ZModListListAt w m q L f' :=
  listList_mono h hf

/-- **The pass proper**, for `deg f₂ > 0` and a nonempty list of modular factors: algorithm (3.3)
on `f₂` and the first factor, `h₀ :: F₁`, `f₂ / h₀`, the factors not dividing `h₀ mod p`. -/
def mainBody : Code .standard 230 := ram[
  addr ← pfacs + one; hb ← *addr;
  ⟪Alg33W.call h209 pf2 hb pp beta half frontier h0⟫;
  ⟪ConsW.call h15 h0 pF1 frontier nF1⟫;
  lh0 ← *h0;
  ⟪DivExactZW.call h84 pf2 lf2 h0 lh0 beta half frontier nf2⟫;
  ⟪FilterDvdW.call h93 pfacs h0 pp beta half frontier nfacs⟫;
  pF1 ← nF1; pf2 ← nf2; pfacs ← nfacs ]

/-- **One pass of the third step of (3.5).** -/
def program : Code .standard 230 := ram[
  one ← #1; zero ← #0; lf2 ← *pf2;
  ⟪TrimZ.call h13 pf2 lf2 frontier tl ld dg⟫;
  if dg = zero then [ one ← one + zero ] else [
    nf ← *pfacs;
    if nf = zero then [ one ← one + zero ] else [ ⟪mainBody⟫ ] ] ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ :=
  TrimZ.time S + Alg33W.time S + ConsW.time S + DivExactZW.time S S S S +
    FilterDvdW.time S S S S + 60

/-- The cells allocated in the uniform size bound `S`. -/
def alloc (S : ℕ) : ℕ :=
  Alg33W.alloc S + DivExactZW.alloc S S S + FilterDvdW.alloc S S S S + S + 4

set_option maxHeartbeats 4000000 in
/-- **The pass proper on the word RAM.** For a state `(F₁, f₂, h :: rest)` of the third step on
`f′` with `deg f₂ > 0` (as in `exec`; the constant one in `one` and `|f₂|` in `lf2`), `mainBody`
leaves the state `step35 p (F₁, f₂, h :: rest)` in the state registers. -/
theorem main_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 230) {f₀ f' : List ℤ} {p F S : ℕ}
    [Fact p.Prime] {F1 : List (List ℤ)} {f₂ : List ℤ} {hb' : List (ZMod p)}
    {rest : List (List (ZMod p))}
    (hf₀ : (toPoly f₀).IsPrimitive) (hf' : (toPoly f').IsPrimitive)
    (hf'f₀ : toPoly f' ∣ toPoly f₀) (hlen : f'.length ≤ f₀.length)
    (hsq : Squarefree (polyMod p (toPoly f')))
    (hp : p ≤ pBound (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hs : SzInv p f' (F1, f₂, hb' :: rest)) (hF1 : F1.length ≤ S) (hN : rest.length + 1 ≤ S)
    (hd0 : deg f₂ ≠ 0)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpp : x.regs pp = p) (hone : x.regs one = 1) (hlf2 : x.regs lf2 = f₂.length)
    (hpF1 : IntListListAt w x.mem (x.regs pF1) F1 F)
    (hpf2 : IntListAt w x.mem (x.regs pf2) f₂ F)
    (hpfacs : ZModListListAt w x.mem (x.regs pfacs) (hb' :: rest) F)
    (hfit : Fits w (F + (Alg33W.alloc S + DivExactZW.alloc S S S + FilterDvdW.alloc S S S S +
      S + 2))) :
    ∃ y, ExecWithin w mainBody x y
        (Alg33W.time S + ConsW.time S + DivExactZW.time S S S S + FilterDvdW.time S S S S + 40) ∧
      IntListListAt w y.mem (y.regs pF1) (step35 p (F1, f₂, hb' :: rest)).1 (y.regs frontier) ∧
      IntListAt w y.mem (y.regs pf2) (step35 p (F1, f₂, hb' :: rest)).2.1 (y.regs frontier) ∧
      ZModListListAt w y.mem (y.regs pfacs) (step35 p (F1, f₂, hb' :: rest)).2.2
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + (Alg33W.alloc S + DivExactZW.alloc S S S + FilterDvdW.alloc S S S S +
        S + 2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pp = p ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  -- Level F
  have hLS := hS.L_le
  have hnS := hS.n_le
  have hcS := hS.c_le
  have hpS := hS.p_le
  have hf₀0 : toPoly f₀ ≠ 0 := hf₀.ne_zero
  have hn'f : deg f' ≤ deg f₀ := by
    rw [deg_eq, deg_eq]; exact natDegree_le_of_dvd hf'f₀ hf₀0
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hNZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hhb : hb' ∈ (F1, f₂, hb' :: rest).2.2 := List.mem_cons_self
  obtain ⟨hprim, hdvd, H1⟩ : (toPoly f₂).IsPrimitive ∧ toPoly f₂ ∣ toPoly f' ∧
      LLLHyp p 1 (toPoly f₂) (toPoly (ofZMod hb')) := sz_step_hyp hf' hsq hs.inv hd0 hhb
  obtain ⟨h₀, h0'⟩ := H1.exists_isH0
  have hf₂f₀ : toPoly f₂ ∣ toPoly f₀ := hdvd.trans hf'f₀
  have hlen₂' : f₂.length ≤ f'.length := hs.len₂
  have hlen₂ : f₂.length ≤ f₀.length := hlen₂'.trans hlen
  have hfl : ∀ q ∈ hb' :: rest, q.length ≤ deg f' + 1 := hs.facs
  have hAd : toPoly (alg33 p f₂ (ofZMod hb')) ∣ toPoly f₂ := sz_alg33_dvd hprim H1 h0'
  have hAlen : (alg33 p f₂ (ofZMod hb')).length ≤ f₂.length :=
    sz_alg33_length_le hprim.ne_zero hAd
  have hKf₂ : IntListBound f₂ (coeffBits (deg f₀) (Nat.log 2 (normOne f₀)) + 1) :=
    intListBound_of_log_le (sz_coeffBits hf₀0 hf₂f₀)
  have hKA : IntListBound (alg33 p f₂ (ofZMod hb'))
      (coeffBits (deg f₀) (Nat.log 2 (normOne f₀)) + 1) :=
    intListBound_of_log_le (sz_coeffBits hf₀0 (hAd.trans hf₂f₀))
  have hst : step35 p (F1, f₂, hb' :: rest) = (alg33 p f₂ (ofZMod hb') :: F1,
      divExactZ f₂ (alg33 p f₂ (ofZMod hb')),
      (hb' :: rest).filter fun q => !dvdMonicTest q (toZMod p (alg33 p f₂ (ofZMod hb')))) := by
    rw [step35, ite_eq_right hd0]
  have hLq : ∀ q ∈ hb' :: rest, q.length ≤ S := fun q hq => by
    have := hfl q hq; omega
  have hhblen : (ofZMod hb').length ≤ deg f₀ + 1 := by
    rw [length_ofZMod]; have := hfl hb' List.mem_cons_self; omega
  have hKS : coeffBits (deg f₀) (Nat.log 2 (normOne f₀)) + 1 ≤ S := by omega
  have hpSS : p ≤ S := by omega
  rw [hst]
  dsimp only
  generalize hAe : alg33 p f₂ (ofZMod hb') = A at hAlen hKA hAd ⊢
  generalize hKe : coeffBits (deg f₀) (Nat.log 2 (normOne f₀)) + 1 = K at hKf₂ hKA hKS
  -- the prime fits a word
  have h4 : 4 * S * S ≤ Alg33W.alloc S := by unfold Alg33W.alloc Alg33PrepW.alloc; omega
  have h4p : 4 * p * p ≤ 4 * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpSS) hpSS
  have hpr : p < radix w := lt_radix_of_fits (hfit.of_le (by omega))
  -- the state
  obtain ⟨Pfacs, hPfacs⟩ : ∃ q, x.regs pfacs = q := ⟨_, rfl⟩
  obtain ⟨Pf2, hPf2⟩ : ∃ q, x.regs pf2 = q := ⟨_, rfl⟩
  obtain ⟨PF1, hPF1⟩ : ∃ q, x.regs pF1 = q := ⟨_, rfl⟩
  rw [hPfacs] at hpfacs
  rw [hPf2] at hpf2
  rw [hPF1] at hpF1
  obtain ⟨Q, hQ⟩ : ∃ q, x.mem (Pfacs + 1) = q := ⟨_, rfl⟩
  have hQat : IntListAt w x.mem Q (ofZMod hb') F := by
    have := hpfacs.2.2 0 (by simp)
    simp only [List.map_cons, List.getElem_cons_zero, Nat.add_zero] at this
    rw [← hQ]; exact this
  have hPfF : Pfacs + 1 < F := by have := hpfacs.1; simp at this; omega
  have hfa : Fits w (Pfacs + 1) := hfit.of_le (by omega)
  unfold mainBody
  wram_exec [hPfacs, hone, hQ]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 230, r ≠ addr → r ≠ hb → x₁.regs r = x.regs r := by
    intro r b₁ b₂; subst hx₁; wram_simp
  have hhb₁ : x₁.regs hb = Q := by subst hx₁; wram_simp [hPfacs, hone, hQ]
  -- algorithm (3.3)
  have hc2 := Alg33W.call_exec h209 (nb h209 hb) (nb h209 pp) (nb h209 beta) (nb h209 half)
    (nb h209 frontier) (nb h209 h0) (by decide) hw x₁ (rf := pf2) (f₀ := f₀) (f := f₂)
    (h := ofZMod hb') (p := p) (F := F) (S := S) (h₀ := h₀)
    hf₀ hprim hf₂f₀ hlen₂ hp H1 h0' (fun a ha => mem_ofZMod_bounds ha) hhblen hS
    (by rw [g₁ beta (by decide) (by decide), hbeta])
    (by rw [g₁ half (by decide) (by decide), hhalf])
    (by rw [g₁ frontier (by decide) (by decide), hfr])
    (by rw [g₁ pp (by decide) (by decide), hpp])
    (by rw [em₁, g₁ pf2 (by decide) (by decide), hPf2]; exact hpf2)
    (by rw [em₁, hhb₁]; exact hQat)
    (hfit.of_le (by omega))
  wram_call hc2 with y₂ ⟨hA₂, hF₂lo, hF₂hi, hm₂, hout₂⟩
  rw [hAe] at hA₂
  obtain ⟨F₂, hF₂e⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ q, y₂.regs h0 = q := ⟨_, rfl⟩
  rw [hF₂e, hPA] at hA₂
  rw [hF₂e] at hF₂lo hF₂hi
  have g₂ : ∀ r : Fin 230, 209 ≤ r.val → r ≠ h0 → r ≠ frontier → y₂.regs r = x₁.regs r :=
    fun r hr b₁ b₂ => hout₂ r (nb h209 r hr) b₁ b₂
  have hm₂x : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have hPAF : PA + A.length < F₂ := hA₂.1
  -- `h₀ :: F₁`
  wram_exec
  have hc3 := ConsW.call_exec h15 (nb h15 pF1) (nb h15 frontier) (nb h15 nF1) (by decide) hw y₂
    (rpx := h0) (a := A) (Ls := F1) (f := F₂) hF₂e (by rw [hPA]; exact hA₂)
    (by rw [g₂ pF1 (by decide) (by decide) (by decide), g₁ pF1 (by decide) (by decide), hPF1]
        exact listList_mono (hpF1.mono_mem hm₂x) hF₂lo)
    (hfit.of_le (by unfold ConsW.alloc; omega))
  wram_call hc3 with y₃ ⟨hres₃, hcons₃, hF₃, hm₃, hout₃⟩
  have hCA : ConsW.alloc F1.length = F1.length + 2 := rfl
  have g₃ : ∀ r : Fin 230, 15 ≤ r.val → r ≠ nF1 → r ≠ frontier → y₃.regs r = y₂.regs r :=
    fun r hr b₁ b₂ => hout₃ r (nb h15 r hr) b₁ b₂
  have hh0₃ : y₃.regs h0 = PA := by rw [g₃ h0 (by decide) (by decide) (by decide), hPA]
  have hlA : y₃.mem PA = A.length := by rw [hm₃ PA (by omega)]; exact hA₂.2.1
  -- `f₂ / h₀`
  wram_exec [hh0₃, hlA]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin 230, r ≠ lh0 → x₄.regs r = y₃.regs r := by
    intro r b; subst hx₄; wram_simp
  have hrg₄ (r : Fin 230) (hr : 209 ≤ r.val := by decide) (b₁ : r ≠ lh0 := by decide)
      (b₂ : r ≠ nF1 := by decide) (b₃ : r ≠ frontier := by decide) (b₄ : r ≠ h0 := by decide)
      (b₅ : r ≠ addr := by decide) (b₆ : r ≠ hb := by decide) : x₄.regs r = x.regs r := by
    rw [g₄ r b₁, g₃ r (by omega) b₂ b₃, g₂ r hr b₄ b₃, g₁ r b₅ b₆]
  have hm₄x : ∀ a < F, x₄.mem a = x.mem a := fun a ha => by
    rw [em₄, hm₃ a (by omega), hm₂x a ha]
  have hF₄ : x₄.regs frontier = F₂ + ConsW.alloc F1.length := by rw [g₄ frontier (by decide), hF₃]
  have hc5 := DivExactZW.call_exec h84 (nb h84 lf2) (nb h84 h0) (nb h84 lh0) (nb h84 beta)
    (nb h84 half) (nb h84 frontier) (nb h84 nf2) (by decide) hw x₄ (rpf := pf2) (f := f₂)
    (g := A) (f₀ := F₂ + ConsW.alloc F1.length) (Kf := K) (Kg := K)
    (by rw [hrg₄ beta, hbeta]) (by rw [hrg₄ half, hhalf]) hF₄
    (by rw [hrg₄ pf2, hPf2]
        exact ((hpf2.mono_mem hm₄x).mono (by unfold ConsW.alloc; omega)).toView)
    (by rw [hrg₄ lf2, hlf2])
    (by rw [g₄ h0 (by decide), hh0₃]
        exact (((hA₂.mono_mem fun a ha => by rw [em₄, hm₃ a ha]).mono
          (by unfold ConsW.alloc; omega)).toView))
    (by subst hx₄; wram_simp [hh0₃, hlA]) hKf₂ hKA
    (hfit.of_le (by
      have := DivExactZW.alloc_mono (show f₂.length ≤ S by omega) hKS hKS
      unfold ConsW.alloc; omega))
  wram_call hc5 with y₅ ⟨hlo₅, hdiv₅, hF₅hi, hm₅, hout₅⟩
  obtain ⟨F₅, hF₅e⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ q, y₅.regs nf2 = q := ⟨_, rfl⟩
  rw [hF₅e, hPd] at hdiv₅
  rw [hF₅e] at hF₅hi
  rw [hPd] at hlo₅
  have g₅ : ∀ r : Fin 230, 84 ≤ r.val → r ≠ nf2 → r ≠ frontier → y₅.regs r = x₄.regs r :=
    fun r hr b₁ b₂ => hout₅ r (nb h84 r hr) b₁ b₂
  have hF₃₅ : F₂ + ConsW.alloc F1.length ≤ F₅ := by have := hdiv₅.1; omega
  have hm₅x : ∀ a < F, y₅.mem a = x.mem a := fun a ha => by
    rw [hm₅ a (by unfold ConsW.alloc at hF₃₅ ⊢; omega), hm₄x a ha]
  -- the modular factors not dividing `h₀ mod p`
  wram_exec
  have hc6 := FilterDvdW.call_exec h93 (nb h93 h0) (nb h93 pp) (nb h93 beta) (nb h93 half)
    (nb h93 frontier) (nb h93 nfacs) (by decide) hpr (by omega) y₅ (rfacs := pfacs)
    (facs := hb' :: rest) (a := A) (f := F₅) (K := K) (Lq := S)
    (by rw [g₅ beta (by decide) (by decide) (by decide), hrg₄ beta, hbeta])
    (by rw [g₅ half (by decide) (by decide) (by decide), hrg₄ half, hhalf]) hF₅e
    (by rw [g₅ pp (by decide) (by decide) (by decide), hrg₄ pp, hpp])
    (by rw [g₅ pfacs (by decide) (by decide) (by decide), hrg₄ pfacs, hPfacs]
        exact zmodList_mono (hpfacs.mono_mem hm₅x) (by omega))
    (by rw [g₅ h0 (by decide) (by decide) (by decide), g₄ h0 (by decide), hh0₃]
        exact (hA₂.mono_mem fun a ha => by
          rw [hm₅ a (by unfold ConsW.alloc at hF₃₅ ⊢; omega), em₄, hm₃ a ha]).mono
          (by unfold ConsW.alloc at hF₃₅; omega))
    hKA hLq
    (hfit.of_le (by
      have := FilterDvdW.alloc_mono (show (hb' :: rest).length ≤ S by simp; omega)
        (show A.length ≤ S by omega) (le_refl S) hKS
      have := DivExactZW.alloc_mono (show f₂.length ≤ S by omega) hKS hKS
      unfold ConsW.alloc at hF₃₅; omega))
  wram_call hc6 with y₆ ⟨hres₆, hfil₆, hF₆, hm₆, hout₆⟩
  have g₆ : ∀ r : Fin 230, 93 ≤ r.val → r ≠ nfacs → r ≠ frontier → y₆.regs r = y₅.regs r :=
    fun r hr b₁ b₂ => hout₆ r (nb h93 r hr) b₁ b₂
  have hfacsl : (hb' :: rest).length = rest.length + 1 := rfl
  rw [hfacsl] at hfil₆ hF₆
  -- the new state
  have hT1 : ConsW.time F1.length ≤ ConsW.time S := by unfold ConsW.time; omega
  have hT2 := DivExactZW.time_mono (show f₂.length ≤ S by omega) (show A.length ≤ S by omega)
    hKS hKS
  have hT3 := FilterDvdW.time_mono (show (hb' :: rest).length ≤ S by simp; omega)
    (show A.length ≤ S by omega) (le_refl S) hKS
  have hA1 := DivExactZW.alloc_mono (show f₂.length ≤ S by omega) hKS hKS
  have hA2 : FilterDvdW.alloc (hb' :: rest).length A.length S K ≤ FilterDvdW.alloc S S S S :=
    FilterDvdW.alloc_mono (by simp; omega) (by omega) (le_refl S) hKS
  have hnF1₆ : y₆.regs nF1 = F₂ := by
    rw [g₆ nF1 (by decide) (by decide) (by decide), g₅ nF1 (by decide) (by decide) (by decide),
      g₄ nF1 (by decide), hres₃]
  have hnf2₆ : y₆.regs nf2 = Pd := by rw [g₆ nf2 (by decide) (by decide) (by decide), hPd]
  have hm₆₅ : ∀ a < F₅, y₆.mem a = y₅.mem a := hm₆
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp [hnF1₆, hF₆]
    have h1 : IntListListAt w y₆.mem F₂ (A :: F1) (F₂ + ConsW.alloc F1.length) :=
      hcons₃.mono_mem fun a ha => by
        rw [hm₆₅ a (by omega), hm₅ a (by omega), em₄]
    exact listList_mono h1 (by omega)
  · wram_simp [hnf2₆, hF₆]
    exact (hdiv₅.mono_mem hm₆₅).mono (by omega)
  · wram_simp [hres₆, hF₆]
    exact hfil₆
  · wram_simp [hF₆]
    unfold ConsW.alloc at hF₃₅
    omega
  · wram_simp [hF₆]
    have hFA : (hb' :: rest).length + 1 ≤ FilterDvdW.alloc (hb' :: rest).length A.length S K := by
      unfold FilterDvdW.alloc; omega
    omega
  · wram_simp
    rw [hm₆₅ a (by unfold ConsW.alloc at hF₃₅; omega), hm₅x a ha]
  · wram_simp
    rw [g₆ pp (by decide) (by decide) (by decide), g₅ pp (by decide) (by decide) (by decide),
      hrg₄ pp, hpp]
  · wram_simp
    rw [g₆ beta (by decide) (by decide) (by decide),
      g₅ beta (by decide) (by decide) (by decide), hrg₄ beta, hbeta]
  · wram_simp
    rw [g₆ half (by decide) (by decide) (by decide),
      g₅ half (by decide) (by decide) (by decide), hrg₄ half, hhalf]

set_option maxHeartbeats 4000000 in
/-- **One pass of the third step of (3.5) on the word RAM.** For a state `s = (F₁, f₂, facs)` of
the third step on `f′` (`F₁` at `pF1`, `f₂` at `pf2`, `facs` at `pfacs`, below the frontier `F`)
satisfying the size invariant `SzInv p f′ s` with at most `S` factors found and `S` modular
factors, for `f′ | f₀` primitive and squarefree mod `p`, `p ≤ pBound` and the uniform size bound
`S` of `f₀`, the program leaves the state `step35 p s` in the same registers, within `time S`
instructions; the frontier stays in `[F, F + alloc S]`. Memory below `F`, the prime, the radix and
the half width are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 230) {f₀ f' : List ℤ} {p F S : ℕ} [Fact p.Prime]
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))}
    (hf₀ : (toPoly f₀).IsPrimitive) (hf' : (toPoly f').IsPrimitive)
    (hf'f₀ : toPoly f' ∣ toPoly f₀) (hlen : f'.length ≤ f₀.length)
    (hsq : Squarefree (polyMod p (toPoly f')))
    (hp : p ≤ pBound (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hs : SzInv p f' s) (hF1 : s.1.length ≤ S) (hN : s.2.2.length ≤ S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpp : x.regs pp = p) (hpF1 : IntListListAt w x.mem (x.regs pF1) s.1 F)
    (hpf2 : IntListAt w x.mem (x.regs pf2) s.2.1 F)
    (hpfacs : ZModListListAt w x.mem (x.regs pfacs) s.2.2 F)
    (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧
      IntListListAt w y.mem (y.regs pF1) (step35 p s).1 (y.regs frontier) ∧
      IntListAt w y.mem (y.regs pf2) (step35 p s).2.1 (y.regs frontier) ∧
      ZModListListAt w y.mem (y.regs pfacs) (step35 p s).2.2 (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pp = p ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨F1, f₂, facs⟩ := s
  have hLS := hS.L_le
  have hlen₂' : f₂.length ≤ f'.length := hs.len₂
  have hlen₂ : f₂.length ≤ f₀.length := hlen₂'.trans hlen
  obtain ⟨Pf2, hPf2⟩ : ∃ q, x.regs pf2 = q := ⟨_, rfl⟩
  rw [hPf2] at hpf2
  have hl2 : x.mem Pf2 = f₂.length := hpf2.2.1
  have hfit' := hfit
  unfold alloc at hfit'
  unfold program
  wram_exec [hPf2, hl2]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 230, r ≠ one → r ≠ zero → r ≠ lf2 → x₁.regs r = x.regs r := by
    intro r b₁ b₂ b₃; subst hx₁; wram_simp
  have hc1 := TrimZ.call_exec h13 (nb h13 lf2) (nb h13 frontier) (nb h13 tl) (nb h13 ld)
    (nb h13 dg) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x₁
    (rpa := pf2) (l := f₂) (f := F)
    (by rw [g₁ frontier (by decide) (by decide) (by decide), hfr])
    (by rw [em₁, g₁ pf2 (by decide) (by decide) (by decide), hPf2]; exact hpf2.toView)
    (by subst hx₁; wram_simp [hPf2, hl2]) (hfit'.of_le (by omega))
  wram_call hc1 with y₂ ⟨-, hdg₂, -, hF₂, hm₂, hout₂⟩
  have g₂ : ∀ r : Fin 230, 13 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dg → r ≠ frontier →
      y₂.regs r = x₁.regs r := fun r hr b₁ b₂ b₃ b₄ => hout₂ r (nb h13 r hr) b₁ b₂ b₃ b₄
  have hrg (r : Fin 230) (hr : 13 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dg := by decide) (b₄ : r ≠ frontier := by decide)
      (c₁ : r ≠ one := by decide) (c₂ : r ≠ zero := by decide) (c₃ : r ≠ lf2 := by decide) :
      y₂.regs r = x.regs r := by
    rw [g₂ r hr b₁ b₂ b₃ b₄, g₁ r c₁ c₂ c₃]
  have hone₂ : y₂.regs one = 1 := by
    rw [g₂ one (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have hzero₂ : y₂.regs zero = 0 := by
    rw [g₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have hlf2₂ : y₂.regs lf2 = f₂.length := by
    rw [g₂ lf2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp [hPf2, hl2]
  have hm₂x : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have hT0 : TrimZ.time f₂.length ≤ TrimZ.time S := by unfold TrimZ.time; omega
  by_cases hd0 : deg f₂ = 0
  · -- `deg f₂ = 0`: nothing to do
    have hst : step35 p (F1, f₂, facs) = (F1, f₂, facs) := by rw [step35, ite_eq_left hd0]
    rw [hst]
    wram_exec [hdg₂, hd0, hzero₂]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · unfold time; omega
    · wram_simp [hrg pF1, hF₂]
      exact listList_mono (hpF1.mono_mem hm₂x) (by omega)
    · wram_simp [hrg pf2, hPf2, hF₂]
      exact (hpf2.mono_mem hm₂x).mono (by omega)
    · wram_simp [hrg pfacs, hF₂]
      exact zmodList_mono (hpfacs.mono_mem hm₂x) (by omega)
    · wram_simp [hF₂]
      omega
    · wram_simp [hF₂]
      unfold alloc
      omega
    · wram_simp
      exact hm₂x a ha
    · wram_simp [hrg pp, hpp]
    · wram_simp [hrg beta, hbeta]
    · wram_simp [hrg half, hhalf]
  · obtain ⟨Pfacs, hPfacs⟩ : ∃ q, x.regs pfacs = q := ⟨_, rfl⟩
    have hPfacsF : Pfacs + facs.length < F := by
      rw [hPfacs] at hpfacs; have := hpfacs.1; simpa using this
    have hnf : y₂.mem Pfacs = facs.length := by
      rw [hm₂x _ (by omega)]
      rw [hPfacs] at hpfacs; have := hpfacs.2.1; simpa using this
    have hPf₂ : y₂.regs pfacs = Pfacs := by rw [hrg pfacs, hPfacs]
    cases facs with
    | nil =>
      -- no modular factor left: nothing to do
      have hst : step35 p (F1, f₂, []) = (F1, f₂, []) := by rw [step35, ite_eq_right hd0]
      rw [hst]
      have hnf0 : y₂.mem Pfacs = 0 := by rw [hnf]; rfl
      wram_exec [hdg₂, hzero₂, hPf₂, hnf0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
      · unfold time; omega
      · wram_simp [hrg pF1, hF₂]
        exact listList_mono (hpF1.mono_mem hm₂x) (by omega)
      · wram_simp [hrg pf2, hPf2, hF₂]
        exact (hpf2.mono_mem hm₂x).mono (by omega)
      · wram_simp [hPf₂, hF₂]
        rw [← hPfacs]
        exact zmodList_mono (hpfacs.mono_mem hm₂x) (by omega)
      · wram_simp [hF₂]
        omega
      · wram_simp [hF₂]
        unfold alloc
        omega
      · wram_simp
        exact hm₂x a ha
      · wram_simp [hrg pp, hpp]
      · wram_simp [hrg beta, hbeta]
      · wram_simp [hrg half, hhalf]
    | cons hb' rest =>
      -- the pass proper
      have hnf1 : y₂.mem Pfacs = rest.length + 1 := by rw [hnf]; rfl
      wram_exec [hdg₂, hzero₂, hPf₂, hnf1]
      refine WP.name fun x₃ hx₃ => ?_
      have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
      have g₃ : ∀ r : Fin 230, r ≠ nf → x₃.regs r = y₂.regs r := by
        intro r b; subst hx₃; wram_simp
      have hm := main_exec hw x₃ (f₀ := f₀) (f' := f') (p := p) (F := F + 2) (S := S)
        (F1 := F1) (f₂ := f₂) (hb' := hb') (rest := rest)
        hf₀ hf' hf'f₀ hlen hsq hp hS hs hF1 (by simpa using hN) hd0
        (by rw [g₃ beta (by decide), hrg beta, hbeta])
        (by rw [g₃ half (by decide), hrg half, hhalf])
        (by rw [g₃ frontier (by decide), hF₂]) (by rw [g₃ pp (by decide), hrg pp, hpp])
        (by rw [g₃ one (by decide), hone₂]) (by rw [g₃ lf2 (by decide), hlf2₂])
        (by rw [em₃, g₃ pF1 (by decide), hrg pF1]
            exact listList_mono (hpF1.mono_mem hm₂x) (by omega))
        (by rw [em₃, g₃ pf2 (by decide), hrg pf2, hPf2]
            exact (hpf2.mono_mem hm₂x).mono (by omega))
        (by rw [em₃, g₃ pfacs (by decide), hrg pfacs]
            exact zmodList_mono (hpfacs.mono_mem hm₂x) (by omega))
        (hfit'.of_le (by omega))
      wram_call hm with y ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨by unfold time; omega, h1, h2, h3, by omega, by unfold alloc; omega,
        fun a ha => by rw [h6 a (by omega), em₃, hm₂x a ha], h7, h8, h9⟩

end Step35W

end ShortestVectorLIP.WordRAM
