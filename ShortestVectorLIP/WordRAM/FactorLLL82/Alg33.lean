import ShortestVectorLIP.WordRAM.FactorLLL82.Alg31
import ShortestVectorLIP.WordRAM.FactorLLL82.Alg33Prep

/-!
# Algorithm (3.3) of [LLL82] on the word RAM

"Write `l = deg(h)`. If `l = n` then `h₀ = f`, and the algorithm stops. … Let `u` be the greatest
integer for which `l ≤ (n − 1)/2^u`. We perform algorithm (3.1) for each of the values
`m = [(n−1)/2^u], [(n−1)/2^{u−1}], …, [(n−1)/2], n − 1` in succession … but we stop as soon as for
one of these values of `m` algorithm (3.1) succeeds in determining `h₀`. If this does not occur
… `h₀ = f`" ([LLL82, (3.3)]). At Level F this is `Factoring.alg33 p f h`. This file computes it on
the word RAM: the degrees (`TrimZ`), the preparation `Alg33PrepW` (`|f|²`, `k`, the Hensel lift
`H`, `p^k`, `(p^k)^{2l}`), `u = ⌊log₂ ⌊(n − 1)/l⌋⌋` by halving, and the search over the values
`m_j = ⌊(n − 1)/2^{u − j}⌋ = (n − 1) >>> (u − j)` (`FacAlg.getElem_mSeq`) with one call of
`Alg31W` each, stopping at the first success. No numbered statement of the paper is proved here.

## The program

`Alg33W.program` (`209` registers; the callees in the bank `0, …, 179`).

## Costs

Under the hypotheses of `Factoring.sz_calls33_bound` and the uniform size bound
`FacBound n λ L S`: at most `S + 1` calls of `Alg31W` (`u + 1 ≤ n`), so the program runs within
`time S = 2 TrimZ.time S + Alg33PrepW.time S + (S + 1) (Alg31W.time S + 30) + 6 S + 100`
instructions.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace Alg33W

/-! ### The program -/

/-- Input: the list `f` (preserved). -/
abbrev pf2 : Fin 209 := 180
/-- Input: the list `h` (preserved). -/
abbrev ph : Fin 209 := 181
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 209 := 182
/-- The radix (preserved). -/
abbrev beta : Fin 209 := 183
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 209 := 184
/-- The frontier. -/
abbrev frontier : Fin 209 := 185
/-- Output: the address of `alg33 p f h`. -/
abbrev res : Fin 209 := 186
/-- The length of `f`. -/
abbrev lf2 : Fin 209 := 187
/-- The length of `h`. -/
abbrev lh : Fin 209 := 188
/-- Trimmed length (unused). -/
abbrev tl : Fin 209 := 189
/-- Leading coefficient (unused). -/
abbrev ld : Fin 209 := 190
/-- `n = deg f`. -/
abbrev dgf : Fin 209 := 191
/-- `l = deg h`. -/
abbrev dgh : Fin 209 := 192
/-- The address of `|f|²`. -/
abbrev pF : Fin 209 := 193
/-- `k`. -/
abbrev kk : Fin 209 := 194
/-- The address of the Hensel lift `H`. -/
abbrev pH : Fin 209 := 195
/-- The address of the integer `p^k`. -/
abbrev pq : Fin 209 := 196
/-- The address of `(p^k)^{2l}`. -/
abbrev pQ : Fin 209 := 197
/-- `n − 1`. -/
abbrev n1 : Fin 209 := 198
/-- `⌊(n − 1)/l⌋`, halved. -/
abbrev qq : Fin 209 := 199
/-- `u = ⌊log₂ ⌊(n − 1)/l⌋⌋`. -/
abbrev u : Fin 209 := 200
/-- `u + 1`, the number of values of `m`. -/
abbrev lim : Fin 209 := 201
/-- The index `j` of the value of `m`. -/
abbrev jj : Fin 209 := 202
/-- `u − j`. -/
abbrev ii : Fin 209 := 203
/-- `m_j`. -/
abbrev mm : Fin 209 := 204
/-- The flag of algorithm (3.1). -/
abbrev ok : Fin 209 := 205
/-- The result of algorithm (3.1). -/
abbrev r31 : Fin 209 := 206
/-- Constant one. -/
abbrev one : Fin 209 := 207
/-- Constant zero. -/
abbrev zero : Fin 209 := 208

/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 209 := by norm_num
/-- The bank of `Alg33PrepW`. -/
theorem h167 : 167 ≤ 209 := by norm_num
/-- The bank of `Alg31W`. -/
theorem h180 : 180 ≤ 209 := by norm_num

/-- A register at or above `180` is outside the bank of size `k ≤ 180`. -/
theorem nb {k : ℕ} (h : k ≤ 209) (hk : k ≤ 180) (j : Fin 209) (hj : 180 ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h (by omega) i

/-- One halving. -/
def halveBody : Code .standard 209 := ram[ qq ← qq >>> one; u ← u + one ]

/-- `u` by halving `⌊(n − 1)/l⌋`. -/
def halve : Code .standard 209 := ram[ while one < qq do [ ⟪halveBody⟫ ] ]

/-- One value of `m`: `m_j = (n − 1) >>> (u − j)`, algorithm (3.1), and on a success the result
and the end of the search. -/
def body : Code .standard 209 := ram[
  ii ← u - jj; mm ← n1 >>> ii;
  ⟪Alg31W.call h180 pH dgh pq pQ pF dgf mm beta half frontier ok r31⟫;
  if ok = one then [ res ← r31; jj ← lim ] else [ jj ← jj + one ] ]

/-- The search over the values of `m`. -/
def search : Code .standard 209 := ram[ while jj < lim do [ ⟪body⟫ ] ]

/-- The main part, for `l ≠ n`: the preparation, `u`, and the search (with the default `f`). -/
def main : Code .standard 209 := ram[
  ⟪Alg33PrepW.call h167 pf2 ph pp dgf dgh beta half frontier pF kk pH pq pQ⟫;
  n1 ← dgf - one; qq ← n1 / dgh; u ← zero;
  ⟪halve⟫;
  lim ← u + one; jj ← zero; res ← pf2;
  ⟪search⟫ ]

/-- **Algorithm (3.3) on the word RAM**: the degrees, and `f` if they agree, the main part
otherwise. -/
def program : Code .standard 209 := ram[
  one ← #1; zero ← #0; lf2 ← *pf2; lh ← *ph;
  ⟪TrimZ.call h13 pf2 lf2 frontier tl ld dgf⟫;
  ⟪TrimZ.call h13 ph lh frontier tl ld dgh⟫;
  if dgh = dgf then [ res ← pf2 ] else [ ⟪main⟫ ] ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ :=
  2 * TrimZ.time S + Alg33PrepW.time S + (S + 1) * (Alg31W.time S + 30) + 6 * S + 100

/-- The cells allocated in the uniform size bound `S`. -/
def alloc (S : ℕ) : ℕ :=
  Alg33PrepW.alloc S + (S + 1) * Alg31W.alloc S + 10

/-! ### The halving loop -/

/-- The invariant of the halving loop. -/
def HalveInv (q U : ℕ) (x y : Data 209) : Prop :=
  y.regs one = 1 ∧ y.mem = x.mem ∧ (∀ r : Fin 209, r ≠ qq → r ≠ u → y.regs r = x.regs r) ∧
    y.regs qq ≤ q ∧ y.regs u + Nat.log 2 (y.regs qq) = U + Nat.log 2 q ∧
    y.regs u ≤ U + Nat.log 2 q

/-- **One halving** keeps the invariant and halves `qq`. -/
theorem halve_step {w q U : ℕ} {x : Data 209} (hfit : Fits w (U + q)) (y : Data 209)
    (hI : HalveInv q U x y) (hc : 1 < y.regs qq) :
    ∃ z, ExecWithin w halveBody y z 2 ∧ HalveInv q U x z ∧ z.regs qq < y.regs qq := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hI
  obtain ⟨Q, hQ⟩ : ∃ v, y.regs qq = v := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ v, y.regs u = v := ⟨_, rfl⟩
  rw [hQ] at h₄ h₅ hc
  rw [hV] at h₅ h₆
  have hlog := FacAlg.log_two_div_two (show 2 ≤ Q by omega)
  have hlogq : Nat.log 2 q ≤ q := Nat.log_le_self 2 q
  have hfq : Fits w (Q >>> 1) := hfit.of_le (by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega)
  have hfu : Fits w (V + 1) := hfit.of_le (by omega)
  unfold halveBody
  wram_exec [hQ, h₁, hV]
  refine ⟨⟨?_, ?_, fun r b₁ b₂ => ?_, ?_, ?_, ?_⟩, ?_⟩
  · wram_simp [h₁]
  · wram_simp [h₂]
  · wram_simp
    exact h₃ r b₁ b₂
  · wram_simp
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    omega
  · wram_simp
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    omega
  · wram_simp
    omega
  · wram_simp
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    omega

/-- **The halving loop** computes `u + ⌊log₂ q⌋` from `qq = q`, within `4 q + 2` instructions,
changing only `qq` and `u`. -/
theorem halve_exec {w : ℕ} (x : Data 209) {q : ℕ} (hq : x.regs qq = q) (hone : x.regs one = 1)
    (hfit : Fits w (x.regs u + q)) :
    ∃ y, ExecWithin w halve x y (4 * q + 2) ∧ y.regs u = x.regs u + Nat.log 2 q ∧
      y.mem = x.mem ∧ ∀ r : Fin 209, r ≠ qq → r ≠ u → y.regs r = x.regs r := by
  obtain ⟨U, hU⟩ : ∃ U, x.regs u = U := ⟨_, rfl⟩
  rw [hU] at hfit ⊢
  have hI : HalveInv q U x x := ⟨hone, rfl, fun _ _ _ => rfl, by omega, by rw [hU, hq], by omega⟩
  unfold halve
  obtain ⟨y, hy, hIy, hc⟩ := ExecWithin.loop_invariant (w := w) (T := 2)
    (cond := .lt one qq) (body := halveBody) (HalveInv q U x) (fun y => y.regs qq)
    (fun y hIy hc => by
      have h₁ := hIy.1
      simp only [Cond.holds_lt, h₁] at hc
      exact halve_step hfit y hIy hc) hI
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hIy
  simp only [Cond.holds_lt, h₁, not_lt] at hc
  have h0 : Nat.log 2 (y.regs qq) = 0 := Nat.log_of_lt (by omega)
  refine ⟨y, hy.mono ?_, by rw [h0] at h₅; omega, h₂, h₃⟩
  rw [hq]
  omega

/-! ### The search over the values of `m` -/

/-- The invariant of the search: the fixed registers and data, the frontier at most `j E` above
`F₀`, and either no success among the first `j` values (the default `f` in `res`) or the end of the
search with the answer `A` in `res`. -/
def SearchInv (w : ℕ) (x₀ : Data 209) (F₀ E U : ℕ) (ms : List ℕ) (g : ℕ → Option (List ℤ))
    (A : List ℤ) (y : Data 209) : Prop :=
  (∀ r : Fin 209, 180 ≤ r.val → r ≠ jj → r ≠ ii → r ≠ mm → r ≠ ok → r ≠ r31 → r ≠ res →
    r ≠ frontier → y.regs r = x₀.regs r) ∧
  y.regs jj ≤ U + 1 ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + y.regs jj * E ∧
  (∀ a < F₀, y.mem a = x₀.mem a) ∧
  ((y.regs res = x₀.regs pf2 ∧ ∀ j (hj : j < ms.length), j < y.regs jj → g ms[j] = none) ∨
    (y.regs jj = U + 1 ∧ IntListAt w y.mem (y.regs res) A (y.regs frontier)))

set_option maxHeartbeats 4000000 in
/-- **One value of `m`** keeps the invariant of the search and decreases `u + 1 − j`. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 209} {f₀ f h H : List ℤ}
    {p k S F₀ : ℕ} [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀) (hdeg : deg f ≤ deg f₀)
    (HH : LLLHyp p k (toPoly f) (toPoly H)) (h0 : IsH0 p (toPoly f) (toPoly H) h₀)
    (hdegH : deg H = deg h)
    (hseq : ∀ m ∈ mSeq (deg f) (deg h), deg H ≤ m ∧ m + 1 ≤ deg f ∧
      2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
        (p ^ k) ^ (2 * deg H))
    (hHb : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hpH : IntListAt w x₀.mem (x₀.regs pH) H F₀) (hdgh : x₀.regs dgh = deg h)
    (hq : IntAt w x₀.mem (x₀.regs pq) ((p : ℤ) ^ k) F₀)
    (hQ : NatAt w x₀.mem (x₀.regs pQ) ((p ^ k) ^ (2 * deg H)) F₀)
    (hF : NatAt w x₀.mem (x₀.regs pF) (listNormSq f) F₀) (hdgf : x₀.regs dgf = deg f)
    (hn1 : x₀.regs n1 = deg f - 1) (hu : x₀.regs u = Nat.log 2 ((deg f - 1) / deg h))
    (hlim : x₀.regs lim = Nat.log 2 ((deg f - 1) / deg h) + 1) (hone : x₀.regs one = 1)
    (hfit : Fits w (F₀ + (Nat.log 2 ((deg f - 1) / deg h) + 1) * Alg31W.alloc S))
    (y : Data 209)
    (hy : SearchInv w x₀ F₀ (Alg31W.alloc S) (Nat.log 2 ((deg f - 1) / deg h))
      (mSeq (deg f) (deg h)) (fun m => alg31 p k f H m)
      (((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f) y)
    (hc : y.regs jj < y.regs lim) :
    ∃ z, ExecWithin w body y z (Alg31W.time S + 22) ∧
      SearchInv w x₀ F₀ (Alg31W.alloc S) (Nat.log 2 ((deg f - 1) / deg h))
        (mSeq (deg f) (deg h)) (fun m => alg31 p k f H m)
        (((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f) z ∧
      z.regs lim - z.regs jj < y.regs lim - y.regs jj := by
  obtain ⟨hreg, hjU, hFlo, hFhi, hmem, hcase⟩ := hy
  set U := Nat.log 2 ((deg f - 1) / deg h) with hU
  set ms := mSeq (deg f) (deg h) with hms
  set A := ((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f with hA
  have hlenms : ms.length = U + 1 := FacAlg.length_mSeq _ _
  have rg (r : Fin 209) (hr : 180 ≤ r.val := by decide) (b₁ : r ≠ jj := by decide)
      (b₂ : r ≠ ii := by decide) (b₃ : r ≠ mm := by decide) (b₄ : r ≠ ok := by decide)
      (b₅ : r ≠ r31 := by decide) (b₆ : r ≠ res := by decide)
      (b₇ : r ≠ frontier := by decide) : y.regs r = x₀.regs r :=
    hreg r hr b₁ b₂ b₃ b₄ b₅ b₆ b₇
  rw [rg lim, hlim] at hc
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hc hjU hFhi hcase
  obtain ⟨Fy, hFy⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  rw [hFy] at hFlo hFhi hcase
  -- we are still searching
  have hsearch : y.regs res = x₀.regs pf2 ∧ ∀ j' (hj' : j' < ms.length), j' < j →
      alg31 p k f H ms[j'] = none := by
    rcases hcase with h | h
    · exact h
    · omega
  have hjms : j < ms.length := by omega
  set m := ms[j] with hm
  have hmval : m = (deg f - 1) >>> (U - j) := by
    rw [hm, FacAlg.getElem_mSeq, Nat.shiftRight_eq_div_pow]
  obtain ⟨hHm, hm1, h214⟩ := hseq m (List.getElem_mem hjms)
  have hnS := hS.n_le
  have hUS : U + 1 ≤ S := by
    have := Nat.log_le_self 2 ((deg f - 1) / deg h)
    have := Nat.div_le_self (deg f - 1) (deg h)
    omega
  have hpos : U + 1 ≤ (U + 1) * Alg31W.alloc S :=
    Nat.le_mul_of_pos_right (U + 1) (show 0 < Alg31W.alloc S by unfold Alg31W.alloc; omega)
  have hfU : Fits w (U - j) := hfit.of_le (by omega)
  have hSA : S ≤ Alg31W.alloc S := by
    have h1 : S ≤ (S + 1) * (S + 1) := by nlinarith
    unfold Alg31W.alloc LatBasisW.alloc
    omega
  have hAU : Alg31W.alloc S ≤ (U + 1) * Alg31W.alloc S := Nat.le_mul_of_pos_left _ (by omega)
  have hfm : Fits w ((deg f - 1) >>> (U - j)) := hfit.of_le (by
    rw [Nat.shiftRight_eq_div_pow]
    have := Nat.div_le_self (deg f - 1) (2 ^ (U - j))
    omega)
  have hmemy : ∀ a < F₀, y.mem a = x₀.mem a := hmem
  unfold body
  wram_exec [rg u, hu, hj, rg n1, hn1]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 209, r ≠ ii → r ≠ mm → x₁.regs r = y.regs r := by
    intro r b₁ b₂; subst hx₁; wram_simp
  have hmm₁ : x₁.regs mm = m := by
    subst hx₁; wram_simp [rg u, hu, hj, rg n1, hn1]; rw [hmval]
  have hm₁x : ∀ a < F₀, x₁.mem a = x₀.mem a := fun a ha => by rw [em₁, hmemy a ha]
  have hc5 := Alg31W.call_exec h180 (nb h180 le_rfl dgh) (nb h180 le_rfl pq) (nb h180 le_rfl pQ)
    (nb h180 le_rfl pF) (nb h180 le_rfl dgf) (nb h180 le_rfl mm) (nb h180 le_rfl beta)
    (nb h180 le_rfl half) (nb h180 le_rfl frontier) (nb h180 le_rfl ok) (nb h180 le_rfl r31)
    (by decide) (by decide) (by decide) hw x₁ (rh := pH) (f₀ := f₀) (f := f) (h := H) (p := p)
    (k := k) (m := m) (F := Fy) (S := S) hf₀ hff₀ HH h0 hHm (by omega) h214 hHb hpk hS
    (by rw [g₁ beta (by decide) (by decide), rg beta, hbeta])
    (by rw [g₁ half (by decide) (by decide), rg half, hhalf])
    (by rw [g₁ frontier (by decide) (by decide), hFy])
    (by rw [em₁, g₁ pH (by decide) (by decide), rg pH]
        exact (hpH.mono_mem hmemy).mono hFlo)
    (by rw [g₁ dgh (by decide) (by decide), rg dgh, hdgh, hdegH])
    (by rw [em₁, g₁ pq (by decide) (by decide), rg pq]; exact (hq.mono_mem hmemy).mono hFlo)
    (by rw [em₁, g₁ pQ (by decide) (by decide), rg pQ]; exact (hQ.mono_mem hmemy).mono hFlo)
    (by rw [em₁, g₁ pF (by decide) (by decide), rg pF]; exact (hF.mono_mem hmemy).mono hFlo)
    (by rw [g₁ dgf (by decide) (by decide), rg dgf, hdgf]) hmm₁
    (hfit.of_le (by
      have : (j + 1) * Alg31W.alloc S ≤ (U + 1) * Alg31W.alloc S :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega))
  wram_call hc5 with y₂ ⟨hok₂, hres₂, hF₂lo, hF₂hi, hm₂, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂e] at hF₂lo hF₂hi hres₂
  have g₂ : ∀ r : Fin 209, 180 ≤ r.val → r ≠ ok → r ≠ r31 → r ≠ frontier →
      y₂.regs r = x₁.regs r := fun r hr b₁ b₂ b₃ => hout₂ r (nb h180 le_rfl r hr) b₁ b₂ b₃
  have hone₂ : y₂.regs one = 1 := by
    rw [g₂ one (by decide) (by decide) (by decide) (by decide), g₁ one (by decide) (by decide),
      rg one, hone]
  have hm₂x : ∀ a < F₀, y₂.mem a = x₀.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁x a ha]
  -- the frontier after the call
  have hF₂j : F₂ ≤ F₀ + (j + 1) * Alg31W.alloc S := by rw [Nat.succ_mul]; omega
  -- registers kept
  have hkeep (r : Fin 209) (hr : 180 ≤ r.val) (b₁ : r ≠ jj) (b₂ : r ≠ ii) (b₃ : r ≠ mm)
      (b₄ : r ≠ ok) (b₅ : r ≠ r31) (b₆ : r ≠ res) (b₇ : r ≠ frontier) :
      y₂.regs r = x₀.regs r := by
    rw [g₂ r hr b₄ b₅ b₇, g₁ r b₂ b₃, hreg r hr b₁ b₂ b₃ b₄ b₅ b₆ b₇]
  by_cases hsome : (alg31 p k f H m).isSome = true
  · -- success: the answer, and the end of the search
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
    have hok : y₂.regs ok = 1 := by rw [hok₂, ite_eq_left hsome]
    have hlim₂ : y₂.regs lim = U + 1 := by
      rw [hkeep lim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hlim]
    have hfA : A = r := by
      rw [hA, FacAlg.findSome?_eq_drop _ _ j (fun i hi hij => hsearch.2 i hi hij),
        FacAlg.findSome?_drop_of_some _ _ hjms hr]
      rfl
    wram_exec [hok, hone₂, hlim₂]
    have hylim : y.regs lim = U + 1 := by rw [rg lim, hlim]
    refine ⟨?_, ?_⟩
    · refine ⟨fun r' hr' b₁ b₂ b₃ b₄ b₅ b₆ b₇ => ?_, ?_, ?_, ?_, fun a ha => ?_, Or.inr ⟨?_, ?_⟩⟩
      · wram_simp
        exact hkeep r' hr' b₁ b₂ b₃ b₄ b₅ b₆ b₇
      · wram_simp
        exact le_rfl
      · wram_simp
        omega
      · wram_simp
        have : (j + 1) * Alg31W.alloc S ≤ (U + 1) * Alg31W.alloc S :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · wram_simp
        exact hm₂x a ha
      · wram_simp
      · wram_simp
        rw [hfA, hF₂e]
        exact hres₂ r hr
    · wram_simp
      omega
  · -- failure: the next value
    have hnone : alg31 p k f H m = none := by
      cases h' : alg31 p k f H m with
      | none => rfl
      | some r => rw [h'] at hsome; exact absurd rfl hsome
    have hok : y₂.regs ok = 0 := by rw [hok₂, ite_eq_right hsome]
    have hj₂ : y₂.regs jj = j := by
      rw [g₂ jj (by decide) (by decide) (by decide) (by decide), g₁ jj (by decide) (by decide),
        hj]
    have hres₂' : y₂.regs res = x₀.regs pf2 := by
      rw [g₂ res (by decide) (by decide) (by decide) (by decide), g₁ res (by decide) (by decide),
        hsearch.1]
    have hlim₂ : y₂.regs lim = U + 1 := by
      rw [hkeep lim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hlim]
    have hfj : Fits w (j + 1) := hfit.of_le (by omega)
    have hylim : y.regs lim = U + 1 := by rw [rg lim, hlim]
    wram_exec [hok, hone₂, hj₂]
    refine ⟨?_, ?_⟩
    · refine ⟨fun r' hr' b₁ b₂ b₃ b₄ b₅ b₆ b₇ => ?_, ?_, ?_, ?_, fun a ha => ?_,
        Or.inl ⟨?_, fun j' hj' hj'j => ?_⟩⟩
      · wram_simp
        exact hkeep r' hr' b₁ b₂ b₃ b₄ b₅ b₆ b₇
      · wram_simp
        omega
      · wram_simp
        omega
      · wram_simp
        omega
      · wram_simp
        exact hm₂x a ha
      · wram_simp
        exact hres₂'
      · wram_simp at hj'j
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj'j with h' | rfl
        · exact hsearch.2 j' hj' h'
        · exact hnone
    · wram_simp
      rw [hlim₂]
      omega

set_option maxHeartbeats 2000000 in
/-- **The search** over the values of `m`: the first success of algorithm (3.1), or `f`, within
`(u + 1) (Alg31W.time S + 24) + 2` instructions and `(u + 1) Alg31W.alloc S` cells. -/
theorem search_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 209) {f₀ f h H : List ℤ}
    {p k S F₀ : ℕ} [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀) (hdeg : deg f ≤ deg f₀)
    (HH : LLLHyp p k (toPoly f) (toPoly H)) (h0 : IsH0 p (toPoly f) (toPoly H) h₀)
    (hdegH : deg H = deg h)
    (hseq : ∀ m ∈ mSeq (deg f) (deg h), deg H ≤ m ∧ m + 1 ≤ deg f ∧
      2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
        (p ^ k) ^ (2 * deg H))
    (hHb : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hfr : x₀.regs frontier = F₀) (hpf : IntListAt w x₀.mem (x₀.regs pf2) f F₀)
    (hpH : IntListAt w x₀.mem (x₀.regs pH) H F₀) (hdgh : x₀.regs dgh = deg h)
    (hq : IntAt w x₀.mem (x₀.regs pq) ((p : ℤ) ^ k) F₀)
    (hQ : NatAt w x₀.mem (x₀.regs pQ) ((p ^ k) ^ (2 * deg H)) F₀)
    (hF : NatAt w x₀.mem (x₀.regs pF) (listNormSq f) F₀) (hdgf : x₀.regs dgf = deg f)
    (hn1 : x₀.regs n1 = deg f - 1) (hu : x₀.regs u = Nat.log 2 ((deg f - 1) / deg h))
    (hlim : x₀.regs lim = Nat.log 2 ((deg f - 1) / deg h) + 1) (hone : x₀.regs one = 1)
    (hjj : x₀.regs jj = 0) (hres : x₀.regs res = x₀.regs pf2)
    (hfit : Fits w (F₀ + (Nat.log 2 ((deg f - 1) / deg h) + 1) * Alg31W.alloc S)) :
    ∃ y, ExecWithin w search x₀ y
        ((Nat.log 2 ((deg f - 1) / deg h) + 1) * (Alg31W.time S + 24) + 2) ∧
      IntListAt w y.mem (y.regs res)
        (((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f) (y.regs frontier) ∧
      F₀ ≤ y.regs frontier ∧
      y.regs frontier ≤ F₀ + (Nat.log 2 ((deg f - 1) / deg h) + 1) * Alg31W.alloc S ∧
      (∀ a < F₀, y.mem a = x₀.mem a) ∧
      ∀ r : Fin 209, 180 ≤ r.val → r ≠ jj → r ≠ ii → r ≠ mm → r ≠ ok → r ≠ r31 → r ≠ res →
        r ≠ frontier → y.regs r = x₀.regs r := by
  set U := Nat.log 2 ((deg f - 1) / deg h) with hU
  set ms := mSeq (deg f) (deg h) with hms
  set g : ℕ → Option (List ℤ) := fun m => alg31 p k f H m with hg
  set A := (ms.findSome? g).getD f with hA
  have hlenms : ms.length = U + 1 := FacAlg.length_mSeq _ _
  have hI0 : SearchInv w x₀ F₀ (Alg31W.alloc S) U ms g A x₀ :=
    ⟨fun _ _ _ _ _ _ _ _ _ => rfl, by omega, by omega, by rw [hjj, hfr]; omega,
      fun _ _ => rfl, Or.inl ⟨hres, fun j _ hj => by omega⟩⟩
  unfold search
  obtain ⟨y, hy, hIy, hc⟩ := ExecWithin.loop_invariant (w := w) (T := Alg31W.time S + 22)
    (cond := .lt jj lim) (body := body) (SearchInv w x₀ F₀ (Alg31W.alloc S) U ms g A)
    (fun y => y.regs lim - y.regs jj)
    (fun y hIy hc => body_step hw hf₀ hff₀ hdeg HH h0 hdegH hseq hHb hpk hS hbeta hhalf hpH
      hdgh hq hQ hF hdgf hn1 hu hlim hone hfit y hIy (by simpa only [Cond.holds_lt] using hc))
    hI0
  obtain ⟨hreg, hjU, hFlo, hFhi, hmem, hcase⟩ := hIy
  have hylim : y.regs lim = U + 1 := by
    rw [hreg lim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hlim]
  simp only [Cond.holds_lt, hylim, not_lt] at hc
  have hjend : y.regs jj = U + 1 := by omega
  rw [hjend] at hFhi
  refine ⟨y, hy.mono ?_, ?_, hFlo, hFhi, hmem, hreg⟩
  · rw [hlim, hjj, Nat.sub_zero, show Alg31W.time S + 22 + 2 = Alg31W.time S + 24 by omega]
  · rcases hcase with ⟨hres', hnone⟩ | ⟨-, hans⟩
    · -- no success: the answer is `f`
      have hfs : ms.findSome? g = none := by
        rw [FacAlg.findSome?_eq_drop g ms ms.length (fun i hi _ => hnone i hi (by omega)),
          List.drop_length]
        rfl
      have hAf : A = f := by rw [hA, hfs]; rfl
      rw [hAf, hres']
      exact (hpf.mono_mem hmem).mono hFlo
    · exact hans

set_option maxHeartbeats 4000000 in
/-- **The main part of algorithm (3.3)**, for `deg h ≠ deg f`: the preparation, `u`, and the
search. -/
theorem main_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 209) {f₀ f h : List ℤ} {p F S : ℕ}
    [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hf : (toPoly f).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀)
    (hlen : f.length ≤ f₀.length) (hp : p ≤ pBound (deg f₀) (Nat.log 2 (normOne f₀)))
    (H1 : LLLHyp p 1 (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hhp : ∀ a ∈ h, 0 ≤ a ∧ a < (p : ℤ)) (hhlen : h.length ≤ deg f₀ + 1)
    (hneq : deg h ≠ deg f) (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpp : x.regs pp = p) (hdgf : x.regs dgf = deg f) (hdgh : x.regs dgh = deg h)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hpf : IntListAt w x.mem (x.regs pf2) f F) (hph : IntListAt w x.mem (x.regs ph) h F)
    (hfit : Fits w (F + (Alg33PrepW.alloc S + (S + 1) * Alg31W.alloc S))) :
    ∃ y, ExecWithin w main x y
        (Alg33PrepW.time S + 14 + 4 * S + 20 + (S + 1) * (Alg31W.time S + 24) + 10) ∧
      IntListAt w y.mem (y.regs res) (alg33 p f h) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + (Alg33PrepW.alloc S + (S + 1) * Alg31W.alloc S) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pf2 = x.regs pf2 ∧ y.regs ph = x.regs ph ∧
      y.regs pp = p ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  -- Level-F facts
  have hf0 : toPoly f₀ ≠ 0 := hf₀.ne_zero
  have hdeg : deg f ≤ deg f₀ := by rw [deg_eq, deg_eq]; exact natDegree_le_of_dvd hff₀ hf0
  have hcalls := sz_calls33_bound hf₀ hf hff₀ hlen hp H1 h0 hhp hhlen
  set k := leastK p (deg h) (bound33 (deg f) (listNormSq f)) with hk
  have hcb : CallBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length
      (LLLCall.hensel p f h (henselCofactor p f h) k) :=
    hcalls _ (by rw [calls33, ite_eq_right hneq]; exact List.mem_cons_self)
  have hpk : Nat.log 2 (p ^ k) ≤ pkBits (deg f₀) (Nat.log 2 (normOne f₀)) := hcb.2.2.1
  have hl' : (toPoly h).natDegree = deg h := (deg_eq h).symm
  have hl0 : 1 ≤ deg h := hl' ▸ H1.natDegree_h_pos
  have hln : deg h ≤ deg f := (deg_eq f) ▸ hl' ▸ H1.natDegree_h_le
  have hh : (toPoly h).Monic := H1.monic
  have hmodh : toPoly (toZMod p h) = polyMod p (toPoly h) := toPoly_toZMod p h
  have hmodf : toPoly (toZMod p f) = polyMod p (toPoly f) := toPoly_toZMod p f
  have hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly (henselCofactor p f h) :=
    henselCofactor_spec (by rw [hmodh]; exact hh.map _) (by rw [hmodh, hmodf]; exact H1.dvd_mod_p)
  have hcop := hensel_isCoprime_of_irreducible hfac H1.irreducible H1.sq_not_dvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hk1, hkB, -, -⟩ := leastK_spec hp2 hl0 (bound33 (deg f) (listNormSq f))
  rw [← hk] at hk1 hkB
  obtain ⟨HH, h0', hseq, hHb⟩ := sz_alg33_setup hf H1 h0 hneq hk1 hkB
  set H := (henselLift p f h (henselCofactor p f h) k).1 with hHdef
  have hdegH : deg H = deg h := by
    rw [deg_eq, deg_eq, hHdef, henselLift_natDegree hk1 hh hfac hcop]
  have hnS := hS.n_le
  have hU : Nat.log 2 ((deg f - 1) / deg h) + 1 ≤ S + 1 := by
    have := Nat.log_le_self 2 ((deg f - 1) / deg h)
    have := Nat.div_le_self (deg f - 1) (deg h)
    omega
  have hAU : (Nat.log 2 ((deg f - 1) / deg h) + 1) * Alg31W.alloc S ≤ (S + 1) * Alg31W.alloc S :=
    Nat.mul_le_mul_right _ hU
  have hTU : (Nat.log 2 ((deg f - 1) / deg h) + 1) * (Alg31W.time S + 24) ≤
      (S + 1) * (Alg31W.time S + 24) := Nat.mul_le_mul_right _ hU
  have hpr0 : 4 * S * S ≤ Alg33PrepW.alloc S := by unfold Alg33PrepW.alloc; omega
  have hSle : S ≤ Alg33PrepW.alloc S := by unfold Alg33PrepW.alloc; omega
  unfold main
  -- the preparation
  have hc1 := Alg33PrepW.call_exec h167 (nb h167 (by norm_num) ph) (nb h167 (by norm_num) pp)
    (nb h167 (by norm_num) dgf) (nb h167 (by norm_num) dgh) (nb h167 (by norm_num) beta)
    (nb h167 (by norm_num) half) (nb h167 (by norm_num) frontier) (nb h167 (by norm_num) pF)
    (nb h167 (by norm_num) kk) (nb h167 (by norm_num) pH) (nb h167 (by norm_num) pq)
    (nb h167 (by norm_num) pQ) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hw x (rf := pf2) (f₀ := f₀) (f := f) (h' := h)
    (p := p) (F := F) (S := S) hf₀ hff₀ hdeg hh hfac hcop hcb hS hbeta hhalf hfr hpp hdgf hdgh
    hpf hph (hfit.of_le (by omega))
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call hc1 with y₁ ⟨hk₁, hF₁, hH₁, hq₁, hQ₁, hF₁lo, hF₁hi, hm₁, hout₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁e] at hF₁ hH₁ hq₁ hQ₁ hF₁lo hF₁hi
  have g₁ : ∀ r : Fin 209, 180 ≤ r.val → r ≠ pF → r ≠ kk → r ≠ pH → r ≠ pq → r ≠ pQ →
      r ≠ frontier → y₁.regs r = x.regs r := fun r hr b₁ b₂ b₃ b₄ b₅ b₆ =>
    hout₁ r (nb h167 (by norm_num) r hr) b₁ b₂ b₃ b₄ b₅ b₆
  have rg₁ (r : Fin 209) (hr : 180 ≤ r.val := by decide) (b₁ : r ≠ pF := by decide)
      (b₂ : r ≠ kk := by decide) (b₃ : r ≠ pH := by decide) (b₄ : r ≠ pq := by decide)
      (b₅ : r ≠ pQ := by decide) (b₆ : r ≠ frontier := by decide) : y₁.regs r = x.regs r :=
    g₁ r hr b₁ b₂ b₃ b₄ b₅ b₆
  have hfn : Fits w (deg f - 1) := hfit.of_le (by omega)
  have hfq : Fits w ((deg f - 1) / deg h) := hfit.of_le (by
    have := Nat.div_le_self (deg f - 1) (deg h); omega)
  wram_exec [rg₁ dgf, hdgf, rg₁ one, hone, rg₁ dgh, hdgh, rg₁ zero, hzero]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 209, r ≠ n1 → r ≠ qq → r ≠ u → x₂.regs r = y₁.regs r := by
    intro r b₁ b₂ b₃; subst hx₂; wram_simp
  -- `u`
  have hhv := halve_exec (w := w) x₂ (q := (deg f - 1) / deg h)
    (by subst hx₂; wram_simp [rg₁ dgf, hdgf, rg₁ one, hone, rg₁ dgh, hdgh])
    (by rw [g₂ one (by decide) (by decide) (by decide), rg₁ one, hone])
    (by have h' : x₂.regs u = 0 := by subst hx₂; wram_simp [rg₁ zero, hzero]
        rw [h']; simpa using hfq)
  wram_call hhv with x₃ ⟨hu₃, hm₃, hg₃⟩
  have hu₃' : x₃.regs u = Nat.log 2 ((deg f - 1) / deg h) := by
    rw [hu₃]
    have h' : x₂.regs u = 0 := by subst hx₂; wram_simp [rg₁ zero, hzero]
    rw [h', Nat.zero_add]
  have hA0 : 1 ≤ Alg31W.alloc S := by unfold Alg31W.alloc; omega
  have hA1 : Alg31W.alloc S ≤ (S + 1) * Alg31W.alloc S := Nat.le_mul_of_pos_left _ (by omega)
  have hfu : Fits w (Nat.log 2 ((deg f - 1) / deg h) + 1) := hfit.of_le (by omega)
  have hone₃ : x₃.regs one = 1 := by
    rw [hg₃ one (by decide) (by decide), g₂ one (by decide) (by decide) (by decide), rg₁ one,
      hone]
  have hzero₃ : x₃.regs zero = 0 := by
    rw [hg₃ zero (by decide) (by decide), g₂ zero (by decide) (by decide) (by decide), rg₁ zero,
      hzero]
  wram_exec [hu₃', hone₃]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin 209, r ≠ lim → r ≠ jj → r ≠ res → x₄.regs r = x₃.regs r := by
    intro r b₁ b₂ b₃; subst hx₄; wram_simp
  -- registers at the start of the search
  have rg₄ (r : Fin 209) (b₁ : r ≠ lim := by decide) (b₂ : r ≠ jj := by decide)
      (b₃ : r ≠ res := by decide) (b₄ : r ≠ qq := by decide) (b₅ : r ≠ u := by decide)
      (b₆ : r ≠ n1 := by decide) : x₄.regs r = y₁.regs r := by
    rw [g₄ r b₁ b₂ b₃, hg₃ r b₄ b₅, g₂ r b₆ b₄ b₅]
  have hm₄ : ∀ a, x₄.mem a = y₁.mem a := fun a => by rw [em₄, hm₃, em₂]
  have hm₄eq : x₄.mem = y₁.mem := funext hm₄
  have hS₄ := search_exec hw x₄ (f₀ := f₀) (f := f) (h := h) (H := H) (p := p) (k := k) (S := S)
    (F₀ := F₁) hf₀ hff₀ hdeg HH h0' hdegH hseq hHb hpk hS
    (by rw [rg₄ beta, rg₁ beta, hbeta]) (by rw [rg₄ half, rg₁ half, hhalf])
    (by rw [rg₄ frontier, hF₁e])
    (by rw [hm₄eq, rg₄ pf2, rg₁ pf2]; exact (hpf.mono_mem hm₁).mono hF₁lo)
    (by rw [hm₄eq, rg₄ pH]; exact hH₁)
    (by rw [rg₄ dgh, rg₁ dgh, hdgh])
    (by rw [hm₄eq, rg₄ pq]; exact hq₁)
    (by rw [hm₄eq, rg₄ pQ, hdegH]; exact hQ₁)
    (by rw [hm₄eq, rg₄ pF]; exact hF₁)
    (by rw [rg₄ dgf, rg₁ dgf, hdgf])
    (by rw [g₄ n1 (by decide) (by decide) (by decide), hg₃ n1 (by decide) (by decide)]
        subst hx₂; wram_simp [rg₁ dgf, hdgf, rg₁ one, hone])
    (by rw [g₄ u (by decide) (by decide) (by decide), hu₃'])
    (by subst hx₄; wram_simp [hu₃', hone₃])
    (by rw [rg₄ one, rg₁ one, hone])
    (by subst hx₄; wram_simp [hzero₃])
    (by have h' : x₄.regs res = x₃.regs pf2 := by subst hx₄; wram_simp
        rw [h', g₄ pf2 (by decide) (by decide) (by decide)])
    (hfit.of_le (by omega))
  wram_call hS₄ with y ⟨hans, hFylo, hFyhi, hmy, hregy⟩
  have halg : alg33 p f h =
      ((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f := by
    rw [alg33, ite_eq_right hneq]
  have hqS : (deg f - 1) / deg h ≤ S := by
    have := Nat.div_le_self (deg f - 1) (deg h); omega
  refine ⟨by omega, by rw [halg]; exact hans, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hmy a (by omega), hm₄ a, hm₁ a ha]
  · rw [hregy pf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), rg₄ pf2, rg₁ pf2]
  · rw [hregy ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), rg₄ ph, rg₁ ph]
  · rw [hregy pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), rg₄ pp, rg₁ pp, hpp]
  · rw [hregy beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), rg₄ beta, rg₁ beta, hbeta]
  · rw [hregy half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), rg₄ half, rg₁ half, hhalf]

set_option maxHeartbeats 2000000 in
/-- **Algorithm (3.3) on the word RAM.** For lists `f` (`IntListAt` at `pf2`) and `h` (at `ph`)
below the frontier `F` and a prime `p` in `pp`, under the hypotheses of
`Factoring.sz_calls33_bound` for the input `f₀` of algorithm (3.5) and the uniform size bound
`FacBound n λ L S`, the program leaves in `res` the address of `alg33 p f h`, within `time S`
instructions; the frontier stays in `[F, F + alloc S]`. Memory below `F` and the inputs are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 209) {f₀ f h : List ℤ} {p F S : ℕ}
    [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hf : (toPoly f).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀)
    (hlen : f.length ≤ f₀.length) (hp : p ≤ pBound (deg f₀) (Nat.log 2 (normOne f₀)))
    (H1 : LLLHyp p 1 (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hhp : ∀ a ∈ h, 0 ≤ a ∧ a < (p : ℤ)) (hhlen : h.length ≤ deg f₀ + 1)
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpp : x.regs pp = p) (hpf : IntListAt w x.mem (x.regs pf2) f F)
    (hph : IntListAt w x.mem (x.regs ph) h F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧
      IntListAt w y.mem (y.regs res) (alg33 p f h) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pf2 = x.regs pf2 ∧ y.regs ph = x.regs ph ∧ y.regs pp = p ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hLS := hS.L_le
  have hnS := hS.n_le
  have hT1 : TrimZ.time f.length ≤ TrimZ.time S := by unfold TrimZ.time; omega
  have hT2 : TrimZ.time h.length ≤ TrimZ.time S := by unfold TrimZ.time; omega
  have hfit' := hfit
  unfold alloc at hfit'
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨Pf, hPf⟩ : ∃ q, x.regs pf2 = q := ⟨_, rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ q, x.regs ph = q := ⟨_, rfl⟩
  rw [hPf] at hpf
  rw [hPh] at hph
  have hlf : x.mem Pf = f.length := hpf.2.1
  have hlh : x.mem Ph = h.length := hph.2.1
  have hfPf : Fits w Pf := hfit'.of_le (by have := hpf.1; omega)
  have hfPh : Fits w Ph := hfit'.of_le (by have := hph.1; omega)
  unfold program
  wram_exec [hPf, hPh, hlf, hlh]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 209, r ≠ one → r ≠ zero → r ≠ lf2 → r ≠ lh → x₁.regs r = x.regs r := by
    intro r b₁ b₂ b₃ b₄; subst hx₁; wram_simp
  have hc1 := TrimZ.call_exec h13 (nb h13 (by norm_num) lf2) (nb h13 (by norm_num) frontier)
    (nb h13 (by norm_num) tl) (nb h13 (by norm_num) ld) (nb h13 (by norm_num) dgf) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hw x₁ (rpa := pf2) (l := f)
    (f := F) (by rw [g₁ frontier (by decide) (by decide) (by decide) (by decide), hfr])
    (by rw [em₁, g₁ pf2 (by decide) (by decide) (by decide) (by decide), hPf]; exact hpf.toView)
    (by subst hx₁; wram_simp [hlf]) (hfit'.of_le (by omega))
  wram_call hc1 with y₂ ⟨-, hdg₂, -, hF₂, hm₂, hout₂⟩
  have g₂ : ∀ r : Fin 209, 180 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dgf → r ≠ frontier →
      y₂.regs r = x₁.regs r := fun r hr b₁ b₂ b₃ b₄ =>
    hout₂ r (nb h13 (by norm_num) r hr) b₁ b₂ b₃ b₄
  wram_exec
  have hc2 := TrimZ.call_exec h13 (nb h13 (by norm_num) lh) (nb h13 (by norm_num) frontier)
    (nb h13 (by norm_num) tl) (nb h13 (by norm_num) ld) (nb h13 (by norm_num) dgh) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hw y₂ (rpa := ph) (l := h)
    (f := F + 2) hF₂
    (by rw [g₂ ph (by decide) (by decide) (by decide) (by decide) (by decide),
          g₁ ph (by decide) (by decide) (by decide) (by decide), hPh]
        exact ((hph.mono_mem fun a ha => by rw [hm₂ a ha, em₁]).mono (by omega)).toView)
    (by rw [g₂ lh (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp [hlh])
    (hfit'.of_le (by omega))
  wram_call hc2 with y₃ ⟨-, hdg₃, -, hF₃, hm₃, hout₃⟩
  have g₃ : ∀ r : Fin 209, 180 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dgh → r ≠ frontier →
      y₃.regs r = y₂.regs r := fun r hr b₁ b₂ b₃ b₄ =>
    hout₃ r (nb h13 (by norm_num) r hr) b₁ b₂ b₃ b₄
  have hrg (r : Fin 209) (hr : 180 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dgh := by decide) (b₄ : r ≠ frontier := by decide)
      (b₅ : r ≠ dgf := by decide) (c₁ : r ≠ one := by decide) (c₂ : r ≠ zero := by decide)
      (c₃ : r ≠ lf2 := by decide) (c₄ : r ≠ lh := by decide) : y₃.regs r = x.regs r := by
    rw [g₃ r hr b₁ b₂ b₃ b₄, g₂ r hr b₁ b₂ b₅ b₄, g₁ r c₁ c₂ c₃ c₄]
  have hdgf₃ : y₃.regs dgf = deg f := by
    rw [g₃ dgf (by decide) (by decide) (by decide) (by decide) (by decide), hdg₂]
  have hm₃x : ∀ a < F, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a ha, em₁]
  by_cases hdeq : deg h = deg f
  · have halg : alg33 p f h = f := by rw [alg33, ite_eq_left hdeq]
    wram_exec [hdg₃, hdgf₃, hdeq]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · wram_simp
      rw [halg, hrg pf2, hPf, hF₃]
      exact (hpf.mono_mem hm₃x).mono (by omega)
    · wram_simp
      omega
    · wram_simp
      unfold alloc
      omega
    · wram_simp
      exact hm₃x a ha
    · wram_simp [hrg pf2]
    · wram_simp [hrg ph]
    · wram_simp [hrg pp, hpp]
    · wram_simp [hrg beta, hbeta]
    · wram_simp [hrg half, hhalf]
  · wram_exec [hdg₃, hdgf₃, hdeq]
    refine WP.name fun x₄ hx₄ => ?_
    have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
    have g₄ : ∀ r : Fin 209, x₄.regs r = y₃.regs r := by intro r; subst hx₄; rfl
    have hm := main_exec hw x₄ (f₀ := f₀) (f := f) (h := h) (p := p) (F := F + 4) (S := S)
      hf₀ hf hff₀ hlen hp H1 h0 hhp hhlen hdeq hS
      (by rw [g₄, hrg beta, hbeta]) (by rw [g₄, hrg half, hhalf]) (by rw [g₄, hF₃])
      (by rw [g₄, hrg pp, hpp]) (by rw [g₄, hdgf₃]) (by rw [g₄, hdg₃])
      (by rw [g₄, g₃ one (by decide) (by decide) (by decide) (by decide) (by decide),
          g₂ one (by decide) (by decide) (by decide) (by decide) (by decide)]
          subst hx₁; wram_simp)
      (by rw [g₄, g₃ zero (by decide) (by decide) (by decide) (by decide) (by decide),
          g₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)]
          subst hx₁; wram_simp)
      (by rw [em₄, g₄, hrg pf2, hPf]; exact (hpf.mono_mem hm₃x).mono (by omega))
      (by rw [em₄, g₄, hrg ph, hPh]; exact (hph.mono_mem hm₃x).mono (by omega))
      (hfit'.of_le (by omega))
    wram_call hm with y ⟨hans, hFylo, hFyhi, hmy, hy₁, hy₂, hy₃, hy₄, hy₅⟩
    have hmul := Nat.mul_le_mul_left (S + 1)
      (show Alg31W.time S + 24 ≤ Alg31W.time S + 30 by omega)
    refine ⟨?_, hans, by omega, by unfold alloc; omega, fun a ha => ?_, ?_, ?_, hy₃, hy₄, hy₅⟩
    · unfold time
      omega
    · rw [hmy a (by omega), em₄, hm₃x a ha]
    · rw [hy₁, g₄, hrg pf2]
    · rw [hy₂, g₄, hrg ph]

/-- Call `Alg33W.program` in the bank `0, …, 208` of a file of `M ≥ 209` registers: copy the
arguments, run, copy the result and the new frontier back. -/
def call {M : ℕ} (hM : 209 ≤ M) (rf rh rp rbeta rhalf rfr rres : Fin M) : Code .standard M :=
  let g := natBank hM
  let bf := g pf2; let bh := g ph; let bp := g pp; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bf ← rf; bh ← rh; bp ← rp; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

set_option maxHeartbeats 1000000 in
/-- **Calling algorithm (3.3).** `Alg33W.exec` through `call`, for caller registers outside the
bank: `alg33 p f h` at the address in `rres`, the new frontier in `rfr`; every register outside
the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {M w : ℕ} (hM : 209 ≤ M) {rf rh rp rbeta rhalf rfr rres : Fin M}
    (hrh : ∀ i, natBank hM i ≠ rh) (hrp : ∀ i, natBank hM i ≠ rp)
    (hrbeta : ∀ i, natBank hM i ≠ rbeta) (hrhalf : ∀ i, natBank hM i ≠ rhalf)
    (hrfr : ∀ i, natBank hM i ≠ rfr) (hrres : ∀ i, natBank hM i ≠ rres) (d : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data M) {f₀ f h : List ℤ} {p F S : ℕ} [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hf : (toPoly f).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀)
    (hlen : f.length ≤ f₀.length) (hp : p ≤ pBound (deg f₀) (Nat.log 2 (normOne f₀)))
    (H1 : LLLHyp p 1 (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hhp : ∀ a ∈ h, 0 ≤ a ∧ a < (p : ℤ)) (hhlen : h.length ≤ deg f₀ + 1)
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hpp : x.regs rp = p) (hpf : IntListAt w x.mem (x.regs rf) f F)
    (hph : IntListAt w x.mem (x.regs rh) h F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w (call hM rf rh rp rbeta rhalf rfr rres) x y (time S + 8) ∧
      IntListAt w y.mem (y.regs rres) (alg33 p f h) (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank hM i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank hM i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (Alg33W.exec hw (x₁.comap (natBank hM)) (f₀ := f₀) (f := f) (h := h) (p := p)
    (F := F) (S := S) hf₀ hf hff₀ hlen hp H1 h0 hhp hhlen hS
    (by show x₁.regs (natBank hM beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank hM half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (natBank hM frontier) = F; subst hx₁; wram_simp [hfr])
    (by show x₁.regs (natBank hM pp) = p; subst hx₁; wram_simp [hpp])
    (by show IntListAt w x₁.mem (x₁.regs (natBank hM pf2)) f F; rw [em₁]; subst hx₁; wram_simp
        exact hpf)
    (by show IntListAt w x₁.mem (x₁.regs (natBank hM ph)) h F; rw [em₁]; subst hx₁; wram_simp
        exact hph)
    hfit)
    renamed (natBank_injective hM) with y ⟨⟨hres, hF₁, hF₂, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hF₁, by wram_simp; exact hF₂,
    fun a ha => ?_, fun j hj b₁ b₂ => ?_⟩
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end Alg33W

end ShortestVectorLIP.WordRAM
