import SingleExponentialLIP.Cost.Step5Heights3
import SingleExponentialLIP.Cost.Step5Closed

/-!
# The Step 5 parameters in closed form

The bound of the Step 5 transitions of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* at the parameters of `subTimeLe_ofStep4_heights`
(`Cost/Step5Heights3.lean`), in closed form with `step5Bound_heights_le_of_le`
(`Cost/Step5Closed.lean`) at the rank bound `d = n`.

## Main results

* `step5ParamsOf`, `step5Params_eq`, `step5ParamsOf_polyB`: the sum `m + h + FH + mP + βP` of the
  polynomial parameters is a polynomial (`PolyB`) in `2^{n + n'}` and the heights `shellHt`,
  `answerHt`; `answerHt_le_shellHt`.
* **`step5Params_add_one_le`**: `m + h + FH + mP + βP + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K` for
  the absolute `K = step5ParamsExp`.
* **`step5Bound_params_le`**: the Step 5 transition bound of the final code is at most
  `2^{2E (1 + K) (n + n' + cO + 1)} (b₀ + 1)^{2E (1 + K)} + step5PBCoeff n · PB`, with
  `E = step5TransExp cH MC.c`.
-/

namespace SingleExponentialLIP.WordRAM.Step5Heights

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.Step5Bounds

/-! ### The parameters as functions of the heights -/

/-- `keptHt` as a function of the uniform height `H = shellHt`. -/
def keptHtOf (n n' H : ℕ) : ℕ :=
  H + answerGenHt n (answerFormHt n H) +
    (blockA n * n' * H + cramerExp n' H + answerFormHt n H + 2)

/-- `filtSrcHt` as a function of `H = shellHt` and `A' = answerHt`. -/
def filtSrcHtOf (n H A' : ℕ) : ℕ := gbHt n ((blockA n + 1) * (blockA n + 1)) H + A'

/-- `filtHt` as a function of `H = shellHt` and `A' = answerHt`. -/
def filtHtOf (n n' H A' : ℕ) : ℕ :=
  filtSrcHtOf n H A' + answerGenHt n (answerFormHt n (filtSrcHtOf n H A')) +
    (((blockA n + 1) * (blockA n + 1) + n * blockA n) * n' * H + cramerExp n' (filtSrcHtOf n H A') +
      answerFormHt n (filtSrcHtOf n H A') + 2)

/-- `step5H` as a function of `H = shellHt` and `A' = answerHt`. -/
def step5HOf (n n' H A' : ℕ) : ℕ :=
  prefixHt n n' ((blockA n + 1) * (blockA n + 1)) H + (A' + (2 * H + 1)) + keptHtOf n n' H

/-- **The sum of the polynomial Step 5 parameters** `m + h + FH + mP + βP` as a function of
`H = shellHt` and `A' = answerHt`. -/
def step5ParamsOf (n n' H A' : ℕ) : ℕ :=
  step5M n + step5HOf n n' H A' + filtHtOf n n' H A' + step5MP n +
    glueBits n (step5HOf n n' H A') ((blockA n + 1) * (blockA n + 1)) H

/-- The parameters through `step5ParamsOf`. -/
theorem step5Params_eq (c n n' b₀ : ℕ) :
    step5M n + step5H c n n' b₀ + filtHt c n n' b₀ + step5MP n + step5BetaP c n n' b₀ =
      step5ParamsOf n n' (shellHt c n n' b₀) (answerHt c n n' b₀) :=
  rfl

/-- `step5ParamsOf` is polynomial for logarithmic `n`, `n'` and polynomial heights. -/
theorem step5ParamsOf_polyB {α : Type*} {sz : SizeFun α} {n n' H A' : α → ℕ} (hn : LogB sz n)
    (hn' : LogB sz n') (hH : PolyB sz H) (hA : PolyB sz A') :
    PolyB sz (fun x => step5ParamsOf (n x) (n' x) (H x) (A' x)) := by
  unfold step5ParamsOf step5HOf filtHtOf filtSrcHtOf keptHtOf step5M step5MP glueBits prefixHt
    gbHt answerGenHt answerFormHt cramerExp
  fun_prop

/-- The size of the parameters on `(n, n', H, A')`: `2^{n + n'} (H + A' + 1)`. -/
def paramSize (a : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ (a.1 + a.2.1) * (a.2.2.1 + a.2.2.2 + 1)

/-- `2^k ≤ paramSize a` for `k ≤ n + n'`. -/
theorem two_pow_le_paramSize (a : ℕ × ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≤ a.1 + a.2.1) :
    2 ^ k ≤ paramSize a := by
  unfold paramSize
  calc 2 ^ k ≤ 2 ^ (a.1 + a.2.1) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + a.2.2.2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- `step5ParamsOf` is polynomial in `paramSize`. -/
theorem step5ParamsOf_polyB_paramSize :
    PolyB paramSize (fun a : ℕ × ℕ × ℕ × ℕ => step5ParamsOf a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  step5ParamsOf_polyB (LogB.of_two_pow_le fun a => two_pow_le_paramSize a (by omega))
    (LogB.of_two_pow_le fun a => two_pow_le_paramSize a (by omega))
    (PolyB.of_le_size fun a => by
      unfold paramSize
      calc a.2.2.1 ≤ a.2.2.1 + a.2.2.2 + 1 := by omega
        _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + a.2.2.2 + 1) :=
            Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
    (PolyB.of_le_size fun a => by
      unfold paramSize
      calc a.2.2.2 ≤ a.2.2.1 + a.2.2.2 + 1 := by omega
        _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + a.2.2.2 + 1) :=
            Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

/-- The answer height is at most the uniform height of the shell requests. -/
theorem answerHt_le_shellHt (c n n' b₀ : ℕ) : answerHt c n n' b₀ ≤ shellHt c n n' b₀ := by
  unfold answerHt shellHt shellT
  set x := (n + n') * 2 ^ n with hx
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · rw [h0]
    simp
  · have h1 : x ^ 32 ≤ (x * (c + 1)) ^ 82 :=
      calc x ^ 32 ≤ x ^ 82 := Nat.pow_le_pow_right hpos (by norm_num)
        _ ≤ (x * (c + 1)) ^ 82 :=
            Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)) 82
    have h2 : (2 : ℕ) ^ 22 ≤ 2 ^ 54 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h1)

/-- **The Step 5 parameters in single-exponential form**: there is an absolute `K` with
`m + h + FH + mP + βP + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K` for
`m = step5M n`, `h = step5H`, `FH = filtHt`, `mP = step5MP n`, `βP = step5BetaP`. -/
theorem step5Params_add_one_le_closed :
    ∃ K : ℕ, ∀ c n n' b₀ : ℕ,
      step5M n + step5H c n n' b₀ + filtHt c n n' b₀ + step5MP n + step5BetaP c n n' b₀ + 1 ≤
        2 ^ (K * (n + n' + c + 1)) * (b₀ + 1) ^ K := by
  obtain ⟨A, e, h⟩ := step5ParamsOf_polyB_paramSize
  refine ⟨A + 2310 + 2304 * e, fun c n n' b₀ => ?_⟩
  set H := shellHt c n n' b₀ with hHdef
  set t := n + n' + c + 1 with ht
  have hH : H + 1 ≤ 2 ^ (2300 * t) * (b₀ + 1) := shellHt_add_one_le c n n' b₀
  have hA' : answerHt c n n' b₀ ≤ H := answerHt_le_shellHt c n n' b₀
  have h1 : step5ParamsOf n n' H (answerHt c n n' b₀) ≤
      A * (paramSize (n, n', H, answerHt c n n' b₀) + 1) ^ e := h (n, n', H, answerHt c n n' b₀)
  have ht1 : 1 ≤ t := by omega
  have hb : 1 ≤ b₀ + 1 := Nat.succ_pos _
  -- the size
  have hs : paramSize (n, n', H, answerHt c n n' b₀) + 1 ≤ 2 ^ (2303 * t) * (b₀ + 1) := by
    unfold paramSize
    have h2t : 2 ^ (n + n') ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 2 ^ (n + n') * (H + answerHt c n n' b₀ + 1) :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
    have h4 : H + answerHt c n n' b₀ + 1 ≤ 2 * (H + 1) := by omega
    have h5 : 2 ^ 2 * 2 ^ t * 2 ^ (2300 * t) ≤ 2 ^ (2303 * t) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ (n + n') * (H + answerHt c n n' b₀ + 1) + 1 ≤
          2 * (2 ^ (n + n') * (H + answerHt c n n' b₀ + 1)) := by omega
      _ ≤ 2 * (2 ^ t * (2 * (2 ^ (2300 * t) * (b₀ + 1)))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2t (h4.trans (Nat.mul_le_mul_left 2 hH)))
      _ = 2 ^ 2 * 2 ^ t * 2 ^ (2300 * t) * (b₀ + 1) := by
          generalize 2 ^ (2300 * t) = P
          generalize 2 ^ t = Q
          ring
      _ ≤ 2 ^ (2303 * t) * (b₀ + 1) := Nat.mul_le_mul_right _ h5
  have hAt : A ≤ 2 ^ (A * t) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ ht1))
  have h5 : A * (paramSize (n, n', H, answerHt c n n' b₀) + 1) ^ e ≤
      2 ^ ((A + 2303 * e) * t) * (b₀ + 1) ^ e := by
    calc A * (paramSize (n, n', H, answerHt c n n' b₀) + 1) ^ e ≤
          2 ^ (A * t) * (2 ^ (2303 * t) * (b₀ + 1)) ^ e :=
          Nat.mul_le_mul hAt (Nat.pow_le_pow_left hs e)
      _ = 2 ^ ((A + 2303 * e) * t) * (b₀ + 1) ^ e := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
          congr 2
          ring
  have hK2 : e ≤ A + 2310 + 2304 * e := by omega
  -- the `+ 1`
  have h7 : 2 ^ ((A + 2303 * e) * t) * (b₀ + 1) ^ e + 1 ≤
      2 ^ ((A + 2310 + 2304 * e) * t) * (b₀ + 1) ^ (A + 2310 + 2304 * e) := by
    have hlt : 2 ^ ((A + 2303 * e) * t) < 2 ^ ((A + 2310 + 2304 * e) * t) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.mul_lt_mul_of_pos_right (by omega) ht1)
    have hbe : (b₀ + 1) ^ e ≤ (b₀ + 1) ^ (A + 2310 + 2304 * e) := Nat.pow_le_pow_right hb hK2
    have hpos : 1 ≤ (b₀ + 1) ^ e := Nat.one_le_pow _ _ hb
    generalize (b₀ + 1) ^ (A + 2310 + 2304 * e) = Q at hbe ⊢
    generalize (b₀ + 1) ^ e = R at hbe hpos ⊢
    generalize 2 ^ ((A + 2303 * e) * t) = S at hlt ⊢
    generalize 2 ^ ((A + 2310 + 2304 * e) * t) = T at hlt ⊢
    have h8 := Nat.mul_le_mul_left S hbe
    have h9 := Nat.mul_le_mul_right Q hlt
    nlinarith
  rw [step5Params_eq]
  exact (Nat.add_le_add_right (h1.trans h5) 1).trans h7

/-- The absolute exponent of `step5Params_add_one_le_closed`. -/
noncomputable def step5ParamsExp : ℕ :=
  step5Params_add_one_le_closed.choose

/-- `m + h + FH + mP + βP + 1 ≤ 2^{step5ParamsExp (n + n' + c + 1)} (b₀ + 1)^{step5ParamsExp}`
for the Step 5 parameters. -/
theorem step5Params_add_one_le (c n n' b₀ : ℕ) :
    step5M n + step5H c n n' b₀ + filtHt c n n' b₀ + step5MP n + step5BetaP c n n' b₀ + 1 ≤
      2 ^ (step5ParamsExp * (n + n' + c + 1)) * (b₀ + 1) ^ step5ParamsExp :=
  step5Params_add_one_le_closed.choose_spec c n n' b₀

/-- **The Step 5 transitions of the final code in closed form**: at the parameters of
`subTimeLe_ofStep4_heights` (rank bound `d = n`), with `E = step5TransExp cH MC.c` and
`K = step5ParamsExp`, the bound `B5` of the Step 5 fields of `SubTimeLe` is at most
`2^{2E (1 + K) (n + n' + cO + 1)} (b₀ + 1)^{2E (1 + K)} + step5PBCoeff n · PB`. -/
theorem step5Bound_params_le (cH cO : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' b₀ PB : ℕ) :
    step5Bound cH MC n n' (blockA n) (2 ^ (32 * n)) (shellHt cO n n' b₀) n (step5M n)
        (step5H cO n n' b₀) n (4 ^ (n + 1) + 2 * (n * n)) (filtHt cO n n' b₀) (step5MP n)
        (step5BetaP cO n n' b₀) PB
        (mtabBound cH MC n n' (blockA n) (shellHt cO n n' b₀) (blockA n * (blockA n * blockA n))
          (centDig n n' (blockA n) (shellHt cO n n' b₀)) (4 ^ (n + 1) + 2 * (n * n)) n (step5M n)
          (step5H cO n n' b₀) (step5MP n) (step5BetaP cO n n' b₀) PB) ≤
      2 ^ (2 * step5TransExp cH MC.c * (1 + step5ParamsExp) * (n + n' + cO + 1)) *
          (b₀ + 1) ^ (2 * step5TransExp cH MC.c * (1 + step5ParamsExp)) +
        step5PBCoeff n * PB := by
  refine (step5Bound_heights_le_of_le cH cO MC (le_refl n) n' b₀ _ _ _ _ _ PB).trans
    (Nat.add_le_add_right ?_ _)
  set E := step5TransExp cH MC.c with hE
  set K := step5ParamsExp with hK
  set t := n + n' + cO + 1 with ht
  have hP := step5Params_add_one_le cO n n' b₀
  rw [← ht] at hP
  have h1 : (step5M n + step5H cO n n' b₀ + filtHt cO n n' b₀ + step5MP n +
      step5BetaP cO n n' b₀ + 1) ^ (2 * E) ≤ (2 ^ (K * t) * (b₀ + 1) ^ K) ^ (2 * E) :=
    Nat.pow_le_pow_left hP _
  calc 2 ^ (2 * E * t) * (b₀ + 1) ^ (2 * E) *
        (step5M n + step5H cO n n' b₀ + filtHt cO n n' b₀ + step5MP n +
          step5BetaP cO n n' b₀ + 1) ^ (2 * E) ≤
        2 ^ (2 * E * t) * (b₀ + 1) ^ (2 * E) * (2 ^ (K * t) * (b₀ + 1) ^ K) ^ (2 * E) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 ^ (2 * E * (1 + K) * t) * (b₀ + 1) ^ (2 * E * (1 + K)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        rw [show 2 * E * (1 + K) * t = 2 * E * t + K * t * (2 * E) by ring,
          show 2 * E * (1 + K) = 2 * E + K * (2 * E) by ring, pow_add, pow_add]
        ring

end SingleExponentialLIP.WordRAM.Step5Heights
