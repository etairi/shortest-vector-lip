import SingleExponentialLIP.WordRAM.LinAlg.GramRealize

/-!
# Square-root lists and columns of the integer Gram realization on the word RAM

The first half of the word-RAM refinement of `Algorithm.gramRealize`; the second half, with the
top-level program `GramRealizeW`, is `SingleExponentialLIP.WordRAM.Lattice.ShortestShellRealize`.

* `GramRealizeW.VecAbove`: a stored vector all of whose cells lie at or above a bound, so that it
  survives later writes below that bound.
* `SqrtListW`: the list `Algorithm.sqrtList d` of a rational `d`, entry by entry and in the same
  order, from the base-`4` digits of `|num d| · den d`.
* `DenProdW`: the product `A₀ · ∏_{i < k} den (X i)` of the denominators of `k` stored rationals.
* `SqrtsW`: the lists `sqrtList (D i)` of all pivots of the `LDLᵀ` decomposition, and the block
  dimension `blockDim D`.
* `ColsW`: for every column of the realization, the pointer to its square-root entry and its block
  index (`finSigmaFinEquiv` unfolded into two arrays).

Each routine follows `docs/BIGNUM_BRIEF.md`: registers as abbreviations, `program`, explicit
polynomial `time` and `alloc`, and `exec` and `exec_rename`, assuming only `2 ≤ w` and one `Fits`
hypothesis on the largest address.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Vectors above a bound -/

namespace GramRealizeW

/-- A vector whose cells and whose entries (their two pointer cells, numerators and denominators)
lie at or above `L`: it survives writes below `L`. -/
def VecAbove (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (v : Fin k → ℚ) (L f : ℕ) : Prop :=
  L ≤ p ∧ VecAt w m p v f ∧ ∀ i : Fin k, RatAbove w m (m (p + 1 + i)) (v i) L f

section VecAbove

variable {w : ℕ} {m m' : ℕ → ℕ} {p k : ℕ} {v : Fin k → ℚ} {L f : ℕ}

/-- A write below `L` keeps a vector above `L`. -/
theorem VecAbove.update_of_lt (h : VecAbove w m p v L f) {a c : ℕ} (ha : a < L) :
    VecAbove w (Function.update m a c) p v L f := by
  obtain ⟨hL, ⟨hp, hk, hv⟩, hent⟩ := h
  have e₀ : Function.update m a c p = m p := Function.update_of_ne (by omega) _ _
  have e₁ : ∀ i : Fin k, Function.update m a c (p + 1 + i) = m (p + 1 + i) := fun i =>
    Function.update_of_ne (by omega) _ _
  refine ⟨hL, ⟨hp, by rw [e₀, hk], fun i => ?_⟩, fun i => ?_⟩
  · rw [e₁ i]; exact ((hent i).update_of_lt ha).2.2.2
  · rw [e₁ i]; exact (hent i).update_of_lt ha

/-- **Frame.** -/
theorem VecAbove.mono_mem (h : VecAbove w m p v L f) (hm : ∀ a < f, m' a = m a) :
    VecAbove w m' p v L f := by
  obtain ⟨hL, hV, hent⟩ := h
  have hpk := hV.1
  refine ⟨hL, hV.mono_mem hm, fun i => ?_⟩
  rw [hm (p + 1 + i) (by have := i.2; omega)]
  exact (hent i).mono_mem hm

/-- Raising the bound. -/
theorem VecAbove.mono (h : VecAbove w m p v L f) {f' : ℕ} (hf : f ≤ f') :
    VecAbove w m p v L f' :=
  ⟨h.1, RatVec.vecAt_mono h.2.1 hf, fun i => (h.2.2 i).mono hf⟩

/-- Lowering `L`. -/
theorem VecAbove.anti (h : VecAbove w m p v L f) {L' : ℕ} (hL : L' ≤ L) :
    VecAbove w m p v L' f :=
  ⟨h.1.trans' hL, h.2.1, fun i => (h.2.2 i).anti hL⟩

end VecAbove

/-- **Frame.** A rational above `L` below `f` only depends on the cells in `[L, f)`. -/
theorem RatAbove.frame {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {q : ℚ} {L f : ℕ}
    (h : RatAbove w m p q L f) (hm : ∀ a, L ≤ a → a < f → m' a = m a) :
    RatAbove w m' p q L f := by
  obtain ⟨h₁, h₂, h₃, hp, hnum, hden⟩ := h
  have e₀ : m' p = m p := hm p h₁ (by omega)
  have e₁ : m' (p + 1) = m (p + 1) := hm (p + 1) (by omega) hp
  refine ⟨h₁, by rw [e₀]; exact h₂, by rw [e₁]; exact h₃, hp, ?_, ?_⟩
  · rw [e₀]
    exact hnum.frame fun a ha ha' => hm a (by omega) ha'
  · rw [e₁]
    obtain ⟨hH, hE⟩ := hden
    exact ⟨hH.of_eqOn fun a ha ha' => hm a (by omega) (lt_of_lt_of_le ha' hE), hE⟩

/-- **Frame.** A vector above `L` below `f` only depends on the cells in `[L, f)`. -/
theorem VecAbove.frame {w : ℕ} {m m' : ℕ → ℕ} {p k : ℕ} {v : Fin k → ℚ} {L f : ℕ}
    (h : VecAbove w m p v L f) (hm : ∀ a, L ≤ a → a < f → m' a = m a) :
    VecAbove w m' p v L f := by
  obtain ⟨hL, ⟨hp, hk, -⟩, hent⟩ := h
  have e₁ : ∀ i : Fin k, m' (p + 1 + i) = m (p + 1 + i) := fun i =>
    hm _ (by omega) (by have := i.2; omega)
  refine ⟨hL, ⟨hp, by rw [hm p hL (by omega), hk], fun i => ?_⟩, fun i => ?_⟩
  · rw [e₁ i]; exact (RatAbove.frame (hent i) hm).2.2.2
  · rw [e₁ i]; exact RatAbove.frame (hent i) hm

end GramRealizeW

/-! ### The square-root list on the word RAM -/

namespace SqrtListW

open Algorithm GramRealizeW

/-! #### The digits in base `4` -/

/-- The base-`4` digit at position `t` of `X`. -/
def dig (X t : ℕ) : ℕ := X / 4 ^ t % 4

/-- A base-`4` digit is at most `3`. -/
theorem dig_le_three (X t : ℕ) : dig X t ≤ 3 :=
  Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))

/-- The digit at position `t` from the bits `2 t` and `2 t + 1`. -/
theorem dig_eq_testBit (X t : ℕ) : dig X t =
    (if X.testBit (2 * t) then 1 else 0) + 2 * (if X.testBit (2 * t + 1) then 1 else 0) := by
  unfold dig
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have h4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  have hY : X / 2 ^ (2 * t + 1) = X / 2 ^ (2 * t) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h4, hY]
  generalize X / 2 ^ (2 * t) = Y
  have key : Y % 4 = Y % 2 + 2 * (Y / 2 % 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one Y with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (Y / 2) with h' | h' <;> simp [h, h', key]

/-- `sqrtListAux` of a concatenation. -/
theorem sqrtListAux_append (q j : ℕ) (cs ds : List ℕ) :
    sqrtListAux q j (cs ++ ds) = sqrtListAux q j cs ++ sqrtListAux q (j + cs.length) ds := by
  induction cs generalizing j with
  | nil => simp [sqrtListAux]
  | cons c cs ih =>
    rw [List.cons_append, sqrtListAux, sqrtListAux, ih, List.append_assoc, List.length_cons,
      show j + 1 + cs.length = j + (cs.length + 1) by omega]

/-- Zero digits give nothing. -/
theorem sqrtListAux_eq_nil (q j : ℕ) {cs : List ℕ} (h : ∀ c ∈ cs, c = 0) :
    sqrtListAux q j cs = [] := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    rw [sqrtListAux, h c List.mem_cons_self, List.replicate_zero, List.nil_append]
    exact ih _ fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

/-- **The base-`4` digits of `X`**, read off `T` positions with `X < 4 ^ T`. -/
theorem sqrtListAux_digits (q : ℕ) : ∀ (T X j : ℕ), X < 4 ^ T →
    sqrtListAux q j (Nat.digits 4 X) = sqrtListAux q j ((List.range T).map (dig X))
  | 0, X, j, h => by
    have hX : X = 0 := by simpa using h
    subst hX
    rfl
  | T + 1, X, j, h => by
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · rw [Nat.digits_zero, sqrtListAux_eq_nil q j (cs := (List.range (T + 1)).map (dig 0))]
      · rfl
      · intro c hc
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
        simp [dig]
    · rw [Nat.digits_def' (by norm_num) hX, List.range_succ_eq_map, List.map_cons, List.map_map,
        sqrtListAux, sqrtListAux]
      have hX4 : X / 4 < 4 ^ T := by
        rw [pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by linarith)
      rw [sqrtListAux_digits q T (X / 4) (j + 1) hX4]
      have h0 : dig X 0 = X % 4 := by simp [dig]
      have hmap : (List.range T).map (dig (X / 4)) = (List.range T).map (dig X ∘ Nat.succ) :=
        List.map_congr_left fun t _ => by
          simp only [Function.comp, dig, pow_succ, ← Nat.div_div_eq_div_mul]
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 4]
      rw [h0, hmap]

/-- The entries emitted for the first `t` digit positions of `X`. -/
def pre (q X t : ℕ) : List ℚ := sqrtListAux q 0 ((List.range t).map (dig X))

/-- The prefix after no digit position is empty. -/
theorem pre_zero (q X : ℕ) : pre q X 0 = [] := rfl

/-- The prefix after `t + 1` digit positions: `dig X t` copies of `2 ^ t / q` appended. -/
theorem pre_succ (q X t : ℕ) :
    pre q X (t + 1) = pre q X t ++ List.replicate (dig X t) ((2 : ℚ) ^ t / q) := by
  unfold pre
  rw [List.range_succ, List.map_append, sqrtListAux_append, List.length_map, List.length_range,
    List.map_cons, List.map_nil, sqrtListAux, sqrtListAux, List.append_nil, Nat.zero_add]

/-- The prefix after `t` digit positions has at most `3 t` entries. -/
theorem length_pre_le (q X t : ℕ) : (pre q X t).length ≤ 3 * t := by
  induction t with
  | zero => simp [pre_zero]
  | succ t ih =>
    rw [pre_succ, List.length_append, List.length_replicate]
    have := dig_le_three X t
    omega

/-- The number of base-`4` digit positions read: half the bit length, rounded up. -/
def numDigits (X : ℕ) : ℕ := ((if X = 0 then 0 else Nat.log 2 X + 1) + 1) / 2

/-- `X` is below `4 ^ numDigits X`. -/
theorem lt_four_pow_numDigits (X : ℕ) : X < 4 ^ numDigits X := by
  unfold numDigits
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  · rw [ite_eq_right hX.ne']
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) X
    have h2 : (4 : ℕ) ^ ((Nat.log 2 X + 1 + 1) / 2) = 2 ^ (2 * ((Nat.log 2 X + 1 + 1) / 2)) := by
      rw [pow_mul]; norm_num
    rw [h2]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **`sqrtList` from the digit positions.** -/
theorem sqrtList_eq_pre (d : ℚ) :
    sqrtList d = pre d.den (d.num.natAbs * d.den) (numDigits (d.num.natAbs * d.den)) := by
  rw [sqrtList, sqrtListAux_digits _ _ _ _ (lt_four_pow_numDigits _)]
  rfl

/-- The entries of `pre`. -/
theorem pre_succ_getD (q X t k : ℕ) (hk : k < (pre q X (t + 1)).length) :
    (pre q X (t + 1)).getD k 0 =
      if k < (pre q X t).length then (pre q X t).getD k 0 else (2 : ℚ) ^ t / q := by
  rw [pre_succ] at hk ⊢
  rw [List.length_append, List.length_replicate] at hk
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by
      rw [List.length_replicate]; omega), List.getElem_replicate]

/-! #### The program -/

/-- The first operand of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 78 := 0
/-- The second operand of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 78 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 78 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 78 := 3
/-- The result of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 78 := 4
/-- The operand of `NatBitLen` (bank register `NatBitLen.pa`). -/
abbrev lPa : Fin 78 := 0
/-- The half width of `NatBitLen` (bank register `NatBitLen.half`). -/
abbrev lHalf : Fin 78 := 1
/-- The bit length of `NatBitLen` (bank register `NatBitLen.out`). -/
abbrev lOut : Fin 78 := 2
/-- The operand of `NatTestBit` (bank register `NatTestBit.pa`). -/
abbrev tPa : Fin 78 := 0
/-- The half width of `NatTestBit` (bank register `NatTestBit.half`). -/
abbrev tHalf : Fin 78 := 1
/-- The bit position of `NatTestBit` (bank register `NatTestBit.kk`). -/
abbrev tK : Fin 78 := 2
/-- The bit of `NatTestBit` (bank register `NatTestBit.bit`). -/
abbrev tBit : Fin 78 := 3
/-- The operand of `NatShl1` (bank register `NatShl1.pa`). -/
abbrev sPa : Fin 78 := 0
/-- The radix of `NatShl1` (bank register `NatShl1.beta`). -/
abbrev sBeta : Fin 78 := 1
/-- The frontier of `NatShl1` (bank register `NatShl1.frontier`). -/
abbrev sFrontier : Fin 78 := 2
/-- The result of `NatShl1` (bank register `NatShl1.res`). -/
abbrev sRes : Fin 78 := 3
/-- The integer of `RatMake` (bank register `RatMake.pa`). -/
abbrev kPa : Fin 78 := 45
/-- The natural number of `RatMake` (bank register `RatMake.pb`). -/
abbrev kPb : Fin 78 := 46
/-- The radix of `RatMake` (bank register `RatMake.beta`). -/
abbrev kBeta : Fin 78 := 47
/-- The half width of `RatMake` (bank register `RatMake.half`). -/
abbrev kHalf : Fin 78 := 48
/-- The frontier of `RatMake` (bank register `RatMake.frontier`). -/
abbrev kFrontier : Fin 78 := 49
/-- The result of `RatMake` (bank register `RatMake.res`). -/
abbrev kRes : Fin 78 := 50
/-- Address of the rational `d` (preserved). -/
abbrev pd : Fin 78 := 57
/-- The radix (preserved). -/
abbrev beta : Fin 78 := 58
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 78 := 59
/-- The frontier. -/
abbrev frontier : Fin 78 := 60
/-- The result: the address of the vector. -/
abbrev res : Fin 78 := 61
/-- Constant one. -/
abbrev one : Fin 78 := 62
/-- Constant two. -/
abbrev two : Fin 78 := 63
/-- Constant three. -/
abbrev three : Fin 78 := 64
/-- Constant zero. -/
abbrev zero : Fin 78 := 65
/-- The address of the block of `X = |num d| · den d`. -/
abbrev px : Fin 78 := 66
/-- The address of the block of `den d`. -/
abbrev pq : Fin 78 := 67
/-- The number `K` of digit positions. -/
abbrev kk : Fin 78 := 68
/-- The digit position `t`. -/
abbrev tt : Fin 78 := 69
/-- The digit at position `t`. -/
abbrev cc : Fin 78 := 70
/-- The next pointer cell of the vector. -/
abbrev out : Fin 78 := 71
/-- The address of the integer `2 ^ t`. -/
abbrev pp : Fin 78 := 72
/-- The address of the rational `2 ^ t / q`. -/
abbrev rr : Fin 78 := 73
/-- The index of the copying loop. -/
abbrev jj : Fin 78 := 74
/-- Scratch. -/
abbrev t : Fin 78 := 75
/-- Scratch. -/
abbrev s : Fin 78 := 76

/-- The setup: the block of `X = |num d| · den d` (`NatMul`), its bit length (`NatBitLen`) and the
number `K = ⌈nb / 2⌉` of base-`4` digit positions. -/
def setup : Code .standard 78 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  t ← *pd; t ← t + one; s ← pd + one; pq ← *s;
  mPa ← t; mPb ← pq; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  px ← mRes; frontier ← mFrontier; lPa ← px; lHalf ← half;
  ⟪NatBitLen.program.rename (natBank (by norm_num))⟫;
  kk ← lOut + one; kk ← kk / two ]

/-- The reserved cells and the integer `1`: the `3 K + 1` cells of the vector at the frontier
`V`, then the integer `2 ^ 0 = 1` (sign `0`, the block `[1, 1]`). -/
def header : Code .standard 78 := ram[
  res ← frontier; out ← res + one; t ← kk * three; t ← t + one; frontier ← frontier + t;
  pp ← frontier; *pp ← zero; t ← pp + one; *t ← one; t ← t + one; *t ← one;
  frontier ← frontier + three; tt ← #0 ]

/-- One copy of the pointer `rr`. -/
def copyBody : Code .standard 78 := ram[ *out ← rr; out ← out + one; jj ← jj + one ]

/-- The digit position `t`: the digit `c` from the bits `2 t` and `2 t + 1` of `X`
(`NatTestBit`), the rational `2 ^ t / q` (`RatMake`), `c` copies of its pointer, and the integer
`2 ^ (t + 1)` (a sign cell, then `NatShl1`). -/
def body : Code .standard 78 := ram[
  t ← tt + tt; tPa ← px; tHalf ← half; tK ← t;
  ⟪NatTestBit.program.rename (natBank (by norm_num))⟫;
  cc ← tBit; t ← t + one; tK ← t;
  ⟪NatTestBit.program.rename (natBank (by norm_num))⟫;
  s ← tBit + tBit; cc ← cc + s;
  kPa ← pp; kPb ← pq; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  rr ← kRes; frontier ← kFrontier; jj ← #0;
  while jj < cc do [ ⟪copyBody⟫ ];
  *frontier ← zero; t ← pp + one; s ← frontier + one;
  sPa ← t; sBeta ← beta; sFrontier ← s;
  ⟪NatShl1.program.rename (natBank (by norm_num))⟫;
  pp ← frontier; frontier ← sFrontier; tt ← tt + one ]

/-- The length `L = out - (V + 1)` into the length cell `V`. -/
def finish : Code .standard 78 := ram[ t ← out - res; t ← t - one; *res ← t ]

/-- **The square-root list** `sqrtList d`: the setup, the reserved cells, the digit positions
`t = 0, …, K - 1`, and the length. -/
def program : Code .standard 78 := ram[
  ⟪setup⟫; ⟪header⟫; while tt < kk do [ ⟪body⟫ ]; ⟪finish⟫ ]

/-- The instruction bound of a digit position, for `ratBits d ≤ b`. -/
def bodyTime (b : ℕ) : ℕ := RatMake.time (2 * b) (2 * b) + 11 * b + 80

/-- The cells allocated by a digit position. -/
def bodyAlloc (b : ℕ) : ℕ := RatMake.alloc (2 * b) (2 * b) + b + 3

/-- The instruction bound, for `ratBits d ≤ b`. -/
def time (b : ℕ) : ℕ := NatMul.time b b + b * (bodyTime b + 2) + 4 * b + 80

/-- The cells allocated at the frontier, for `ratBits d ≤ b`. -/
def alloc (b : ℕ) : ℕ := NatMul.alloc b b + 3 * b + 4 + b * bodyAlloc b

/-- The vector of `sqrtList d`. -/
def sqrtVec (d : ℚ) : Fin (sqrtList d).length → ℚ := fun k => (sqrtList d)[k]

/-! #### Sizes -/

/-- The bit length of `X = |num d| · den d` is at most `ratBits d`. -/
theorem log_X_le (d : ℚ) : Nat.log 2 (d.num.natAbs * d.den) + 1 ≤ ratBits d :=
  log_mul_le _ _

/-- `NatMul.time` is monotone. -/
theorem natMul_time_mono {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    NatMul.time a c ≤ NatMul.time a' c' := by
  unfold NatMul.time; gcongr

/-- `NatMul.alloc` is monotone. -/
theorem natMul_alloc_mono {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    NatMul.alloc a c ≤ NatMul.alloc a' c' := by
  unfold NatMul.alloc; omega

/-- The number of digit positions is at most the bit length. -/
theorem numDigits_le (X : ℕ) : numDigits X ≤ Nat.log 2 X + 1 := by
  unfold numDigits
  split_ifs <;> omega

/-! #### The setup -/

/-- The setup: the constants, the block of `X = |num d| · den d` at `f`, the pointer to the
denominator in `pq` and the number `numDigits X` of digit positions in `kk`. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 78) {d : ℚ} {f b : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpd : RatAt w x.mem (x.regs pd) d f) (hb : ratBits d ≤ b)
    (hfit : Fits w (f + NatMul.alloc b b)) :
    ∃ y, ExecWithin w setup x y (NatMul.time b b + 4 * b + 30) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧
      y.regs pq = x.mem (x.regs pd + 1) ∧ y.regs px = f ∧
      Holds w y.mem f (d.num.natAbs * d.den) ∧
      blockEnd w f (d.num.natAbs * d.den) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + NatMul.alloc b b ∧
      y.regs kk = numDigits (d.num.natAbs * d.den) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pd = x.regs pd := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  rw [hP] at hpd ⊢
  obtain ⟨hP1, ⟨-, hnum⟩, hden⟩ := hpd
  have hlog := log_X_le d
  have hdn : digitLen w d.num.natAbs ≤ b := by
    have := digitLen_le_log hw d.num.natAbs; unfold ratBits at hb; omega
  have hdd : digitLen w d.den ≤ b := by
    have := digitLen_le_log hw d.den; unfold ratBits at hb; omega
  have hTm := natMul_time_mono hdn hdd
  have hAm := natMul_alloc_mono hdn hdd
  have hfits : ∀ v, v ≤ f + NatMul.alloc b b → Fits w v := fun v hv => hfit.of_le hv
  have hal : NatMul.alloc b b = b + b + 1 := rfl
  have h1 : Fits w 1 := hfits 1 (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    have h4 : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    show 3 < 2 ^ w
    norm_num at h4
    omega
  have hfP : Fits w (P + 1) := hfits _ (by omega)
  have hfn : Fits w (x.mem P + 1) := hfits _ (by have := hnum.lt; omega)
  unfold setup
  wram_exec [hP]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank (k := 25) (n := 78) (by norm_num) NatMul.pa) = x.mem P + 1 := by
    subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 25) (n := 78) (by norm_num) NatMul.pb) = x.mem (P + 1) := by
    subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank (k := 25) (n := 78) (by norm_num) NatMul.beta) = radix w := by
    subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs (natBank (k := 25) (n := 78) (by norm_num) NatMul.frontier) = f := by
    subst hx₁; wram_simp [hf]
  have g₁ : ∀ q : Fin 78, 57 ≤ q.val → q ≠ t → q ≠ s → q ≠ pq → q ≠ one → q ≠ two →
      q ≠ three → q ≠ zero → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have n₁ : q ≠ mPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁pq : x₁.regs pq = x.mem (P + 1) := by subst hx₁; wram_simp
  wram_call (NatMul.exec hw (x₁.comap (natBank (k := 25) (n := 78) (by norm_num)))
    (A := d.num.natAbs) (B := d.den) (f := f) e₃ e₄
    (by show Holds w x₁.mem (x₁.regs (natBank _ NatMul.pa)) _; rw [e₁, em₁]; exact hnum.1)
    (by show blockEnd w (x₁.regs (natBank _ NatMul.pa)) _ ≤ f; rw [e₁]; exact hnum.2)
    (by show Holds w x₁.mem (x₁.regs (natBank _ NatMul.pb)) _; rw [e₂, em₁]; exact hden.1)
    (by show blockEnd w (x₁.regs (natBank _ NatMul.pb)) _ ≤ f; rw [e₂]; exact hden.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hX₁, hE₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F,
      y₁.regs (natBank (k := 25) (n := 78) (by norm_num) NatMul.frontier) = F :=
    ⟨_, rfl⟩
  rw [hF₁r] at hE₁ hF₁
  have hres₁' : y₁.regs mRes = f := hres₁
  have hF₁' : y₁.regs mFrontier = F₁ := hF₁r
  have k₁ : ∀ q : Fin 78, 57 ≤ q.val → q ≠ t → q ≠ s → q ≠ pq → q ≠ one → q ≠ two →
      q ≠ three → q ≠ zero → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
      rw [hout₁ q (natBank_ne _ (by omega)), g₁ q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hhalf]
  have hfX : Fits w (blockEnd w f (d.num.natAbs * d.den)) := hfits _ (by omega)
  have hfb : Fits w (Nat.log 2 (d.num.natAbs * d.den) + 1) := hfits _ (by omega)
  wram_exec [hres₁', hF₁', y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs (natBank (k := 9) (n := 78) (by norm_num) NatBitLen.pa) = f := by
    subst hx₂; wram_simp
  have f₂ : x₂.regs (natBank (k := 9) (n := 78) (by norm_num) NatBitLen.half) = w / 2 := by
    subst hx₂; wram_simp
  wram_call (NatBitLen.exec hw (x₂.comap (natBank (k := 9) (n := 78) (by norm_num)))
    (A := d.num.natAbs * d.den) f₂
    (by show Holds w x₂.mem (x₂.regs (natBank _ NatBitLen.pa)) _; rw [f₁, em₂]; exact hX₁)
    (by show Fits w (blockEnd w (x₂.regs (natBank _ NatBitLen.pa)) _); rw [f₁]; exact hfX) hfb)
    renamed (natBank_injective _) with y₂ ⟨⟨hout₂, hmem₂, -, -⟩, hfr₂⟩
  have hout₂' : y₂.regs lOut =
      (if d.num.natAbs * d.den = 0 then 0 else Nat.log 2 (d.num.natAbs * d.den) + 1) := hout₂
  have k₂ : ∀ q : Fin 78, 57 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hfr₂ q (natBank_ne _ (by omega))
  have y₁q : ∀ q : Fin 78, 57 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have y₂q : ∀ q : Fin 78, 57 ≤ q.val → q ≠ px → q ≠ frontier → y₂.regs q = x₁.regs q := by
    intro q hq h₁ h₂
    rw [k₂ q hq, ← y₁q q hq]
    have n₁ : q ≠ lPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have y₂px : y₂.regs px = f := by rw [k₂ px (by decide)]; subst hx₂; wram_simp
  have y₂fr : y₂.regs frontier = F₁ := by rw [k₂ frontier (by decide)]; subst hx₂; wram_simp
  have y₂one : y₂.regs one = 1 := by
    rw [y₂q one (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  have y₂two : y₂.regs two = 2 := by
    rw [y₂q two (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  have hfo : Fits w ((if d.num.natAbs * d.den = 0 then 0 else
      Nat.log 2 (d.num.natAbs * d.den) + 1) + 1) := hfits _ (by split_ifs <;> omega)
  wram_exec [hout₂', y₂one, y₂two]
  refine ⟨by unfold NatBitLen.time; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp; exact y₂one
  · wram_simp; exact y₂two
  · wram_simp; rw [y₂q three (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [y₂q zero (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [y₂q pq (by decide) (by decide) (by decide), x₁pq]
  · wram_simp; exact y₂px
  · wram_simp; rw [hmem₂, em₂]; exact hX₁
  · wram_simp; rw [y₂fr]; exact hE₁
  · wram_simp; rw [y₂fr]; omega
  · wram_simp; rfl
  · wram_simp; rw [hmem₂, em₂, hmem₁ a ha, em₁]
  · wram_simp; rw [y₂q beta (by decide) (by decide) (by decide), g₁ beta (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [y₂q half (by decide) (by decide) (by decide), g₁ half (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [y₂q pd (by decide) (by decide) (by decide), g₁ pd (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP]

/-! #### The header -/

/-- The header: the `3 K + 1` reserved cells of the vector at `F`, then the integer `1` at
`F + 3 K + 1` (sign `0`, block `[1, 1]`), with `out = F + 1` and the counter `tt = 0`. -/
theorem header_exec {w : ℕ} (x : Data 78) {F K : ℕ} (hf : x.regs frontier = F)
    (hkk : x.regs kk = K) (hone : x.regs one = 1) (hthree : x.regs three = 3)
    (hzero : x.regs zero = 0) (hfit : Fits w (F + 3 * K + 4)) :
    ∃ y, ExecWithin w header x y 13 ∧ y.regs res = F ∧ y.regs out = F + 1 ∧
      y.regs pp = F + 3 * K + 1 ∧ y.regs frontier = F + 3 * K + 4 ∧ y.regs tt = 0 ∧
      y.mem (F + 3 * K + 1) = 0 ∧ y.mem (F + 3 * K + 2) = 1 ∧ y.mem (F + 3 * K + 3) = 1 ∧
      (∀ a, a < F + 3 * K + 1 → y.mem a = x.mem a) ∧
      ∀ q : Fin 78, q ≠ res → q ≠ out → q ≠ t → q ≠ frontier → q ≠ pp → q ≠ tt →
        y.regs q = x.regs q := by
  have h₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (K * 3) := hfit.of_le (by omega)
  have h₃ : Fits w (K * 3 + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (F + (K * 3 + 1)) := hfit.of_le (by omega)
  have h₅ : Fits w (F + (K * 3 + 1) + 1) := hfit.of_le (by omega)
  have h₆ : Fits w (F + (K * 3 + 1) + 1 + 1) := hfit.of_le (by omega)
  have h₇ : Fits w (F + (K * 3 + 1) + 3) := hfit.of_le (by omega)
  have h₀ : Fits w 0 := hfit.of_le (by omega)
  unfold header
  wram_exec [hf, hkk, hone, hthree, hzero]
  refine ⟨by wram_simp, by wram_simp, by wram_simp; ring, by wram_simp; ring, by wram_simp,
    ?_, ?_, ?_, fun a ha => ?_, fun q h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp

/-! #### The copies -/

/-- The invariant of the copying loop after `i` copies of `R` from the cell `o`. -/
def CopyInv (y₀ : Data 78) (o R i : ℕ) (y : Data 78) : Prop :=
  (∀ q : Fin 78, q ≠ out → q ≠ jj → y.regs q = y₀.regs q) ∧ y.regs out = o + i ∧
    (∀ i' < i, y.mem (o + i') = R) ∧ (∀ a, ¬(o ≤ a ∧ a < o + i) → y.mem a = y₀.mem a)

/-- One round of the copy loop (`copyBody`). -/
theorem copy_exec {w : ℕ} (y₀ : Data 78) {o R c : ℕ} (hrr : y₀.regs rr = R)
    (hone : y₀.regs one = 1) (hfit : Fits w (o + c)) (y : Data 78)
    (hy : CopyInv y₀ o R (y.regs jj) y) (hlt : y.regs jj < c) :
    ∃ z, ExecWithin w copyBody y z 3 ∧ CopyInv y₀ o R (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs jj = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hout, hpre, hrest⟩ := hy
  have r_rr : y.regs rr = R := by rw [hregs rr (by decide) (by decide), hrr]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (o + i + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => R) hpre hrest rfl
  unfold copyBody
  wram_exec [hout, r_rr, r_one, hi]
  refine ⟨⟨fun q h₁ h₂ => ?_, by wram_simp; omega, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-! #### The digit positions -/

/-- The registers the digit loop keeps. -/
def Keep (y₀ y : Data 78) : Prop :=
  ∀ q : Fin 78, 57 ≤ q.val → q ≠ frontier → q ≠ cc → q ≠ out → q ≠ pp → q ≠ rr → q ≠ jj →
    q ≠ t → q ≠ s → q ≠ tt → y.regs q = y₀.regs q

/-- The invariant of the digit loop after `j` positions, for the vector at `V`, `K` positions
and the cells `A` allocated by a position: the registers, the next pointer cell, the integer
`2 ^ j` after the reserved cells, the frontier, the entries of `pre`, and the memory below `V`. -/
def Inv (w : ℕ) (d : ℚ) (V K A : ℕ) (y₀ : Data 78) (j : ℕ) (y : Data 78) : Prop :=
  Keep y₀ y ∧ y.regs out = V + 1 + (pre d.den (d.num.natAbs * d.den) j).length ∧
    V + 3 * K + 1 ≤ y.regs pp ∧ IntAt w y.mem (y.regs pp) ((2 ^ j : ℕ) : ℤ) (y.regs frontier) ∧
    V + 3 * K + 4 ≤ y.regs frontier ∧ y.regs frontier ≤ V + 3 * K + 4 + j * A ∧
    (∀ k < (pre d.den (d.num.natAbs * d.den) j).length,
      RatAbove w y.mem (y.mem (V + 1 + k)) ((pre d.den (d.num.natAbs * d.den) j).getD k 0)
        (V + 3 * K + 1) (y.regs frontier)) ∧
    (∀ a < V, y.mem a = y₀.mem a)

set_option maxHeartbeats 1000000 in
/-- One digit position (`body`): the invariant advances by one position. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) {d : ℚ} {V K b : ℕ} {y₀ : Data 78}
    (hK : K = numDigits (d.num.natAbs * d.den)) (hb : ratBits d ≤ b)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hX : Holds w y₀.mem (y₀.regs px) (d.num.natAbs * d.den))
    (hXe : blockEnd w (y₀.regs px) (d.num.natAbs * d.den) ≤ V)
    (hq : NatAt w y₀.mem (y₀.regs pq) d.den V)
    (hfit : Fits w (V + 3 * K + 4 + K * bodyAlloc b)) (y : Data 78)
    (hy : Inv w d V K (bodyAlloc b) y₀ (y.regs tt) y) (hlt : y.regs tt < K) :
    ∃ z, ExecWithin w body y z (bodyTime b) ∧ Inv w d V K (bodyAlloc b) y₀ (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs tt = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, hout, hpp, hP, hF0, hF, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y.regs pp = p := ⟨_, rfl⟩
  rw [hFr] at hP hF0 hF hent
  rw [hPP] at hP hpp
  set X := d.num.natAbs * d.den with hXdef
  obtain ⟨L₀, hL₀⟩ : ∃ L, (pre d.den X j).length = L := ⟨_, rfl⟩
  rw [hL₀] at hout hent
  obtain ⟨A, hA⟩ : ∃ A, bodyAlloc b = A := ⟨_, rfl⟩
  rw [hA] at hF hfit ⊢
  -- the registers kept
  have r_px : y.regs px = y₀.regs px := hkeep px (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r_pq : y.regs pq = y₀.regs pq := hkeep pq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r_beta : y.regs beta = radix w := by
    rw [hkeep beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by
    rw [hkeep half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hhalf]
  have r_one : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hone]
  have r_zero : y.regs zero = 0 := by
    rw [hkeep zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hzero]
  obtain ⟨PX, hPX⟩ : ∃ p, y₀.regs px = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, y₀.regs pq = p := ⟨_, rfl⟩
  rw [hPX] at hX hXe r_px
  rw [hPQ] at hq r_pq
  -- the inputs, in the current memory
  have hXy : Holds w y.mem PX X :=
    hX.of_eqOn fun a _ ha => hmem a (lt_of_lt_of_le ha hXe)
  have hqy : NatAt w y.mem PQ d.den F :=
    (hq.mono_mem fun a ha => hmem a ha).mono (by omega)
  -- the sizes
  have hlog : Nat.log 2 X + 1 ≤ ratBits d := log_X_le d
  have hKb : K ≤ b := by
    have := numDigits_le X; rw [hK]; omega
  have hjb : j + 1 ≤ b := by omega
  have hL₀le : L₀ ≤ 3 * j := hL₀ ▸ length_pre_le _ _ _
  have hdig := dig_le_three X j
  have hLnext : (pre d.den X (j + 1)).length = L₀ + dig X j := by
    rw [pre_succ, List.length_append, List.length_replicate, hL₀]
  have hL₁le : L₀ + dig X j ≤ 3 * K := by
    have := length_pre_le d.den X (j + 1); omega
  have hjA : (j + 1) * A ≤ K * A := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hfits : ∀ v, v ≤ V + 3 * K + 4 + K * A → Fits w v := fun v hv => hfit.of_le hv
  have hzlog : Nat.log 2 (((2 ^ j : ℕ) : ℤ).natAbs) + 1 = j + 1 := by
    rw [Int.natAbs_natCast, Nat.log_pow (by norm_num)]
  have hzd : digitLen w (((2 ^ j : ℕ) : ℤ).natAbs) ≤ j + 1 := by
    have := digitLen_le_log hw (((2 ^ j : ℕ) : ℤ).natAbs); omega
  have hqlog : Nat.log 2 d.den + 1 ≤ b := by unfold ratBits at hb; omega
  have hqd : digitLen w d.den ≤ b := by have := digitLen_le_log hw d.den; omega
  have hRMt := RatMake.time_mono (n := Nat.log 2 (((2 ^ j : ℕ) : ℤ).natAbs) + 1 +
    (Nat.log 2 d.den + 1)) (n' := 2 * b) (l := digitLen w (((2 ^ j : ℕ) : ℤ).natAbs) +
    digitLen w d.den) (l' := 2 * b) (by omega) (by omega)
  have hRMa := RatMake.alloc_mono (n := Nat.log 2 (((2 ^ j : ℕ) : ℤ).natAbs) + 1 +
    (Nat.log 2 d.den + 1)) (n' := 2 * b) (l := digitLen w (((2 ^ j : ℕ) : ℤ).natAbs) +
    digitLen w d.den) (l' := 2 * b) (by omega) (by omega)
  have hAdef : A = RatMake.alloc (2 * b) (2 * b) + b + 3 := hA.symm
  -- 1. the bit `2 j`
  have hfX : Fits w (blockEnd w PX X) := hfits _ (by omega)
  have hf2j : Fits w (j + j) := hfits _ (by omega)
  have hf2j1 : Fits w (j + j + 1) := hfits _ (by omega)
  unfold body
  wram_exec [hj, r_px, r_half]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs (natBank (k := 11) (n := 78) (by norm_num) NatTestBit.pa) = PX := by
    subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 11) (n := 78) (by norm_num) NatTestBit.half) = w / 2 := by
    subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank (k := 11) (n := 78) (by norm_num) NatTestBit.kk) = j + j := by
    subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (NatTestBit.exec hw (x₁.comap (natBank (k := 11) (n := 78) (by norm_num)))
    (A := X) e₂ (by show Fits w (x₁.regs (natBank _ NatTestBit.kk)); rw [e₃]; exact hf2j)
    (by show Holds w x₁.mem (x₁.regs (natBank _ NatTestBit.pa)) _; rw [e₁, em₁]; exact hXy)
    (by show Fits w (blockEnd w (x₁.regs (natBank _ NatTestBit.pa)) _); rw [e₁]; exact hfX))
    renamed (natBank_injective _) with y₁ ⟨⟨hb₁, hm₁, hpa₁, hhalf₁, -⟩, hfr₁⟩
  simp only [e₃] at hb₁
  have hb₁' : y₁.regs tBit = (if X.testBit (j + j) then 1 else 0) := hb₁
  have k₁ : ∀ q : Fin 78, 11 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hfr₁ q (natBank_ne _ hq)
  have y₁t : y₁.regs t = j + j := by rw [k₁ t (by decide)]; subst hx₁; wram_simp
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [r_one]
  -- 2. the bit `2 j + 1`
  wram_exec [hb₁', y₁t, y₁one]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rw [← em₁, ← hm₁]; rfl
  have f₁ : x₂.regs (natBank (k := 11) (n := 78) (by norm_num) NatTestBit.pa) = PX := by
    subst hx₂; wram_simp; rw [hpa₁, e₁]
  have f₂ : x₂.regs (natBank (k := 11) (n := 78) (by norm_num) NatTestBit.half) = w / 2 := by
    subst hx₂; wram_simp; rw [hhalf₁, e₂]
  have f₃ : x₂.regs (natBank (k := 11) (n := 78) (by norm_num) NatTestBit.kk) = j + j + 1 := by
    subst hx₂; wram_simp
  wram_call (NatTestBit.exec hw (x₂.comap (natBank (k := 11) (n := 78) (by norm_num)))
    (A := X) f₂ (by show Fits w (x₂.regs (natBank _ NatTestBit.kk)); rw [f₃]; exact hf2j1)
    (by show Holds w x₂.mem (x₂.regs (natBank _ NatTestBit.pa)) _; rw [f₁, em₂]; exact hXy)
    (by show Fits w (blockEnd w (x₂.regs (natBank _ NatTestBit.pa)) _); rw [f₁]; exact hfX))
    renamed (natBank_injective _) with y₂ ⟨⟨hb₂, hm₂, -, -, -⟩, hfr₂⟩
  simp only [f₃] at hb₂
  have hb₂' : y₂.regs tBit = (if X.testBit (j + j + 1) then 1 else 0) := hb₂
  have k₂ : ∀ q : Fin 78, 11 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hfr₂ q (natBank_ne _ hq)
  have y₂cc : y₂.regs cc = (if X.testBit (j + j) then 1 else 0) := by
    rw [k₂ cc (by decide)]; subst hx₂; wram_simp
  have kx₂ : ∀ q : Fin 78, 57 ≤ q.val → q ≠ cc → q ≠ t → y₂.regs q = y.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ tK := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ tPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ tHalf := RatVec.fin_ne_of_lt hq (by decide)
    rw [k₂ q (by omega)]
    have : x₂.regs q = y₁.regs q := by subst hx₂; wram_simp
    rw [this, k₁ q (by omega)]
    subst hx₁; wram_simp
  have y₂pp : y₂.regs pp = PP := by
    rw [kx₂ pp (by decide) (by decide) (by decide), hPP]
  have y₂pq : y₂.regs pq = PQ := by
    rw [kx₂ pq (by decide) (by decide) (by decide), r_pq]
  have y₂beta : y₂.regs beta = radix w := by
    rw [kx₂ beta (by decide) (by decide) (by decide), r_beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [kx₂ half (by decide) (by decide) (by decide), r_half]
  have y₂fr : y₂.regs frontier = F := by
    rw [kx₂ frontier (by decide) (by decide) (by decide), hFr]
  have hdigX : (if X.testBit (j + j) then 1 else 0) +
      ((if X.testBit (j + j + 1) then 1 else 0) + (if X.testBit (j + j + 1) then 1 else 0)) =
      dig X j := by
    rw [dig_eq_testBit, show 2 * j = j + j by ring]; ring
  have hfc : Fits w (dig X j) := hfits _ (by omega)
  have hfc' : Fits w ((if X.testBit (j + j + 1) then 1 else 0) +
      (if X.testBit (j + j + 1) then 1 else 0)) := hfits _ (by split_ifs <;> omega)
  -- 3. the rational `2 ^ j / q`
  wram_exec [hb₂', y₂cc, hdigX, y₂pp, y₂pq, y₂beta, y₂half, y₂fr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y.mem := by subst hx₃; rw [← em₂, ← hm₂]; rfl
  have g₁ : x₃.regs (natBank (k := 57) (n := 78) (by norm_num) RatMake.pa) = PP := by
    subst hx₃; wram_simp
  have g₂ : x₃.regs (natBank (k := 57) (n := 78) (by norm_num) RatMake.pb) = PQ := by
    subst hx₃; wram_simp
  have g₃ : x₃.regs (natBank (k := 57) (n := 78) (by norm_num) RatMake.beta) = radix w := by
    subst hx₃; wram_simp
  have g₄ : x₃.regs (natBank (k := 57) (n := 78) (by norm_num) RatMake.half) = w / 2 := by
    subst hx₃; wram_simp
  have g₅ : x₃.regs (natBank (k := 57) (n := 78) (by norm_num) RatMake.frontier) = F := by
    subst hx₃; wram_simp
  wram_call (RatMake.exec hw (x₃.comap (natBank (k := 57) (n := 78) (by norm_num)))
    (z := ((2 ^ j : ℕ) : ℤ)) (d := d.den) (f := F) g₃ g₄ g₅
    (by show IntAt w x₃.mem (x₃.regs (natBank _ RatMake.pa)) _ F; rw [g₁, em₃]; exact hP)
    (by show NatAt w x₃.mem (x₃.regs (natBank _ RatMake.pb)) _ F; rw [g₂, em₃]; exact hqy)
    d.den_pos (hfits _ (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hR₃, hR₃a, hR₃b, hF₃, hmem₃, -, -, -, -⟩, hfr₃⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F',
      y₃.regs (natBank (k := 57) (n := 78) (by norm_num) RatMake.frontier) = F' :=
    ⟨_, rfl⟩
  rw [hF₁] at hR₃ hF₃
  have hres₃' : y₃.regs kRes = F := hres₃
  have hF₁' : y₃.regs kFrontier = F₁ := hF₁
  have hFF₁ : F + 1 < F₁ := hR₃.1
  have k₃ : ∀ q : Fin 78, 57 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hfr₃ q (natBank_ne _ hq)
  have kx₃ : ∀ q : Fin 78, 57 ≤ q.val → q ≠ cc → q ≠ t → q ≠ s → y₃.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ kPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ kPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [k₃ q hq, ← kx₂ q hq h₁ h₂]
    subst hx₃; wram_simp
  have y₃cc : y₃.regs cc = dig X j := by rw [k₃ cc (by decide)]; subst hx₃; wram_simp
  have y₃zero : y₃.regs zero = 0 := by
    rw [kx₃ zero (by decide) (by decide) (by decide) (by decide), r_zero]
  have y₃one : y₃.regs one = 1 := by
    rw [kx₃ one (by decide) (by decide) (by decide) (by decide), r_one]
  -- 4. the copies
  have hfo : Fits w (V + 1 + L₀ + dig X j) := hfits _ (by omega)
  wram_exec [hres₃', hF₁']
  refine WP.name fun x₄ hx₄ => ?_
  have x₄rr : x₄.regs rr = F := by subst hx₄; wram_simp
  have x₄one : x₄.regs one = 1 := by subst hx₄; wram_simp [y₃one]
  have x₄jj : x₄.regs jj = 0 := by subst hx₄; wram_simp
  have x₄cc : x₄.regs cc = dig X j := by subst hx₄; wram_simp [y₃cc]
  have x₄y₃ : ∀ q : Fin 78, q ≠ rr → q ≠ frontier → q ≠ jj → x₄.regs q = y₃.regs q := by
    intro q h₁ h₂ h₃; subst hx₄; wram_simp
  have x₄out : x₄.regs out = V + 1 + L₀ := by
    rw [x₄y₃ out (by decide) (by decide) (by decide),
      kx₃ out (by decide) (by decide) (by decide) (by decide), hout]
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  obtain ⟨y₄, hrun₄, ⟨hregs₄, hout₄, hpre₄, hrest₄⟩, -⟩ := ExecWithin.loop_count
    (index := jj) (limit := cc) (N := dig X j) (T := 3) (body := copyBody)
    (CopyInv x₄ (V + 1 + L₀) F)
    (fun y hy => by rw [hy.1 cc (by decide) (by decide), x₄cc])
    (copy_exec x₄ x₄rr x₄one hfo) (by rw [x₄jj]; omega)
    ⟨fun _ _ _ => rfl, by rw [x₄jj, x₄out]; rfl, fun i hi => by rw [x₄jj] at hi; omega,
      fun _ _ => rfl⟩
  rw [x₄jj, Nat.sub_zero] at hrun₄
  refine WP.of_execWithin hrun₄ ?_
  have y₄x₄ : ∀ q : Fin 78, q ≠ out → q ≠ jj → y₄.regs q = x₄.regs q := hregs₄
  have y₄fr : y₄.regs frontier = F₁ := by
    rw [y₄x₄ frontier (by decide) (by decide)]; subst hx₄; wram_simp
  have y₄zero : y₄.regs zero = 0 := by
    rw [y₄x₄ zero (by decide) (by decide), x₄y₃ zero (by decide) (by decide) (by decide),
      y₃zero]
  have y₄pp : y₄.regs pp = PP := by
    rw [y₄x₄ pp (by decide) (by decide), x₄y₃ pp (by decide) (by decide) (by decide),
      kx₃ pp (by decide) (by decide) (by decide) (by decide), hPP]
  have y₄one : y₄.regs one = 1 := by rw [y₄x₄ one (by decide) (by decide), x₄one]
  have y₄beta : y₄.regs beta = radix w := by
    rw [y₄x₄ beta (by decide) (by decide), x₄y₃ beta (by decide) (by decide) (by decide),
      kx₃ beta (by decide) (by decide) (by decide) (by decide), r_beta]
  -- 5. the integer `2 ^ (j + 1)`
  have hfF₁ : Fits w (F₁ + 1) := hfits _ (by omega)
  have hfPP : Fits w (PP + 1) := hfits _ (by have := hP.lt; omega)
  have hf0 : Fits w 0 := hfits _ (by omega)
  wram_exec [y₄fr, y₄zero, y₄pp, y₄one, y₄beta]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = Function.update y₄.mem F₁ 0 := by
    subst hx₅; simp only [Data.write_mem, Data.set_mem]
  have hagree5 : ∀ a, V + 3 * K + 1 ≤ a → a < F → x₅.mem a = y.mem a := by
    intro a ha₁ ha₂
    rw [em₅, Function.update_of_ne (by omega), hrest₄ a (by omega), em₄, hmem₃ a ha₂, em₃]
  have hP₅ : IntAt w x₅.mem PP ((2 ^ j : ℕ) : ℤ) F :=
    hP.frame fun a ha ha' => hagree5 a (by omega) ha'
  have hblk : Holds w x₅.mem (PP + 1) (2 ^ j) ∧ blockEnd w (PP + 1) (2 ^ j) ≤ F := by
    have := hP₅.2; rwa [Int.natAbs_natCast] at this
  have h₅a : x₅.regs (natBank (k := 13) (n := 78) (by norm_num) NatShl1.pa) = PP + 1 := by
    subst hx₅; wram_simp
  have h₅b : x₅.regs (natBank (k := 13) (n := 78) (by norm_num) NatShl1.beta) = radix w := by
    subst hx₅; wram_simp
  have h₅f : x₅.regs (natBank (k := 13) (n := 78) (by norm_num) NatShl1.frontier) = F₁ + 1 := by
    subst hx₅; wram_simp
  have hd2j : digitLen w (2 ^ j) ≤ j + 1 := by
    have := digitLen_le_log hw (2 ^ j); rw [Nat.log_pow (by norm_num)] at this; omega
  wram_call (NatShl1.exec hw (x₅.comap (natBank (k := 13) (n := 78) (by norm_num)))
    (A := 2 ^ j) (f := F₁ + 1) h₅b h₅f
    (by show Holds w x₅.mem (x₅.regs (natBank _ NatShl1.pa)) _; rw [h₅a]; exact hblk.1)
    (by show blockEnd w (x₅.regs (natBank _ NatShl1.pa)) _ ≤ F₁ + 1; rw [h₅a]
        have := hblk.2; omega)
    (hfits _ (by unfold NatShl1.alloc; omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨-, hS₅, hE₅, hF₅, hmem₅, -, -⟩, hfr₅⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F',
      y₅.regs (natBank (k := 13) (n := 78) (by norm_num) NatShl1.frontier) = F' :=
    ⟨_, rfl⟩
  rw [hF₂] at hE₅ hF₅
  have hF₂' : y₅.regs sFrontier = F₂ := hF₂
  have hF₁F₂ : F₁ + 1 ≤ F₂ := by have := hE₅; unfold blockEnd at this; omega
  have k₅ : ∀ q : Fin 78, 13 ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hfr₅ q (natBank_ne _ hq)
  have kx : ∀ q : Fin 78, 57 ≤ q.val → q ≠ frontier → q ≠ cc → q ≠ out → q ≠ pp → q ≠ rr →
      q ≠ jj → q ≠ t → q ≠ s → q ≠ tt → y₅.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    have n₁ : q ≠ sPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ sBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ sFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [k₅ q (by omega), show x₅.regs q = y₄.regs q by subst hx₅; wram_simp, y₄x₄ q h₃ h₆,
      x₄y₃ q h₅ h₁ h₆, kx₃ q hq h₂ h₇ h₈]
  have y₅fr : y₅.regs frontier = F₁ := by
    rw [k₅ frontier (by decide), show x₅.regs frontier = y₄.regs frontier by subst hx₅; wram_simp,
      y₄fr]
  have y₅tt : y₅.regs tt = j := by
    rw [k₅ tt (by decide), show x₅.regs tt = y₄.regs tt by subst hx₅; wram_simp,
      y₄x₄ tt (by decide) (by decide), x₄y₃ tt (by decide) (by decide) (by decide),
      k₃ tt (by decide)]
    have : x₃.regs tt = y₂.regs tt := by subst hx₃; wram_simp
    rw [this, k₂ tt (by decide)]
    have : x₂.regs tt = y₁.regs tt := by subst hx₂; wram_simp
    rw [this, k₁ tt (by decide)]
    subst hx₁; wram_simp [hj]
  have y₅one : y₅.regs one = 1 := by
    rw [kx one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r_one]
  have y₅out : y₅.regs out = V + 1 + L₀ + dig X j := by
    rw [k₅ out (by decide), show x₅.regs out = y₄.regs out by subst hx₅; wram_simp, hout₄]
  have hfj1 : Fits w (j + 1) := hfits _ (by omega)
  wram_exec [y₅fr, hF₂', y₅tt, y₅one]
  -- the memory at the end
  have hagree : ∀ a, a < F → ¬(V + 1 + L₀ ≤ a ∧ a < V + 1 + L₀ + dig X j) →
      y₅.mem a = y.mem a := by
    intro a ha hn
    rw [hmem₅ a (by omega), em₅, Function.update_of_ne (by omega), hrest₄ a hn, em₄,
      hmem₃ a ha, em₃]
  have hnew : ∀ i < dig X j, y₅.mem (V + 1 + L₀ + i) = F := by
    intro i hi
    rw [hmem₅ _ (by omega), em₅, Function.update_of_ne (by omega), hpre₄ i hi]
  have hagreeR : ∀ a, F ≤ a → a < F₁ → y₅.mem a = y₃.mem a := by
    intro a ha ha'
    rw [hmem₅ a (by omega), em₅, Function.update_of_ne (by omega), hrest₄ a (by omega), em₄]
  have hRab : RatAbove w y₅.mem F (((((2 ^ j : ℕ) : ℤ) : ℚ)) / (d.den : ℚ)) F F₁ :=
    RatAbove.frame ⟨le_rfl, by omega, by omega, hR₃⟩ fun a ha ha' => hagreeR a ha ha'
  have hval : ((((2 ^ j : ℕ) : ℤ) : ℚ)) / (d.den : ℚ) = (2 : ℚ) ^ j / d.den := by push_cast; rfl
  have hRMt' := hRMt
  have hS₅' : Holds w y₅.mem (F₁ + 1) (((2 ^ (j + 1) : ℕ) : ℤ).natAbs) := by
    rw [Int.natAbs_natCast, pow_succ, Nat.mul_comm]; exact hS₅
  have hE₅' : blockEnd w (F₁ + 1) (((2 ^ (j + 1) : ℕ) : ℤ).natAbs) ≤ F₂ := by
    rw [Int.natAbs_natCast, pow_succ, Nat.mul_comm]; exact hE₅
  have hsign : y₅.mem F₁ = 0 := by
    rw [hmem₅ F₁ (by omega), em₅, Function.update_self]
  refine ⟨?_, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · unfold bodyTime NatShl1.time NatTestBit.time; omega
  · wram_simp; rw [kx q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉]
    exact hkeep q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  · wram_simp; rw [y₅out, hLnext]; omega
  · wram_simp; omega
  · wram_simp
    refine ⟨by rw [hsign]; simp, hS₅', hE₅'⟩
  · wram_simp; omega
  · wram_simp
    have i₁ : F₁ ≤ F + RatMake.alloc (2 * b) (2 * b) := le_trans hF₃ (by omega)
    have i₂ : F₂ ≤ F₁ + 1 + (b + 2) := by unfold NatShl1.alloc at hF₅; omega
    have i₃ : F + A ≤ V + 3 * K + 4 + (j + 1) * A := by rw [hsA]; omega
    omega
  · wram_simp
    rw [hLnext] at hk
    rw [pre_succ_getD _ _ _ _ (by rw [hLnext]; exact hk), hL₀]
    by_cases hkL : k < L₀
    · rw [ite_eq_left hkL]
      have e : y₅.mem (V + 1 + k) = y.mem (V + 1 + k) := hagree _ (by omega) (by omega)
      rw [e]
      exact (RatAbove.frame (hent k hkL) fun a ha ha' => by
        have : ¬(V + 1 + L₀ ≤ a ∧ a < V + 1 + L₀ + dig X j) := by
          have := hL₁le; intro hc; omega
        rw [hagree a ha' this]).mono (by omega)
    · rw [ite_eq_right hkL]
      have e : y₅.mem (V + 1 + k) = F := by
        have := hnew (k - L₀) (by omega)
        rwa [show V + 1 + L₀ + (k - L₀) = V + 1 + k by omega] at this
      rw [e, ← hval]
      exact (hRab.anti (by omega)).mono (by omega)
  · wram_simp
    rw [hagree a (by omega) (by omega), hmem a ha]

/-! #### The program -/

/-- `2 ≤ ratBits d`. -/
theorem two_le_ratBits (d : ℚ) : 2 ≤ ratBits d := by unfold ratBits; omega

/-- **The square-root list on the word RAM.** For `w ≥ 2`, a rational `d` at `pd` below the
frontier `f` (`RatAt`) with `ratBits d ≤ b`, the radix in `beta`, the half width `w / 2` in
`half`, and the largest address `f + alloc b` fitting a word, the program writes the vector of
`sqrtList d` (`VecAt`, at the address in `res`, at or above `f`, with all its cells and entries at
or above `f`: `VecAbove`) and advances the frontier past it, at most to `f + alloc b`, within
`time b` instructions. Memory below `f`, the radix, `half` and `pd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 78) {d : ℚ} {f b : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpd : RatAt w x.mem (x.regs pd) d f) (hb : ratBits d ≤ b)
    (hfit : Fits w (f + alloc b)) :
    ∃ y, ExecWithin w program x y (time b) ∧
      VecAbove w y.mem (y.regs res) (sqrtVec d) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pd = x.regs pd := by
  have hb2 := two_le_ratBits d
  have hal : alloc b = NatMul.alloc b b + 3 * b + 4 + b * bodyAlloc b := rfl
  have hfits : ∀ v, v ≤ f + alloc b → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨P, hP⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  have hpd' := hpd
  rw [hP] at hpd'
  obtain ⟨-, -, hden⟩ := hpd'
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (setup_exec hw x hbeta hhalf hf hpd hb (hfits _ (by omega))) with x₁
    ⟨a_one, a_two, a_three, a_zero, a_pq, a_px, a_X, a_XE, a_F, a_kk, a_mem, a_beta, a_half, a_pd⟩
  obtain ⟨V, hV⟩ : ∃ V, x₁.regs frontier = V := ⟨_, rfl⟩
  rw [hV] at a_XE a_F
  obtain ⟨K, hKdef⟩ : ∃ K, numDigits (d.num.natAbs * d.den) = K := ⟨_, rfl⟩
  rw [hKdef] at a_kk
  have hlog : Nat.log 2 (d.num.natAbs * d.den) + 1 ≤ ratBits d := log_X_le d
  have hKb : K ≤ b := by have := numDigits_le (d.num.natAbs * d.den); omega
  have hfV : f ≤ V := by have := a_XE; unfold blockEnd at this; omega
  have hKA : K * bodyAlloc b ≤ b * bodyAlloc b := Nat.mul_le_mul_right _ hKb
  refine WP.seq ?_
  wram_call (header_exec x₁ (F := V) (K := K) hV a_kk a_one a_three a_zero
    (hfits _ (by omega))) with x₂
    ⟨b_res, b_out, b_pp, b_fr, b_tt, b_m₀, b_m₁, b_m₂, b_mem, b_regs⟩
  -- the digit loop
  have hkeep₂ : ∀ q : Fin 78, q ≠ res → q ≠ out → q ≠ t → q ≠ frontier → q ≠ pp → q ≠ tt →
      x₂.regs q = x₁.regs q := b_regs
  have c_beta : x₂.regs beta = radix w := by
    rw [hkeep₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      a_beta]
  have c_half : x₂.regs half = w / 2 := by
    rw [hkeep₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      a_half]
  have c_one : x₂.regs one = 1 := by
    rw [hkeep₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_one]
  have c_zero : x₂.regs zero = 0 := by
    rw [hkeep₂ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      a_zero]
  have c_kk : x₂.regs kk = K := by
    rw [hkeep₂ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_kk]
  have c_px : x₂.regs px = f := by
    rw [hkeep₂ px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_px]
  have c_pq : x₂.regs pq = x.mem (P + 1) := by
    rw [hkeep₂ pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_pq,
      hP]
  have c_X : Holds w x₂.mem (x₂.regs px) (d.num.natAbs * d.den) := by
    rw [c_px]
    exact a_X.of_eqOn fun a _ ha => b_mem a (by have := lt_of_lt_of_le ha a_XE; omega)
  have c_XE : blockEnd w (x₂.regs px) (d.num.natAbs * d.den) ≤ V := by rw [c_px]; exact a_XE
  have c_q : NatAt w x₂.mem (x₂.regs pq) d.den V := by
    rw [c_pq]
    refine (hden.mono_mem fun a ha => ?_).mono hfV
    rw [b_mem a (by omega), a_mem a ha]
  have hfitL : Fits w (V + 3 * K + 4 + K * bodyAlloc b) := hfits _ (by omega)
  have hinit : Inv w d V K (bodyAlloc b) x₂ (x₂.regs tt) x₂ := by
    rw [b_tt]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => rfl, by rw [b_out]; rfl, by rw [b_pp], ?_,
      by rw [b_fr], by rw [b_fr]; omega, fun k hk => absurd hk (by simp [pre_zero]),
      fun _ _ => rfl⟩
    rw [b_pp, b_fr]
    have hd1 := NatAddBit.digitLen_one hw
    refine ⟨by rw [b_m₀]; simp, ⟨?_, ?_⟩⟩
    · rw [show ((2 ^ 0 : ℕ) : ℤ).natAbs = 1 by simp]
      exact NatAddBit.holds_one hw
        (by rw [show V + 3 * K + 1 + 1 = V + 3 * K + 2 by omega]; exact b_m₁)
        (by rw [show V + 3 * K + 1 + 1 + 1 = V + 3 * K + 3 by omega]; exact b_m₂)
    · rw [show ((2 ^ 0 : ℕ) : ℤ).natAbs = 1 by simp]
      unfold blockEnd; rw [hd1]
  obtain ⟨y₃, hrun₃, hP₃, -⟩ := ExecWithin.loop_count (index := tt) (limit := kk) (N := K)
    (body := body) (Inv w d V K (bodyAlloc b) x₂)
    (fun y hy => by
      rw [hy.1 kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), c_kk])
    (body_exec hw (y₀ := x₂) hKdef.symm hb c_beta c_half c_one c_zero c_X c_XE c_q hfitL)
    (by rw [b_tt]; exact Nat.zero_le _) hinit
  rw [b_tt, Nat.sub_zero] at hrun₃
  refine WP.seq (WP.of_execWithin hrun₃ ?_)
  obtain ⟨hkeep₃, hout₃, -, -, hF0₃, hF₃, hent₃, hmem₃⟩ := hP₃
  have d_res : y₃.regs res = V := by
    rw [hkeep₃ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), b_res]
  have d_one : y₃.regs one = 1 := by
    rw [hkeep₃ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), c_one]
  obtain ⟨L, hL⟩ : ∃ L, (pre d.den (d.num.natAbs * d.den) K).length = L := ⟨_, rfl⟩
  rw [hL] at hout₃ hent₃
  have hLen : (sqrtList d).length = L := by rw [← hL, sqrtList_eq_pre, hKdef]
  have hLK : L ≤ 3 * K := hL ▸ length_pre_le _ _ _
  have hf₁ : Fits w (V + 1 + L - V) := hfits _ (by omega)
  have hf₂ : Fits w (V + 1 + L - V - 1) := hfits _ (by omega)
  have hfV' : Fits w V := hfits _ (by omega)
  have hlist : sqrtList d = pre d.den (d.num.natAbs * d.den) K := by
    rw [sqrtList_eq_pre, hKdef]
  have hent' : ∀ i : Fin (sqrtList d).length, RatAbove w y₃.mem (y₃.mem (V + 1 + i))
      (sqrtVec d i) (V + 3 * K + 1) (y₃.regs frontier) := by
    intro i
    have hi : (i : ℕ) < L := hLen ▸ i.2
    have e : (pre d.den (d.num.natAbs * d.den) K).getD i 0 = sqrtVec d i := by
      rw [← hlist]; exact List.getD_eq_getElem _ _ i.2
    have := hent₃ i hi
    rwa [e] at this
  have hrest : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), b_mem a (by omega), a_mem a ha]
  have e_beta : y₃.regs beta = radix w := by
    rw [hkeep₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), c_beta]
  have e_half : y₃.regs half = w / 2 := by
    rw [hkeep₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), c_half]
  have e_pd : y₃.regs pd = P := by
    rw [hkeep₃ pd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
      hkeep₂ pd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_pd, hP]
  have hTK : K * (bodyTime b + 2) ≤ b * (bodyTime b + 2) := Nat.mul_le_mul_right _ hKb
  unfold finish
  wram_exec [hout₃, d_res, d_one]
  refine ⟨by unfold time; omega, ⟨by wram_simp [d_res]; exact hfV, ⟨by wram_simp [d_res]; omega,
    by wram_simp [d_res]; omega, fun i => ?_⟩, fun i => ?_⟩, by wram_simp; omega,
    fun a ha => ?_, by wram_simp; exact e_beta, by wram_simp; exact e_half,
    by wram_simp; rw [e_pd, hP]⟩
  · wram_simp [d_res]
    exact ((hent' i).update_of_lt (show V < V + 3 * K + 1 by omega)).2.2.2
  · wram_simp [d_res]
    exact ((hent' i).update_of_lt (show V < V + 3 * K + 1 by omega)).anti (by omega)
  · wram_simp
    exact hrest a ha

/-- **The square-root list on renamed registers.** `SqrtListW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 78 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d : ℚ} {f b : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpd : RatAt w x.mem (x.regs (g pd)) d f) (hb : ratBits d ≤ b)
    (hfit : Fits w (f + alloc b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time b) ∧
      VecAbove w y.mem (y.regs (g res)) (sqrtVec d) f (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pd) = x.regs (g pd) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpd hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- `time` is monotone. -/
theorem time_mono {b b' : ℕ} (h : b ≤ b') : time b ≤ time b' := by
  unfold time bodyTime NatMul.time RatMake.time
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {b b' : ℕ} (h : b ≤ b') : alloc b ≤ alloc b' := by
  unfold alloc bodyAlloc NatMul.alloc RatMake.alloc
  gcongr

end SqrtListW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Products of denominators -/

namespace DenProdW

/-- The first operand of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 35 := 0
/-- The second operand of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 35 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 35 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 35 := 3
/-- The result of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 35 := 4
/-- The address of the pointer array (preserved). -/
abbrev pb : Fin 35 := 25
/-- The number of rationals (preserved). -/
abbrev cnt : Fin 35 := 26
/-- The address of the initial factor (preserved). -/
abbrev pa : Fin 35 := 27
/-- The radix (preserved). -/
abbrev beta : Fin 35 := 28
/-- The frontier. -/
abbrev frontier : Fin 35 := 29
/-- The result: the address of the product. -/
abbrev res : Fin 35 := 30
/-- Constant one. -/
abbrev one : Fin 35 := 31
/-- The index. -/
abbrev idx : Fin 35 := 32
/-- The address of the partial product. -/
abbrev acc : Fin 35 := 33
/-- Scratch. -/
abbrev t : Fin 35 := 34

/-- The rational `i`: its denominator times the partial product (`NatMul`). -/
def body : Code .standard 35 := ram[
  t ← pb + idx; t ← *t; t ← t + one; t ← *t;
  mPa ← acc; mPb ← t; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  acc ← mRes; frontier ← mFrontier; idx ← idx + one ]

/-- **The product of the denominators** of `k` rationals, given by the pointer cells
`pb, …, pb + k - 1`, times an initial factor. -/
def program : Code .standard 35 := ram[
  one ← #1; acc ← pa; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ];
  res ← acc ]

/-- The instruction bound, for `k` rationals and digit counts at most `ℓ`. -/
def time (k ℓ : ℕ) : ℕ := k * (NatMul.time ℓ ℓ + 13) + 6

/-- The cells allocated at the frontier. -/
def alloc (k ℓ : ℕ) : ℕ := k * NatMul.alloc ℓ ℓ

/-- The product of the denominators of `X 0, …, X (j - 1)`. -/
def prodDen (X : ℕ → ℚ) (j : ℕ) : ℕ := ∏ i ∈ Finset.range j, (X i).den

/-- The recursion of `prodDen`. -/
theorem prodDen_succ (X : ℕ → ℚ) (j : ℕ) : prodDen X (j + 1) = prodDen X j * (X j).den :=
  Finset.prod_range_succ _ _

/-- `prodDen` is positive. -/
theorem prodDen_pos (X : ℕ → ℚ) (j : ℕ) : 0 < prodDen X j :=
  Finset.prod_pos fun i _ => (X i).den_pos

/-- `prodDen` is monotone in the number of factors. -/
theorem prodDen_mono (X : ℕ → ℚ) {j j' : ℕ} (h : j ≤ j') : prodDen X j ≤ prodDen X j' := by
  induction j' with
  | zero => rw [Nat.le_zero.1 h]
  | succ j' ih =>
    rcases Nat.lt_or_ge j (j' + 1) with h' | h'
    · rw [prodDen_succ]
      exact (ih (by omega)).trans (Nat.le_mul_of_pos_right _ (X j').den_pos)
    · rw [show j = j' + 1 by omega]

/-- The invariant of the loop after `j` rationals. -/
def Inv (w : ℕ) (x : Data 35) (X : ℕ → ℚ) (A₀ f A : ℕ) (j : ℕ) (y : Data 35) : Prop :=
  y.regs pb = x.regs pb ∧ y.regs cnt = x.regs cnt ∧ y.regs pa = x.regs pa ∧
    y.regs beta = x.regs beta ∧ y.regs one = 1 ∧
    NatAt w y.mem (y.regs acc) (A₀ * prodDen X j) (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + j * A ∧ (∀ a < f, y.mem a = x.mem a)

/-- One round of the loop: the product with the next denominator. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 35) {X : ℕ → ℚ} {k A₀ f ℓ : ℕ}
    (hbeta : x.regs beta = radix w)
    (hpb : ∀ i < k, RatAt w x.mem (x.mem (x.regs pb + i)) (X i) f)
    (hpbf : x.regs pb + k ≤ f)
    (hℓ : digitLen w (A₀ * prodDen X k) ≤ ℓ) (hℓ' : ∀ i < k, digitLen w (X i).den ≤ ℓ)
    (hfit : Fits w (f + alloc k ℓ)) (y : Data 35)
    (hy : Inv w x X A₀ f (NatMul.alloc ℓ ℓ) (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (NatMul.time ℓ ℓ + 11) ∧
      Inv w x X A₀ f (NatMul.alloc ℓ ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pb, g_cnt, g_pa, g_beta, g_one, hacc, hF0, hF, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ : ∃ p, y.regs acc = p := ⟨_, rfl⟩
  rw [hFr] at hacc hF0 hF
  rw [hAc] at hacc
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPB] at hpb hpbf g_pb
  have hR : RatAt w y.mem (y.mem (PB + j)) (X j) F := by
    rw [hmem (PB + j) (by omega)]
    exact ((hpb j hlt).mono_mem fun a ha => hmem a ha).mono hF0
  obtain ⟨hR1, -, hden⟩ := hR
  have hjA : (j + 1) * NatMul.alloc ℓ ℓ ≤ k * NatMul.alloc ℓ ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * NatMul.alloc ℓ ℓ = j * NatMul.alloc ℓ ℓ + NatMul.alloc ℓ ℓ :=
    Nat.succ_mul _ _
  have hal : alloc k ℓ = k * NatMul.alloc ℓ ℓ := rfl
  have hla : digitLen w (A₀ * prodDen X j) ≤ ℓ :=
    (digitLen_mono (Nat.mul_le_mul_left _ (prodDen_mono X hlt.le))).trans hℓ
  have hlb := hℓ' j hlt
  have hTm := SqrtListW.natMul_time_mono hla hlb
  have hAm := SqrtListW.natMul_alloc_mono hla hlb
  have hfa : Fits w (PB + j) := hfit.of_le (by omega)
  have hfb : Fits w (y.mem (PB + j) + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pb, hj, g_one, hAc, g_beta, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank (k := 25) (n := 35) (by norm_num) NatMul.pa) = Ac := by
    subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 25) (n := 35) (by norm_num) NatMul.pb) =
      y.mem (y.mem (PB + j) + 1) := by
    subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank (k := 25) (n := 35) (by norm_num) NatMul.beta) = radix w := by
    subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs (natBank (k := 25) (n := 35) (by norm_num) NatMul.frontier) = F := by
    subst hx₁; wram_simp
  wram_call (NatMul.exec hw (x₁.comap (natBank (k := 25) (n := 35) (by norm_num)))
    (A := A₀ * prodDen X j) (B := (X j).den) (f := F) e₃ e₄
    (by show Holds w x₁.mem (x₁.regs (natBank _ NatMul.pa)) _; rw [e₁, em₁]; exact hacc.1)
    (by show blockEnd w (x₁.regs (natBank _ NatMul.pa)) _ ≤ F; rw [e₁]; exact hacc.2)
    (by show Holds w x₁.mem (x₁.regs (natBank _ NatMul.pb)) _; rw [e₂, em₁]; exact hden.1)
    (by show blockEnd w (x₁.regs (natBank _ NatMul.pb)) _ ≤ F; rw [e₂]; exact hden.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hP₁, hE₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F',
      y₁.regs (natBank (k := 25) (n := 35) (by norm_num) NatMul.frontier) = F' :=
    ⟨_, rfl⟩
  rw [hF₁r] at hE₁ hF₁
  have hres₁' : y₁.regs mRes = F := hres₁
  have hF₁' : y₁.regs mFrontier = F₁ := hF₁r
  have k₁ : ∀ q : Fin 35, 25 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := by
    intro q hq h₁
    rw [hout₁ q (natBank_ne _ hq)]
    have n₁ : q ≠ mPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁idx : y₁.regs idx = j := by rw [k₁ idx (by decide) (by decide), hj]
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  have hFF : F ≤ F₁ := by have := hE₁; unfold blockEnd at this; omega
  wram_exec [hres₁', hF₁', y₁one, y₁idx]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₁ pb (by decide) (by decide), g_pb, hPB]
  · wram_simp; rw [k₁ cnt (by decide) (by decide), g_cnt]
  · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa]
  · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
  · wram_simp; exact y₁one
  · wram_simp
    rw [prodDen_succ, ← Nat.mul_assoc]
    exact ⟨hP₁, hE₁⟩
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hmem₁ a (by omega), em₁, hmem a ha]

/-- **The product of denominators.** For `w ≥ 2`, `k` rationals `X 0, …, X (k - 1)` given by the
pointer cells `pb, …, pb + k - 1` below the frontier `f`, an initial factor `A₀` at `pa`
(`NatAt`), digit counts of the denominators and of the final product at most `ℓ`, the radix in
`beta`, and the largest address `f + alloc k ℓ` fitting a word, the program leaves in `res` the
address of the block of `A₀ ∏ᵢ den (X i)` (below the final frontier), within `time k ℓ`
instructions. Memory below `f`, the radix, `pb`, `cnt` and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 35) {X : ℕ → ℚ} {k A₀ f ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hcnt : x.regs cnt = k)
    (hpa : NatAt w x.mem (x.regs pa) A₀ f)
    (hpb : ∀ i < k, RatAt w x.mem (x.mem (x.regs pb + i)) (X i) f)
    (hpbf : x.regs pb + k ≤ f)
    (hℓ : digitLen w (A₀ * prodDen X k) ≤ ℓ) (hℓ' : ∀ i < k, digitLen w (X i).den ≤ ℓ)
    (hfit : Fits w (f + alloc k ℓ)) :
    ∃ y, ExecWithin w program x y (time k ℓ) ∧
      NatAt w y.mem (y.regs res) (A₀ * prodDen X k) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pb = x.regs pb ∧ y.regs cnt = k ∧
      y.regs pa = x.regs pa := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec []
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x X A₀ f (NatMul.alloc ℓ ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, ?_, by subst hx₀; wram_simp [hf]; omega,
      by subst hx₀; wram_simp [hf]; omega, fun a _ => by subst hx₀; wram_simp⟩
    have : prodDen X 0 = 1 := rfl
    rw [this, Nat.mul_one]
    subst hx₀; wram_simp [hf]; exact hpa
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt) (N := k)
    (body := body) (Inv w x X A₀ f (NatMul.alloc ℓ ℓ))
    (fun y hy => by rw [hy.2.1, hcnt])
    (body_exec hw x hbeta hpb hpbf hℓ hℓ' hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pb, g_cnt, g_pa, g_beta, -, hacc, hF0, hF, hmem⟩ := hPy
  have hT : k * (NatMul.time ℓ ℓ + 11 + 2) = k * (NatMul.time ℓ ℓ + 13) := by ring
  wram_exec []
  refine ⟨by unfold time; omega, by wram_simp; exact hacc, by wram_simp; exact hF0,
    by wram_simp; unfold alloc; omega, fun a ha => by wram_simp; exact hmem a ha,
    by wram_simp; rw [g_beta, hbeta], by wram_simp; exact g_pb,
    by wram_simp; rw [g_cnt, hcnt], by wram_simp; exact g_pa⟩

/-- `DenProdW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 35 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {X : ℕ → ℚ} {k A₀ f ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hcnt : x.regs (g cnt) = k) (hpa : NatAt w x.mem (x.regs (g pa)) A₀ f)
    (hpb : ∀ i < k, RatAt w x.mem (x.mem (x.regs (g pb) + i)) (X i) f)
    (hpbf : x.regs (g pb) + k ≤ f)
    (hℓ : digitLen w (A₀ * prodDen X k) ≤ ℓ) (hℓ' : ∀ i < k, digitLen w (X i).den ≤ ℓ)
    (hfit : Fits w (f + alloc k ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k ℓ) ∧
      NatAt w y.mem (y.regs (g res)) (A₀ * prodDen X k) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g cnt) = k ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hcnt hpa hpb hpbf hℓ hℓ' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end DenProdW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The square-root lists of all pivots -/

namespace SqrtsW

open Algorithm GramRealizeW

/-- The rational of `SqrtListW` (bank register `SqrtListW.pd`). -/
abbrev qPd : Fin 89 := 57
/-- The radix of `SqrtListW` (bank register `SqrtListW.beta`). -/
abbrev qBeta : Fin 89 := 58
/-- The half width of `SqrtListW` (bank register `SqrtListW.half`). -/
abbrev qHalf : Fin 89 := 59
/-- The frontier of `SqrtListW` (bank register `SqrtListW.frontier`). -/
abbrev qFrontier : Fin 89 := 60
/-- The result of `SqrtListW` (bank register `SqrtListW.res`). -/
abbrev qRes : Fin 89 := 61
/-- The address of the vector `D` (preserved). -/
abbrev pd : Fin 89 := 78
/-- The radix (preserved). -/
abbrev beta : Fin 89 := 79
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 89 := 80
/-- The frontier. -/
abbrev frontier : Fin 89 := 81
/-- The result: the address of the pointer array of the lists, the initial frontier. -/
abbrev res : Fin 89 := 82
/-- Constant one. -/
abbrev one : Fin 89 := 83
/-- The length `r` of `D`. -/
abbrev dim : Fin 89 := 84
/-- The index `i`. -/
abbrev ii : Fin 89 := 85
/-- The total length of the lists. -/
abbrev nn : Fin 89 := 86
/-- Scratch. -/
abbrev t : Fin 89 := 87
/-- Scratch. -/
abbrev s : Fin 89 := 88

/-- The pivot `i`: `sqrtList (D i)` (`SqrtListW`), its address into the cell `i` of the pointer
array, and its length added to the total. -/
def body : Code .standard 89 := ram[
  t ← pd + one; t ← t + ii; t ← *t;
  qPd ← t; qBeta ← beta; qHalf ← half; qFrontier ← frontier;
  ⟪SqrtListW.program.rename (natBank (by norm_num))⟫;
  t ← qRes; s ← res + ii; *s ← t; frontier ← qFrontier;
  s ← *t; nn ← nn + s; ii ← ii + one ]

/-- **The square-root lists** `sqrtList (D i)` of the entries of a vector `D`: the pointer array of
`r` cells at the frontier, then `body` for `i = 0, …, r - 1`. -/
def program : Code .standard 89 := ram[
  one ← #1; dim ← *pd; res ← frontier; frontier ← frontier + dim; nn ← #0; ii ← #0;
  while ii < dim do [ ⟪body⟫ ] ]

/-- The instruction bound, for `r` entries of at most `b` bits. -/
def time (r b : ℕ) : ℕ := r * (SqrtListW.time b + 17) + 10

/-- The cells allocated at the frontier. -/
def alloc (r b : ℕ) : ℕ := r + r * SqrtListW.alloc b

/-- The total length of the lists of the first `i` entries. -/
def lenSum {r : ℕ} (D : Fin r → ℚ) (i : ℕ) : ℕ :=
  ∑ i' ∈ Finset.range i, (sqrtList (RatVec.vget D i')).length

/-- The recursion of `lenSum`. -/
theorem lenSum_succ {r : ℕ} (D : Fin r → ℚ) (i : ℕ) :
    lenSum D (i + 1) = lenSum D i + (sqrtList (RatVec.vget D i)).length :=
  Finset.sum_range_succ _ _

/-- The total length is the number of coordinates `blockDim D`. -/
theorem lenSum_eq_blockDim {r : ℕ} (D : Fin r → ℚ) : lenSum D r = blockDim D := by
  unfold lenSum blockDim
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold RatVec.vget
  simp [i.2]

/-- An entry of a vector, by a natural index. -/
theorem vget_of_lt {k : ℕ} (v : Fin k → ℚ) {i : ℕ} (h : i < k) : RatVec.vget v i = v ⟨i, h⟩ := by
  unfold RatVec.vget; simp [h]

/-- The invariant of the loop after `i` entries. -/
def Inv (w : ℕ) (x : Data 89) {r : ℕ} (D : Fin r → ℚ) (f A : ℕ) (i : ℕ) (y : Data 89) :
    Prop :=
  y.regs pd = x.regs pd ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
    y.regs res = f ∧ y.regs one = 1 ∧ y.regs dim = r ∧ y.regs nn = lenSum D i ∧
    lenSum D i ≤ i * A ∧ f + r ≤ y.regs frontier ∧ y.regs frontier ≤ f + r + i * A ∧
    (∀ i' (_h : i' < i) (hr : i' < r), VecAbove w y.mem (y.mem (f + i'))
      (SqrtListW.sqrtVec (D ⟨i', hr⟩)) (f + r) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- One round of the loop: the square-root list of the next pivot (`SqrtListW`). -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 89) {r : ℕ} {D : Fin r → ℚ} {f b : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hpd : VecAt w x.mem (x.regs pd) D f) (hb : ∀ i, ratBits (D i) ≤ b)
    (hfit : Fits w (f + alloc r b)) (y : Data 89)
    (hy : Inv w x D f (SqrtListW.alloc b) (y.regs ii) y) (hlt : y.regs ii < r) :
    ∃ z, ExecWithin w body y z (SqrtListW.time b + 15) ∧
      Inv w x D f (SqrtListW.alloc b) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pd, g_beta, g_half, g_res, g_one, g_dim, g_nn, hls, hF0, hF, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  rw [hPD] at hpd g_pd
  have hal : alloc r b = r + r * SqrtListW.alloc b := rfl
  have hiA : (i + 1) * SqrtListW.alloc b ≤ r * SqrtListW.alloc b := Nat.mul_le_mul_right _ hlt
  have hsA : (i + 1) * SqrtListW.alloc b = i * SqrtListW.alloc b + SqrtListW.alloc b :=
    Nat.succ_mul _ _
  have hpdf := hpd.1
  have hR : RatAt w y.mem (y.mem (PD + 1 + i)) (D ⟨i, hlt⟩) F := by
    rw [hmem (PD + 1 + i) (by omega)]
    exact ((hpd.2.2 ⟨i, hlt⟩).mono_mem fun a ha => hmem a ha).mono (by omega)
  have hfa : Fits w (PD + 1) := hfit.of_le (by omega)
  have hfb : Fits w (PD + 1 + i) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pd, g_one, hi, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank (k := 78) (n := 89) (by norm_num) SqrtListW.pd) =
      y.mem (PD + 1 + i) := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 78) (n := 89) (by norm_num) SqrtListW.beta) = radix w := by
    subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs (natBank (k := 78) (n := 89) (by norm_num) SqrtListW.half) = w / 2 := by
    subst hx₁; wram_simp [hhalf]
  have e₄ : x₁.regs (natBank (k := 78) (n := 89) (by norm_num) SqrtListW.frontier) = F := by
    subst hx₁; wram_simp
  wram_call (SqrtListW.exec hw (x₁.comap (natBank (k := 78) (n := 89) (by norm_num)))
    (d := D ⟨i, hlt⟩) (f := F) (b := b) e₂ e₃ e₄
    (by show RatAt w x₁.mem (x₁.regs (natBank _ SqrtListW.pd)) _ F; rw [e₁, em₁]; exact hR)
    (hb _) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hV₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F', y₁.regs (natBank (k := 78) (n := 89) (by norm_num) SqrtListW.frontier)
      = F' := ⟨_, rfl⟩
  obtain ⟨R, hRr⟩ : ∃ R, y₁.regs (natBank (k := 78) (n := 89) (by norm_num) SqrtListW.res) = R :=
    ⟨_, rfl⟩
  rw [hF₁r, hRr] at hV₁
  rw [hF₁r] at hF₁
  have hF₁' : y₁.regs qFrontier = F₁ := hF₁r
  have hRr' : y₁.regs qRes = R := hRr
  have k₁ : ∀ q : Fin 89, 78 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := by
    intro q hq h₁
    rw [hout₁ q (natBank_ne _ hq)]
    have n₁ : q ≠ qPd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ qHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide), g_res]
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), hi]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁nn : y₁.regs nn = lenSum D i := by rw [k₁ nn (by decide) (by decide), g_nn]
  have hRF : F ≤ R := hV₁.1
  have hlenR : y₁.mem R = (sqrtList (D ⟨i, hlt⟩)).length := hV₁.2.1.2.1
  have hlenle : (sqrtList (D ⟨i, hlt⟩)).length + 1 ≤ SqrtListW.alloc b := by
    have := hV₁.2.1.1; omega
  have hFF₁ : F ≤ F₁ := by have := hV₁.2.1.1; omega
  have hlen : lenSum D (i + 1) = lenSum D i + (sqrtList (D ⟨i, hlt⟩)).length := by
    rw [lenSum_succ, vget_of_lt D hlt]
  have hfi : Fits w (f + i) := hfit.of_le (by omega)
  have hfi1 : Fits w (i + 1) := hfit.of_le (by omega)
  have hfn : Fits w (lenSum D i + (sqrtList (D ⟨i, hlt⟩)).length) := hfit.of_le (by omega)
  have hRne : ∀ i' < r, R ≠ f + i' := fun i' hi' => by omega
  wram_exec [hRr', y₁res, y₁ii, hF₁', hlenR, y₁nn, y₁one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' hr => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₁ pd (by decide) (by decide), g_pd, hPD]
  · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; rw [k₁ dim (by decide) (by decide), g_dim]
  · wram_simp; rw [hlen]
  · rw [hlen]; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    by_cases hii : i' = i
    · subst hii
      wram_simp
      exact (hV₁.anti (by omega)).update_of_lt (by omega)
    · wram_simp
      rw [hmem₁ _ (by omega), em₁]
      exact (((hent i' (by omega) hr).mono_mem fun a ha => by rw [hmem₁ a ha, em₁]).mono
        hFF₁).update_of_lt (by omega)
  · wram_simp
    rw [hmem₁ a (by omega), em₁, hmem a ha]

/-- **The square-root lists of all pivots.** For `w ≥ 2`, a vector `D` of length `r` at `pd`
below the frontier `f` (`VecAt`) with entries of at most `b` bits, the radix in `beta`, the half
width `w / 2` in `half`, and the largest address `f + alloc r b` fitting a word, the program
writes at `f` (the address in `res`) an array of `r` cells, the cell `f + i` pointing to the vector
of `sqrtList (D i)` (`VecAbove`: all its cells at or above `f + r`), leaves the total length
`blockDim D` in `nn`, and advances the frontier, at most to `f + alloc r b`, within `time r b`
instructions. Memory below `f`, the radix, `half` and `pd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 89) {r : ℕ} {D : Fin r → ℚ} {f b : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpd : VecAt w x.mem (x.regs pd) D f) (hb : ∀ i, ratBits (D i) ≤ b)
    (hfit : Fits w (f + alloc r b)) :
    ∃ y, ExecWithin w program x y (time r b) ∧ y.regs res = f ∧ y.regs nn = blockDim D ∧
      blockDim D ≤ r * SqrtListW.alloc b ∧
      (∀ i : Fin r, VecAbove w y.mem (y.mem (f + i)) (SqrtListW.sqrtVec (D i)) (f + r)
        (y.regs frontier)) ∧
      f + r ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc r b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pd = x.regs pd := by
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  have hpd' := hpd
  rw [hPD] at hpd'
  obtain ⟨hpn, hn, -⟩ := hpd'
  have hal : alloc r b = r + r * SqrtListW.alloc b := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hfr : Fits w (f + r) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPD, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x D f (SqrtListW.alloc b) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; rfl, by simp [lenSum], by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, fun i' hi' _ => absurd hi' (Nat.not_lt_zero _),
      fun a _ => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := dim) (N := r)
    (body := body) (Inv w x D f (SqrtListW.alloc b))
    (fun y hy => hy.2.2.2.2.2.1)
    (body_exec hw x hbeta hhalf hpd hb hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pd, g_beta, g_half, g_res, -, -, g_nn, hls, hF0, hF, hent, hmem⟩ := hPy
  have hT : r * (SqrtListW.time b + 15 + 2) = r * (SqrtListW.time b + 17) := by ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_res, by rw [g_nn, lenSum_eq_blockDim],
    by rw [← lenSum_eq_blockDim]; exact hls, fun i => hent i i.2 i.2, hF0, by omega, hmem,
    by rw [g_beta, hbeta], by rw [g_half, hhalf], g_pd⟩

/-- `SqrtsW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 89 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {r : ℕ} {D : Fin r → ℚ} {f b : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpd : VecAt w x.mem (x.regs (g pd)) D f)
    (hb : ∀ i, ratBits (D i) ≤ b) (hfit : Fits w (f + alloc r b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r b) ∧ y.regs (g res) = f ∧
      y.regs (g nn) = blockDim D ∧ blockDim D ≤ r * SqrtListW.alloc b ∧
      (∀ i : Fin r, VecAbove w y.mem (y.mem (f + i)) (SqrtListW.sqrtVec (D i)) (f + r)
        (y.regs (g frontier))) ∧
      f + r ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc r b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pd) = x.regs (g pd) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpd hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end SqrtsW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The columns of the realization -/

namespace ColsW

/-- The address of the pointer array of the lists (preserved). -/
abbrev psp : Fin 14 := 0
/-- The number `r` of lists (preserved). -/
abbrev dim : Fin 14 := 1
/-- The total length `N` (preserved). -/
abbrev nn : Fin 14 := 2
/-- The frontier. -/
abbrev frontier : Fin 14 := 3
/-- The result: the address of the entry pointers, the initial frontier. -/
abbrev resE : Fin 14 := 4
/-- The result: the address of the list indices. -/
abbrev resI : Fin 14 := 5
/-- Constant one. -/
abbrev one : Fin 14 := 6
/-- The list `i`. -/
abbrev ii : Fin 14 := 7
/-- The entry `k` of the list. -/
abbrev kk : Fin 14 := 8
/-- The column `n`. -/
abbrev off : Fin 14 := 9
/-- The address of the list `i`. -/
abbrev sv : Fin 14 := 10
/-- The length of the list `i`. -/
abbrev len : Fin 14 := 11
/-- Scratch. -/
abbrev t : Fin 14 := 12
/-- Scratch. -/
abbrev s : Fin 14 := 13

/-- The entry `k` of the list `i`: its pointer into the entry array and `i` into the index array,
at the column `n`. -/
def cellBody : Code .standard 14 := ram[
  t ← sv + one; t ← t + kk; t ← *t; s ← resE + off; *s ← t;
  s ← resI + off; *s ← ii; off ← off + one; kk ← kk + one ]

/-- The list `i`. -/
def rowBody : Code .standard 14 := ram[
  sv ← psp + ii; sv ← *sv; len ← *sv; kk ← #0;
  while kk < len do [ ⟪cellBody⟫ ];
  ii ← ii + one ]

/-- **The columns**: for `r` lists given by a pointer array, the array of the `N` entry pointers
(the lists concatenated) at the frontier `f`, and the array of the list index of each column at
`f + N`. -/
def program : Code .standard 14 := ram[
  one ← #1; resE ← frontier; resI ← resE + nn; t ← nn + nn; frontier ← frontier + t;
  off ← #0; ii ← #0;
  while ii < dim do [ ⟪rowBody⟫ ] ]

/-- The instruction bound, for `r` lists of lengths at most `L`. -/
def time (r L : ℕ) : ℕ := r * (11 * L + 9) + 10

/-- The column of the first entry of the list `i`: the total length of the lists before it. -/
def colStart (lens : ℕ → ℕ) (i : ℕ) : ℕ := ∑ i' ∈ Finset.range i, lens i'

/-- The recursion of `colStart`. -/
theorem colStart_succ (lens : ℕ → ℕ) (i : ℕ) : colStart lens (i + 1) = colStart lens i + lens i :=
  Finset.sum_range_succ _ _

/-- `colStart` is monotone. -/
theorem colStart_mono (lens : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : colStart lens i ≤ colStart lens j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun _ _ _ => Nat.zero_le _

/-- The invariant of the inner loop after `k` entries of the list `i`, from the data `y₀` at its
start, with `O = colStart lens i`. -/
def CellInv (f N i O SV : ℕ) (M₀ : ℕ → ℕ) (y₀ : Data 14) (k : ℕ) (y : Data 14) : Prop :=
  (∀ q : Fin 14, q ≠ t → q ≠ s → q ≠ off → q ≠ kk → y.regs q = y₀.regs q) ∧
    y.regs off = O + k ∧
    (∀ k' < k, y.mem (f + O + k') = M₀ (SV + 1 + k') ∧ y.mem (f + N + O + k') = i) ∧
    (∀ a, ¬(f + O ≤ a ∧ a < f + O + k) → ¬(f + N + O ≤ a ∧ a < f + N + O + k) →
      y.mem a = y₀.mem a)

/-- One round of the inner loop: one column of block `i`. -/
theorem cell_exec {w : ℕ} (y₀ : Data 14) {f N i O SV L : ℕ} {M₀ : ℕ → ℕ}
    (hsv : y₀.regs sv = SV) (hone : y₀.regs one = 1) (hE : y₀.regs resE = f)
    (hI : y₀.regs resI = f + N) (hii : y₀.regs ii = i) (hON : O + L ≤ N)
    (hM₀ : ∀ k < L, y₀.mem (SV + 1 + k) = M₀ (SV + 1 + k)) (hSV : SV + L < f)
    (hfit : Fits w (f + 2 * N)) (y : Data 14)
    (hy : CellInv f N i O SV M₀ y₀ (y.regs kk) y) (hlt : y.regs kk < L) :
    ∃ z, ExecWithin w cellBody y z 9 ∧ CellInv f N i O SV M₀ y₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hoff, hdone, hrest⟩ := hy
  have r_sv : y.regs sv = SV := by
    rw [hregs sv (by decide) (by decide) (by decide) (by decide), hsv]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r_E : y.regs resE = f := by
    rw [hregs resE (by decide) (by decide) (by decide) (by decide), hE]
  have r_I : y.regs resI = f + N := by
    rw [hregs resI (by decide) (by decide) (by decide) (by decide), hI]
  have r_ii : y.regs ii = i := by
    rw [hregs ii (by decide) (by decide) (by decide) (by decide), hii]
  have hcell : y.mem (SV + 1 + k) = M₀ (SV + 1 + k) := by
    rw [hrest _ (by omega) (by omega), hM₀ k hlt]
  have h₁ : Fits w (SV + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (SV + 1 + k) := hfit.of_le (by omega)
  have h₃ : Fits w (f + (O + k)) := hfit.of_le (by omega)
  have h₄ : Fits w (f + N + (O + k)) := hfit.of_le (by omega)
  have h₅ : Fits w (O + k + 1) := hfit.of_le (by omega)
  have h₆ : Fits w (k + 1) := hfit.of_le (by omega)
  unfold cellBody
  wram_exec [r_sv, r_one, hk, hcell, r_E, hoff, r_I, r_ii]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ => ?_, by wram_simp; omega, fun k' hk' => ?_, fun a ha hb => ?_⟩,
    by wram_simp⟩
  · wram_simp; exact hregs q h₁ h₂ h₃ h₄
  · by_cases hkk : k' = k
    · subst hkk
      constructor
      · wram_simp
      · wram_simp
    · have := hdone k' (by omega)
      constructor
      · wram_simp; exact this.1
      · wram_simp; exact this.2
  · wram_simp
    exact hrest a (by omega) (by omega)

/-- The invariant of the outer loop after `i` lists. -/
def RowInv (f N : ℕ) (lens : ℕ → ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 14) (i : ℕ) (y : Data 14) : Prop :=
  y.regs psp = x₀.regs psp ∧ y.regs dim = x₀.regs dim ∧ y.regs nn = N ∧ y.regs resE = f ∧
    y.regs resI = f + N ∧ y.regs one = 1 ∧ y.regs frontier = f + 2 * N ∧
    y.regs off = colStart lens i ∧
    (∀ i' < i, ∀ k < lens i', y.mem (f + colStart lens i' + k) =
      M₀ (M₀ (x₀.regs psp + i') + 1 + k) ∧ y.mem (f + N + colStart lens i' + k) = i') ∧
    (∀ a < f, y.mem a = M₀ a)

/-- One round of the outer loop: the columns of block `i`. -/
theorem row_exec {w : ℕ} (x₀ : Data 14) {f N r L : ℕ} {lens : ℕ → ℕ} {M₀ : ℕ → ℕ}
    (hdim : x₀.regs dim = r) (hpsp : x₀.regs psp + r ≤ f)
    (hlen : ∀ i < r, M₀ (M₀ (x₀.regs psp + i)) = lens i)
    (hcells : ∀ i < r, M₀ (x₀.regs psp + i) + lens i < f)
    (hN : colStart lens r = N) (hL : ∀ i < r, lens i ≤ L)
    (hfit : Fits w (f + 2 * N)) (y : Data 14)
    (hy : RowInv f N lens M₀ x₀ (y.regs ii) y) (hlt : y.regs ii < r) :
    ∃ z, ExecWithin w rowBody y z (11 * L + 7) ∧ RowInv f N lens M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_psp, g_dim, g_nn, g_E, g_I, g_one, g_fr, g_off, hdone, hmem⟩ := hy
  obtain ⟨PS, hPS⟩ : ∃ p, x₀.regs psp = p := ⟨_, rfl⟩
  rw [hPS] at hpsp hlen hcells hdone g_psp
  have hON : colStart lens i + lens i ≤ N := by
    rw [← colStart_succ, ← hN]; exact colStart_mono lens hlt
  have hSV : y.mem (PS + i) = M₀ (PS + i) := hmem _ (by omega)
  have hSVc := hcells i hlt
  have hlen' : y.mem (M₀ (PS + i)) = lens i := by rw [hmem _ (by omega), hlen i hlt]
  have h₁ : Fits w (PS + i) := hfit.of_le (by omega)
  have h₀ : Fits w 0 := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [g_psp, hi, hSV, hlen']
  refine WP.name fun x₁ hx₁ => ?_
  have x₁kk : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have x₁len : x₁.regs len = lens i := by subst hx₁; wram_simp
  have x₁sv : x₁.regs sv = M₀ (PS + i) := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [g_one]
  have x₁E : x₁.regs resE = f := by subst hx₁; wram_simp [g_E]
  have x₁I : x₁.regs resI = f + N := by subst hx₁; wram_simp [g_I]
  have x₁ii : x₁.regs ii = i := by subst hx₁; wram_simp [hi]
  have x₁off : x₁.regs off = colStart lens i := by subst hx₁; wram_simp [g_off]
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hM₀ : ∀ k < lens i, x₁.mem (M₀ (PS + i) + 1 + k) = M₀ (M₀ (PS + i) + 1 + k) :=
    fun k _ => by rw [em₁]; exact hmem _ (by omega)
  obtain ⟨y₂, hrun₂, ⟨hregs₂, hoff₂, hdone₂, hrest₂⟩, -⟩ := ExecWithin.loop_count
    (index := kk) (limit := len) (N := lens i) (T := 9) (body := cellBody)
    (CellInv f N i (colStart lens i) (M₀ (PS + i)) M₀ x₁)
    (fun y hy => by rw [hy.1 len (by decide) (by decide) (by decide) (by decide), x₁len])
    (cell_exec x₁ x₁sv x₁one x₁E x₁I x₁ii hON hM₀ hSVc hfit) (by rw [x₁kk]; omega)
    ⟨fun _ _ _ _ _ => rfl, by rw [x₁kk, x₁off]; rfl, fun k' hk' => by rw [x₁kk] at hk'; omega,
      fun _ _ _ => rfl⟩
  rw [x₁kk, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  have y₂ii : y₂.regs ii = i := by
    rw [hregs₂ ii (by decide) (by decide) (by decide) (by decide), x₁ii]
  have y₂one : y₂.regs one = 1 := by
    rw [hregs₂ one (by decide) (by decide) (by decide) (by decide), x₁one]
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  have hTL : lens i * (9 + 2) ≤ 11 * L := by have := hL i hlt; nlinarith
  wram_exec [y₂ii, y₂one]
  have k₂ : ∀ q : Fin 14, q ≠ t → q ≠ s → q ≠ off → q ≠ kk → q ≠ sv → q ≠ len → q ≠ ii →
      y₂.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [hregs₂ q h₁ h₂ h₃ h₄]; subst hx₁; wram_simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi' k hk => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₂ psp (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_psp, hPS]
  · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_dim]
  · wram_simp; rw [k₂ nn (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_nn]
  · wram_simp; rw [k₂ resE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_E]
  · wram_simp; rw [k₂ resI (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_I]
  · wram_simp; exact y₂one
  · wram_simp; rw [k₂ frontier (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_fr]
  · wram_simp; rw [hoff₂, colStart_succ]
  · wram_simp
    by_cases hii : i' = i
    · subst hii
      rw [hPS]
      exact hdone₂ k hk
    · have hi'' : i' < i := by omega
      have hle := colStart_mono lens (show i' + 1 ≤ i by omega)
      rw [colStart_succ] at hle
      rw [hrest₂ _ (by omega) (by omega), hrest₂ _ (by omega) (by omega), em₁, hPS]
      exact hdone i' hi'' k hk
  · wram_simp
    rw [hrest₂ a (by omega) (by omega), em₁, hmem a ha]

/-- **The columns.** For `r` lists given by the pointer cells `psp, …, psp + r - 1` below the
frontier `f` (the list `i` at `M₀ (psp + i)`, its length `lens i` in its first cell, its entry
pointers after it, all below `f`), `N = Σᵢ lens i` in `nn` and lengths at most `L`, the program
writes the entry pointers `E` at `f` (`resE`) and the list indices `I` at `f + N` (`resI`): for
the entry `k` of the list `i`, at the column `colStart lens i + k`, the pointer of the list and
`i`. The frontier ends at `f + 2 N`, within `time r L` instructions; memory below `f` and the
registers `psp`, `dim`, `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 14) {f N r L : ℕ} {lens : ℕ → ℕ}
    (hf : x.regs frontier = f) (hdim : x.regs dim = r) (hnn : x.regs nn = N)
    (hpsp : x.regs psp + r ≤ f) (hlen : ∀ i < r, x.mem (x.mem (x.regs psp + i)) = lens i)
    (hcells : ∀ i < r, x.mem (x.regs psp + i) + lens i < f)
    (hN : colStart lens r = N) (hL : ∀ i < r, lens i ≤ L) (hfit : Fits w (f + 2 * N)) :
    ∃ y, ExecWithin w program x y (time r L) ∧ y.regs resE = f ∧ y.regs resI = f + N ∧
      y.regs frontier = f + 2 * N ∧
      (∀ i < r, ∀ k < lens i, y.mem (f + colStart lens i + k) =
        x.mem (x.mem (x.regs psp + i) + 1 + k) ∧ y.mem (f + N + colStart lens i + k) = i) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs psp = x.regs psp ∧ y.regs dim = r ∧
      y.regs nn = N := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hfN : Fits w (f + N) := hfit.of_le (by omega)
  have hNN : Fits w (N + N) := hfit.of_le (by omega)
  have hf2N : Fits w (f + (N + N)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hnn]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀psp : x₀.regs psp = x.regs psp := by subst hx₀; wram_simp
  have hx₀dim : x₀.regs dim = r := by subst hx₀; wram_simp [hdim]
  have hx₀P : RowInv f N lens x.mem x₀ (x₀.regs ii) x₀ := by
    rw [hx₀i]
    refine ⟨rfl, rfl, by subst hx₀; wram_simp [hnn], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; rfl, fun i' hi' => absurd hi' (Nat.not_lt_zero _),
      fun a _ => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := dim) (N := r)
    (body := rowBody) (RowInv f N lens x.mem x₀)
    (fun y hy => by rw [hy.2.1, hx₀dim])
    (row_exec x₀ (L := L) hx₀dim (by rw [hx₀psp]; exact hpsp) (by rw [hx₀psp]; exact hlen)
      (by rw [hx₀psp]; exact hcells) hN hL hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_psp, g_dim, g_nn, g_E, g_I, -, g_fr, -, hdone, hmem⟩ := hPy
  have hT : r * (11 * L + 7 + 2) = r * (11 * L + 9) := by ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_E, g_I, g_fr, fun i hi k hk => ?_, hmem,
    by rw [g_psp, hx₀psp], by rw [g_dim, hx₀dim], g_nn⟩
  have := hdone i hi k hk
  rwa [hx₀psp] at this

/-- `ColsW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 14 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr)
    {f N r L : ℕ} {lens : ℕ → ℕ}
    (hf : x.regs (g frontier) = f) (hdim : x.regs (g dim) = r) (hnn : x.regs (g nn) = N)
    (hpsp : x.regs (g psp) + r ≤ f)
    (hlen : ∀ i < r, x.mem (x.mem (x.regs (g psp) + i)) = lens i)
    (hcells : ∀ i < r, x.mem (x.regs (g psp) + i) + lens i < f)
    (hN : colStart lens r = N) (hL : ∀ i < r, lens i ≤ L) (hfit : Fits w (f + 2 * N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r L) ∧ y.regs (g resE) = f ∧
      y.regs (g resI) = f + N ∧ y.regs (g frontier) = f + 2 * N ∧
      (∀ i < r, ∀ k < lens i, y.mem (f + colStart lens i + k) =
        x.mem (x.mem (x.regs (g psp) + i) + 1 + k) ∧ y.mem (f + N + colStart lens i + k) = i) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g psp) = x.regs (g psp) ∧ y.regs (g dim) = r ∧
      y.regs (g nn) = N ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hdim hnn hpsp hlen hcells hN hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ColsW

end SingleExponentialLIP.WordRAM
