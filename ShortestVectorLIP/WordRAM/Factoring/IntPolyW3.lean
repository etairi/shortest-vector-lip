import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2

/-!
# Integer polynomial tools of [LLL82, §3] on the word RAM, III: the product over `ℤ`

`MulZ.program` computes the product `mul a b` (`Factoring/PolyList.lean`) of integer lists,
following the recursion of `mul`: `mul (x :: l) b = add (smul x b) (0 :: mul l b)`, i.e.
`axpyL (axpyL [] 1 P 1) x b 0` for `P = mul l b` (`IntPolyW.mul_cons_eq_axpyL`), from the last
entry of `a` to the first, with two calls of `AxpyZ` (`IntPolyW2.lean`) per entry: the shift
`S = 0 :: P = axpyL [] 1 P 1`, then `S + a_i b`. The integer `1` is written once at the frontier.

## Sizes and costs

For entries of `a` and `b` below `2 ^ Ka` and `2 ^ Kb`, the partial product after `t` steps has
entries below `2 ^ (Ka + Kb + t)` (`IntPolyW.mul_drop_bound`); so all entries stay below
`2 ^ K` for `K = Ka + Kb + |a|`, and the product's entries are below `2 ^ (Ka + Kb + |a|)`. With
`N = |a| + |b| + 1` bounding every intermediate length, one step costs at most
`stepTime = AxpyZ.time N 0 K 1 + AxpyZ.time N K Kb Ka + 28` instructions and
`stepAlloc = AxpyZ.alloc N 0 K 1 + AxpyZ.alloc N K Kb Ka` cells; the product costs
`time = |a| (stepTime + 2) + 16` instructions and `alloc = 4 + |a| stepAlloc` cells.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts for the product -/

namespace IntPolyW

variable {R : Type*} [CommSemiring R]

/-- Addition of coefficient lists is commutative. -/
theorem add_comm_list (a b : List R) : add a b = add b a := by
  apply PolyW.list_ext_getD
  · rw [length_add, length_add, max_comm]
  · intro i _
    rw [PolyW.getD_add, PolyW.getD_add, add_comm]

/-- `axpyL X c b 0 = add X (smul c b)`. -/
theorem axpyL_zero (a : List R) (c : R) (b : List R) :
    PolyW.axpyL a c b 0 = add a (smul c b) := by
  rw [PolyW.axpyL, shift, List.replicate_zero, List.nil_append]

/-- **One step of the product**: `mul (x :: l) b = axpyL (axpyL [] 1 (mul l b) 1) x b 0`. -/
theorem mul_cons_eq_axpyL (x : R) (l b : List R) :
    mul (x :: l) b = PolyW.axpyL (PolyW.axpyL [] 1 (mul l b) 1) x b 0 := by
  rw [mul, axpyL_zero, ← PolyW.shift_eq_axpyL, add_comm_list]
  rfl

/-- The product of a suffix, one entry further. -/
theorem mul_drop_eq_axpyL (a b : List R) {i : ℕ} (hi : i < a.length) :
    mul (a.drop i) b =
      PolyW.axpyL (PolyW.axpyL [] 1 (mul (a.drop (i + 1)) b) 1) (a.getD i 0) b 0 := by
  rw [List.drop_eq_getElem_cons hi, mul_cons_eq_axpyL, List.getD_eq_getElem _ _ hi]

/-- The length of a partial product. -/
theorem length_mul_drop_le (a b : List R) (j : ℕ) :
    (mul (a.drop j) b).length ≤ a.length - j + b.length := by
  have := length_mul_le (a.drop j) b
  rw [List.length_drop] at this
  exact this

/-- The shift `0 :: P` keeps the bound of `P`. -/
theorem shift_one_bound {P : List ℤ} {K : ℕ} (h : IntListBound P K) :
    IntListBound (PolyW.axpyL [] 1 P 1) K := by
  apply IntListBound.of_getD
  intro i _
  rw [PolyW.getD_axpyL]
  split_ifs
  · simpa using h.getD (i - 1)
  · simp

/-- **Sizes in the product**: the entries of the partial product `mul (a.drop j) b` are below
`2 ^ (Ka + Kb + (|a| − j))`. -/
theorem mul_drop_bound {a b : List ℤ} {Ka Kb : ℕ} (ha : IntListBound a Ka)
    (hb : IntListBound b Kb) (j : ℕ) :
    IntListBound (mul (a.drop j) b) (Ka + Kb + (a.length - j)) := by
  induction h : a.length - j generalizing j with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    intro x hx
    simp [mul] at hx
  | succ t ih =>
    have hj : j < a.length := by omega
    rw [mul_drop_eq_axpyL a b hj]
    have hS := shift_one_bound (ih (j + 1) (by omega))
    have := axpyL_bound (k := 0) hS hb (ha.getD j)
    refine this.mono ?_
    omega

/-- **Sizes of the product**: entries below `2 ^ (Ka + Kb + |a|)`. -/
theorem mul_bound {a b : List ℤ} {Ka Kb : ℕ} (ha : IntListBound a Ka) (hb : IntListBound b Kb) :
    IntListBound (mul a b) (Ka + Kb + a.length) := by
  have := mul_drop_bound ha hb 0
  rwa [List.drop_zero, Nat.sub_zero] at this

end IntPolyW

/-- `AxpyZ.time` is monotone. -/
theorem AxpyZ.time_mono {L L' a a' b b' c c' : ℕ} (hL : L ≤ L') (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') : AxpyZ.time L a b c ≤ AxpyZ.time L' a' b' c' := by
  unfold AxpyZ.time AxpyZ.stepTime
  have h1 := intMul_time_mono (Nat.succ_le_succ hc) (Nat.succ_le_succ hb)
  have h2 := intAdd_time_mono (Nat.succ_le_succ ha)
    (show c + b + 2 ≤ c' + b' + 2 by omega)
  gcongr

/-- `AxpyZ.alloc` is monotone. -/
theorem AxpyZ.alloc_mono {L L' a a' b b' c c' : ℕ} (hL : L ≤ L') (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') : AxpyZ.alloc L a b c ≤ AxpyZ.alloc L' a' b' c' := by
  unfold AxpyZ.alloc AxpyZ.stepAlloc
  have h1 := intMul_alloc_mono (Nat.succ_le_succ hc) (Nat.succ_le_succ hb)
  have h2 := intAdd_alloc_mono (Nat.succ_le_succ ha)
    (show c + b + 2 ≤ c' + b' + 2 by omega)
  gcongr

/-! ### The product of integer lists -/

namespace MulZ

/-- Input: the integer view `a` (preserved). -/
abbrev pa : Fin 74 := 56
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 74 := 57
/-- Input: the integer view `b` (preserved). -/
abbrev pb : Fin 74 := 58
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 74 := 59
/-- The radix (preserved). -/
abbrev beta : Fin 74 := 60
/-- The frontier. -/
abbrev frontier : Fin 74 := 61
/-- Output: the address of the product. -/
abbrev res : Fin 74 := 62
/-- Constant one. -/
abbrev one : Fin 74 := 63
/-- Constant zero. -/
abbrev zero : Fin 74 := 64
/-- The loop counter `t`. -/
abbrev tt : Fin 74 := 65
/-- The index `i = |a| − 1 − t`. -/
abbrev ii : Fin 74 := 66
/-- The pointer to the entry `a_i`. -/
abbrev cv : Fin 74 := 67
/-- The partial product `mul (a.drop (i + 1)) b`. -/
abbrev pP : Fin 74 := 68
/-- Its length. -/
abbrev lP : Fin 74 := 69
/-- The shifted partial product. -/
abbrev pS : Fin 74 := 70
/-- Its length. -/
abbrev lS : Fin 74 := 71
/-- Address scratch. -/
abbrev addr : Fin 74 := 72
/-- The address of the integer `1`. -/
abbrev pone : Fin 74 := 73

/-- The bank of `AxpyZ`. -/
theorem h56 : 56 ≤ 74 := by norm_num

/-- A register of the program outside the bank of `AxpyZ`. -/
theorem nb (j : Fin 74) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h56 i ≠ j :=
  fun i => natBank_ne h56 hj i

/-- One entry of `a`, from the last to the first: `S = 0 :: P`, then `P = S + a_i b`. -/
def step : Code .standard 74 := ram[
  ii ← la - tt; ii ← ii - one;
  addr ← pa + ii; addr ← addr + one; cv ← *addr;
  ⟪AxpyZ.call h56 pP zero pP lP pone one beta frontier pS⟫;
  lS ← *pS;
  ⟪AxpyZ.call h56 pS lS pb lb cv zero beta frontier pP⟫;
  lP ← *pP;
  tt ← tt + one ]

/-- **The product** `mul a b` of integer lists: the integer `1` and the empty list at the frontier,
then one `step` per entry of `a`, from the last to the first. -/
def program : Code .standard 74 := ram[
  one ← #1; zero ← #0;
  pone ← frontier; *pone ← zero; addr ← pone + one; *addr ← one; addr ← addr + one; *addr ← one;
  pP ← addr + one; *pP ← zero; frontier ← pP + one; lP ← #0; tt ← #0;
  while tt < la do [ ⟪step⟫ ];
  res ← pP ]

/-- The bit bound `Ka + Kb + |a|` of all partial products. -/
def bitBound (La Ka Kb : ℕ) : ℕ := Ka + Kb + La

/-- The instruction bound of one step. -/
def stepTime (La Lb Ka Kb : ℕ) : ℕ :=
  AxpyZ.time (La + Lb + 1) 0 (bitBound La Ka Kb) 1 +
    AxpyZ.time (La + Lb + 1) (bitBound La Ka Kb) Kb Ka + 28

/-- The cells allocated by one step. -/
def stepAlloc (La Lb Ka Kb : ℕ) : ℕ :=
  AxpyZ.alloc (La + Lb + 1) 0 (bitBound La Ka Kb) 1 +
    AxpyZ.alloc (La + Lb + 1) (bitBound La Ka Kb) Kb Ka

/-- The instruction bound of the product. -/
def time (La Lb Ka Kb : ℕ) : ℕ := La * (stepTime La Lb Ka Kb + 2) + 16

/-- The cells allocated by the product: the integer `1`, the empty list, `|a|` steps. -/
def alloc (La Lb Ka Kb : ℕ) : ℕ := 4 + La * stepAlloc La Lb Ka Kb

/-- The loop invariant after `t` steps. -/
def Inv (w A La B Lb f E : ℕ) (M : ℕ → ℕ) (a b : List ℤ) (t : ℕ) (y : Data 74) : Prop :=
  y.regs pa = A ∧ y.regs la = La ∧ y.regs pb = B ∧ y.regs lb = Lb ∧ y.regs beta = radix w ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs pone = f ∧
    y.regs lP = (mul (a.drop (La - t)) b).length ∧
    IntListAbove w y.mem (y.regs pP) (mul (a.drop (La - t)) b) f (y.regs frontier) ∧
    f + 4 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 + t * E ∧
    (∀ q < f, y.mem q = M q) ∧ IntAt w y.mem f 1 (f + 3)

/-- **One step** keeps the invariant. -/
theorem step_exec {w : ℕ} (hw : 2 ≤ w) {a b : List ℤ} {A B f Ka Kb La Lb : ℕ} {M : ℕ → ℕ}
    (hLa : a.length = La) (hLb : b.length = Lb)
    (ha : IntView w M A a f) (hb : IntView w M B b f) (hKa : IntListBound a Ka)
    (hKb : IntListBound b Kb) (hfit : Fits w (f + alloc La Lb Ka Kb)) (y : Data 74)
    (hy : Inv w A La B Lb f (stepAlloc La Lb Ka Kb) M a b (y.regs tt) y)
    (hn : y.regs tt < La) :
    ∃ z, ExecWithin w step y z (stepTime La Lb Ka Kb) ∧
      Inv w A La B Lb f (stepAlloc La Lb Ka Kb) M a b (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpa, hla, hpb, hlb, hbeta, hone, hzero, hpone, hlP, hP, hF₀, hFn, hM, h1int⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hn hlP hP hFn ⊢
  obtain ⟨Pt, hPt⟩ : ∃ P, y.regs pP = P := ⟨_, rfl⟩
  obtain ⟨Ft, hFt⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hPt, hFt] at hP
  rw [hFt] at hF₀ hFn
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc La Lb Ka Kb = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  obtain ⟨K, hK⟩ : ∃ K, bitBound La Ka Kb = K := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ P, mul (a.drop (La - t)) b = P := ⟨_, rfl⟩
  rw [hPl] at hP hlP
  obtain ⟨i, hi⟩ : ∃ i, La - t - 1 = i := ⟨_, rfl⟩
  have hil : i < a.length := by omega
  have hdrop : La - (t + 1) = i := by omega
  have hPn : mul (a.drop i) b =
      PolyW.axpyL (PolyW.axpyL [] 1 Pl 1) (a.getD i 0) b 0 := by
    rw [IntPolyW.mul_drop_eq_axpyL a b hil, show i + 1 = La - t by omega, hPl]
  have hPlen : Pl.length ≤ t + Lb := by
    have := IntPolyW.length_mul_drop_le a b (La - t)
    rw [hPl] at this
    omega
  have hAf := ha.1
  have hBf := hb.1
  have hPtF := hP.2.1.1
  have hnext : (t + 1) * E ≤ La * E := Nat.mul_le_mul_right E hn
  have hstep : (t + 1) * E = t * E + E := by ring
  have hPK : IntListBound Pl K :=
    hPl ▸ (IntPolyW.mul_drop_bound hKa hKb (La - t)).mono (by rw [← hK]; unfold bitBound; omega)
  have hSK : IntListBound (PolyW.axpyL [] 1 Pl 1) K := IntPolyW.shift_one_bound hPK
  have hSlen : (PolyW.axpyL [] 1 Pl 1).length = Pl.length + 1 := by
    rw [PolyW.length_axpyL]
    simp
    omega
  have hPnlen : (PolyW.axpyL (PolyW.axpyL [] 1 Pl 1) (a.getD i 0) b 0).length ≤ La + Lb + 1 := by
    rw [PolyW.length_axpyL, hSlen]
    omega
  have hEv : E = AxpyZ.alloc (La + Lb + 1) 0 K 1 + AxpyZ.alloc (La + Lb + 1) K Kb Ka := by
    rw [← hE, ← hK]
    rfl
  have hE1 : 1 ≤ E := by
    rw [hEv]
    unfold AxpyZ.alloc
    omega
  have hLaE : La ≤ La * E := Nat.le_mul_of_pos_right _ hE1
  have hA₁ : AxpyZ.alloc (PolyW.axpyL [] 1 Pl 1).length 0 K 1 ≤
      AxpyZ.alloc (La + Lb + 1) 0 K 1 :=
    AxpyZ.alloc_mono (by omega) le_rfl le_rfl le_rfl
  have hT₁ : AxpyZ.time (PolyW.axpyL [] 1 Pl 1).length 0 K 1 ≤
      AxpyZ.time (La + Lb + 1) 0 K 1 :=
    AxpyZ.time_mono (by omega) le_rfl le_rfl le_rfl
  have hA₂ : AxpyZ.alloc (PolyW.axpyL (PolyW.axpyL [] 1 Pl 1) (a.getD i 0) b 0).length K Kb Ka ≤
      AxpyZ.alloc (La + Lb + 1) K Kb Ka :=
    AxpyZ.alloc_mono hPnlen le_rfl le_rfl le_rfl
  have hT₂ : AxpyZ.time (PolyW.axpyL (PolyW.axpyL [] 1 Pl 1) (a.getD i 0) b 0).length K Kb Ka ≤
      AxpyZ.time (La + Lb + 1) K Kb Ka :=
    AxpyZ.time_mono hPnlen le_rfl le_rfl le_rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hread : y.mem (A + i + 1) = M (A + 1 + i) := by
    rw [hM _ (by omega), show A + i + 1 = A + 1 + i by omega]
  have hent : IntAt w M (M (A + 1 + i)) (a.getD i 0) f := ha.2 i hil
  have hfA : Fits w (A + i + 1) := hfit.of_le (by omega)
  have hfi : Fits w (t + 1) := hfit.of_le (by omega)
  have hPtF := hP.2.1.1
  unfold step stepTime
  rw [hK]
  wram_exec [hla, htv, hone, hpa, hi, hread]
  refine WP.name fun y₁ hy₁ => ?_
  have k₁ : y₁.regs pP = Pt ∧ y₁.regs zero = 0 ∧ y₁.regs lP = Pl.length ∧ y₁.regs one = 1 ∧
      y₁.regs pone = f ∧ y₁.regs beta = radix w ∧ y₁.regs frontier = Ft ∧ y₁.mem = y.mem := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hPt, hzero, hlP, hone, hpone, hbeta, hFt]
  obtain ⟨k₁P, k₁z, k₁lP, k₁one, k₁pone, k₁beta, k₁F, k₁m⟩ := k₁
  have hFK₁ : Fits w (Ft + AxpyZ.alloc (PolyW.axpyL [] 1 Pl 1).length 0 K 1) :=
    hfit.of_le (by omega)
  wram_call (AxpyZ.call_exec h56 (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _)
    (by decide) hw y₁ (a := []) (b := Pl) (c := 1) (k := 1) (f := Ft) (Ka := 0) (Kb := K)
    (Kc := 1) k₁beta k₁F k₁one (by rw [k₁P]; exact AxpyZ.view_nil (by omega)) (by rw [k₁z]; rfl)
    (by rw [k₁P, k₁m]; exact hP.2.1.toView) k₁lP
    (by rw [k₁pone, k₁m]; exact h1int.mono (by omega)) (fun _ h => absurd h (by simp)) hPK
    (by norm_num) hFK₁)
    with y₂ ⟨h₂S, h₂list, h₂ab, h₂F, h₂m, h₂r⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂e] at h₂list h₂ab h₂F
  have hSlenm : y₂.mem Ft = (PolyW.axpyL [] 1 Pl 1).length := h₂list.2.1
  have hFtF₂ : Ft < F₂ := by have := h₂list.1; omega
  have hm₂ : ∀ q < Ft, y₂.mem q = y.mem q := fun q hq => by rw [h₂m q hq, k₁m]
  have g₂ : ∀ j : Fin 74, 56 ≤ j.val → j ≠ pS → j ≠ frontier → j ≠ ii → j ≠ addr → j ≠ cv →
      y₂.regs j = y.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅
    rw [h₂r j (nb j hj) h₁ h₂]
    subst hy₁
    wram_simp
  have k₂cv : y₂.regs cv = M (A + 1 + i) := by
    rw [h₂r cv (nb _) (by decide) (by decide)]
    subst hy₁
    wram_simp
  have hreg₂ (j : Fin 74) (hj : 56 ≤ j.val := by decide) (h₁ : j ≠ pS := by decide)
      (h₂ : j ≠ frontier := by decide) (h₃ : j ≠ ii := by decide) (h₄ : j ≠ addr := by decide)
      (h₅ : j ≠ cv := by decide) : y₂.regs j = y.regs j := g₂ j hj h₁ h₂ h₃ h₄ h₅
  wram_exec [h₂S, hSlenm]
  refine WP.name fun y₃ hy₃ => ?_
  have k₃ : y₃.regs pS = Ft ∧ y₃.regs lS = (PolyW.axpyL [] 1 Pl 1).length ∧ y₃.regs pb = B ∧
      y₃.regs lb = Lb ∧ y₃.regs cv = M (A + 1 + i) ∧ y₃.regs zero = 0 ∧
      y₃.regs beta = radix w ∧ y₃.regs frontier = F₂ ∧ y₃.mem = y₂.mem := by
    subst hy₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [h₂S, hSlenm, hF₂e, hreg₂ pb, hreg₂ lb, hreg₂ zero, hreg₂ beta, hpb, hlb, hzero,
        hbeta, k₂cv]
  obtain ⟨k₃pS, k₃lS, k₃pb, k₃lb, k₃cv, k₃z, k₃beta, k₃F, k₃m⟩ := k₃
  have hmy₃ : ∀ q < f, y₃.mem q = M q := fun q hq => by
    rw [k₃m, hm₂ q (by omega), hM q hq]
  have hbF₂ : IntView w y₃.mem B b F₂ := (hb.mono_mem hmy₃).mono (by omega)
  have hcvF₂ : IntAt w y₃.mem (M (A + 1 + i)) (a.getD i 0) F₂ :=
    (hent.mono_mem hmy₃).mono (by omega)
  have hFK₂ : Fits w (F₂ + AxpyZ.alloc
      (PolyW.axpyL (PolyW.axpyL [] 1 Pl 1) (a.getD i 0) b 0).length K Kb Ka) :=
    hfit.of_le (by omega)
  wram_call (AxpyZ.call_exec h56 (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _) (nb _)
    (by decide) hw y₃ (a := PolyW.axpyL [] 1 Pl 1) (b := b) (c := a.getD i 0) (k := 0)
    (f := F₂) (Ka := K) (Kb := Kb) (Kc := Ka) k₃beta k₃F k₃z
    (by rw [k₃pS, k₃m]; exact h₂list.toView) k₃lS (by rw [k₃pb]; exact hbF₂)
    (by rw [k₃lb, hLb]) (by rw [k₃cv]; exact hcvF₂) hSK hKb (hKa.getD i) hFK₂)
    with y₄ ⟨h₄P, h₄list, h₄ab, h₄F, h₄m, h₄r⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄e] at h₄list h₄ab h₄F
  have hPnm : y₄.mem F₂ = (PolyW.axpyL (PolyW.axpyL [] 1 Pl 1) (a.getD i 0) b 0).length :=
    h₄list.2.1
  have hF₂F₄ : F₂ < F₄ := by have := h₄list.1; omega
  have hreg (j : Fin 74) (hj : 56 ≤ j.val := by decide) (h₁ : j ≠ pS := by decide)
      (h₂ : j ≠ frontier := by decide) (h₃ : j ≠ ii := by decide) (h₄ : j ≠ addr := by decide)
      (h₅ : j ≠ cv := by decide) (h₆ : j ≠ lS := by decide) (h₇ : j ≠ pP := by decide) :
      y₄.regs j = y.regs j := by
    rw [h₄r j (nb j hj) h₇ h₂]
    subst hy₃
    wram_simp
    exact g₂ j hj h₁ h₂ h₃ h₄ h₅
  wram_exec [h₄P, hPnm, hreg tt, htv, hreg one, hone]
  refine ⟨?_, by wram_simp⟩
  have hmy : ∀ q < Ft, y₄.mem q = y.mem q := fun q hq => by
    rw [h₄m q (by omega), k₃m, hm₂ q hq]
  unfold Inv
  wram_simp [hreg pa, hreg la, hreg pb, hreg lb, hreg beta, hreg one, hreg zero, hreg pone, hpa,
    hla, hpb, hlb, hbeta, hone, hzero, hpone, hdrop, hPn, h₄P, hF₄e]
  refine ⟨h₄ab.anti (by omega), by omega, by omega, fun q hq => ?_, ?_⟩
  · rw [hmy q (by omega), hM q hq]
  · exact h1int.mono_mem fun q hq => hmy q (by omega)

/-- **The product of integer lists.** For integer views `a` at `pa` and `b` at `pb` below the
frontier `f`, with their lengths in `la` and `lb`, entries below `2 ^ Ka` and `2 ^ Kb`, and the
radix in `beta`, the program writes `mul a b` (fresh integers above `f`, entries below
`2 ^ (Ka + Kb + |a|)`, `IntPolyW.mul_bound`) at the address in `res`, at least `f`, within
`time |a| |b| Ka Kb` instructions, advancing the frontier to at most `f + alloc |a| |b| Ka Kb`.
Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 74) {a b : List ℤ} {f Ka Kb : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (ha : IntView w x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc a.length b.length Ka Kb)) :
    ∃ y, ExecWithin w program x y (time a.length b.length Ka Kb) ∧
      f ≤ y.regs res ∧ IntListAt w y.mem (y.regs res) (mul a b) (y.regs frontier) ∧
      IntListAbove w y.mem (y.regs res) (mul a b) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.length b.length Ka Kb ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs beta = radix w := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  obtain ⟨La, hLa⟩ : ∃ L, a.length = L := ⟨_, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ L, b.length = L := ⟨_, rfl⟩
  rw [hLa] at hla hfit ⊢
  rw [hLb] at hlb hfit ⊢
  have hfit' : Fits w (f + (4 + La * stepAlloc La Lb Ka Kb)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hf4 : Fits w (f + 4) := hfit'.of_le (by omega)
  have hnil : mul (a.drop La) b = [] := by
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A La B Lb f (stepAlloc La Lb Ka Kb) x.mem a b (x₀.regs tt) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hB, hla, hlb, hbeta, hf, hnil]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨rfl, ⟨by omega, ⟨by simp, by simp, fun i hi => absurd hi (by simp)⟩,
      fun i hi => absurd hi (by simp)⟩, le_rfl, by omega, fun q hq => ?_, ?_⟩
    · simp only [Function.update_apply]
      split_ifs <;> omega
    · have h := intAt_word (w := w)
        (m := Function.update (Function.update (Function.update (Function.update x.mem f 0)
          (f + 1) 1) (f + 1 + 1) 1) (f + 1 + 1 + 1) 0) (q := f) (v := 1) (f := f + 3)
        (one_lt_radix hw) (by simp only [Function.update_apply]; split_ifs <;> omega) (by simp)
        (by simp) le_rfl
      simpa using h
  have ht₀ : x₀.regs tt = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := la) (N := La)
    (T := stepTime La Lb Ka Kb) (body := step)
    (fun n y => Inv w A La B Lb f (stepAlloc La Lb Ka Kb) x.mem a b n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => step_exec hw hLa hLb ha hb hKa hKb hfit y hy hn) (by omega) hI
  rw [ht₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hpb', hlb', hbeta', -, -, -, -, hP', hF₀', hFn', hM', -⟩ := hyI
  rw [Nat.sub_self, List.drop_zero] at hP'
  wram_exec
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hP'.1
  · wram_simp
    exact hP'.2.1
  · wram_simp
    exact hP'
  · wram_simp
    unfold alloc
    omega
  · wram_simp
    exact hM' q hq
  · wram_simp [hpa']
  · wram_simp [hla']
  · wram_simp [hpb']
  · wram_simp [hlb']
  · wram_simp [hbeta']

/-- `MulZ.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 74 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {a b : List ℤ} {f Ka Kb : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (ha : IntView w x.mem (x.regs (g pa)) a f)
    (hla : x.regs (g la) = a.length) (hb : IntView w x.mem (x.regs (g pb)) b f)
    (hlb : x.regs (g lb) = b.length) (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc a.length b.length Ka Kb)) :
    ∃ y, ExecWithin w (program.rename g) x y (time a.length b.length Ka Kb) ∧
      f ≤ y.regs (g res) ∧ IntListAt w y.mem (y.regs (g res)) (mul a b) (y.regs (g frontier)) ∧
      IntListAbove w y.mem (y.regs (g res)) (mul a b) f (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc a.length b.length Ka Kb ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = a.length ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g lb) = b.length ∧
      y.regs (g beta) = radix w ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf ha hla hb hlb hKa hKb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- Call `MulZ.program` in the bank `0, …, 73` of a file of `n ≥ 74` registers: copy the
arguments from `rpa, rla, rpb, rlb, rbeta, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 74 ≤ n) (rpa rla rpb rlb rbeta rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bbeta := g beta
  let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bbeta ← rbeta; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the product.** `MulZ.exec` through `call`, for caller registers outside the bank:
`mul a b` at the address in `rres` (at least the frontier `f`) and the new frontier in `rfr`; every
register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 74 ≤ n) {rpa rla rpb rlb rbeta rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {a b : List ℤ} {f Ka Kb : ℕ} (hbeta : x.regs rbeta = radix w)
    (hf : x.regs rfr = f) (ha : IntView w x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : IntView w x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc a.length b.length Ka Kb)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rbeta rfr rres) x y
        (time a.length b.length Ka Kb + 8) ∧
      f ≤ y.regs rres ∧ IntListAt w y.mem (y.regs rres) (mul a b) (y.regs rfr) ∧
      IntListAbove w y.mem (y.regs rres) (mul a b) f (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc a.length b.length Ka Kb ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₄ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₆ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₇ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (MulZ.exec hw (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₂
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₄]; exact ha) e₅
    (by show IntView w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₆]; exact hb) e₇ hKa hKb
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hlo, hlist, hab, hhi, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlo, ?_, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hlist
  · wram_simp
    exact hab
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end MulZ

end ShortestVectorLIP.WordRAM
