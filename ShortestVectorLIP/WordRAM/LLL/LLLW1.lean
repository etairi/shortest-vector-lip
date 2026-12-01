import ShortestVectorLIP.LLL.Bounds
import ShortestVectorLIP.WordRAM.LinAlg.Bareiss
import ShortestVectorLIP.WordRAM.Bignum.Shift

/-!
# The integral reduction algorithm on the word RAM, I: the steps entry by entry

This is the first part of the word-RAM implementation of the integral version of the basis
reduction algorithm of [LLL82, §1] (`ShortestVectorLIP.LLL.lllInt`, `LLL/Integral.lean`). It
proves no numbered lemma of the paper. It contains

* facts about the Level-F algorithm in the form the word-RAM programs need: the entries of the
  tables indexed by natural numbers (`LLL.tabAt`), the effect of `(*)` (`iRed`) and of the exchange
  (`iSwap`) entry by entry, the passes (`iStep`) and the runs (`iRun`) one pass at a time
  (`LLL.iRun_succ_snoc`, `LLL.iRun_stable`), and the bounds of [LLL82, (1.26)] on every integer the
  run stores, at every pass and inside every pass (`LLL.LLLBnd`, `LLL.lllBnd_run`,
  `LLL.lllBnd_mid`, `LLL.lllBnd_next`), from `LLL.iRun_storedBound`, `LLL.iRun_storedBound_mid` and
  `LLL.natAbs_lt_of_storedBound`;
* the memory representation of the state (`IntOut`, `TabsAt`, `TabsLayout`, described below);
* `LLLEntryW.exec`: the program `BareissEntry.program` computes `(a b − c d) / e` (Euclidean
  quotient) for every `e ≠ 0`, without the divisibility hypothesis of `BareissEntry.exec`.

## Memory layout of the state

The algorithm keeps one copy of its tables and updates their pointer cells in place; the integers
themselves are never modified, and every new integer is allocated at the frontier. The tables lie
in the table region `[lo, hi)` (in `LLLIntW.program`, `lo = f + 5` for the frontier `f` on entry,
after the integers `0` and `1`; see `LLLW9`):

* the **basis** at `Pb = lo`: the cells `Pb, Pb + 1` hold `n, m`, and the cell
  `Pb + 2 + i m + c` a pointer to the integer `b_ic` (the layout of `IntTableAt`, so that the final
  basis is the output table);
* the **λ table** at `Pl = Pb + 2 + n m`: the cells `Pl, Pl + 1` hold `n, n`, and the cell
  `Pl + 2 + i n + j` a pointer to `λ_ij`, for all `i, j < n` (the full table `lam` of the state);
* the **vector `d`** at `Pd = Pl + 2 + n n`: the cell `Pd` holds `n + 1`, and the cell `Pd + 1 + l` a
  pointer to `d_l`, `l ≤ n` (the layout of `IntListAt`);
* the **table region** `[lo, hi)` with `hi = Pd + n + 2` holds exactly these cells.

Every pointer of the tables points to an integer that avoids the table region (`IntOut`): an
integer below `lo` (of the input, or one of the constants `0` and `1`) or an integer allocated at
or above `hi`. Writing a pointer cell therefore never changes an integer, and every invariant
survives every write to the table region and every allocation (`IntOut.frame`, `TabsAt.of_mem`).
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

variable {n m : ℕ}

/-! ### Tables with natural-number indices -/

/-- Entry `(i, j)` of a table, indexed by natural numbers, `0` outside the table. -/
def tabAt {k l : ℕ} (M : Fin k → Fin l → ℤ) (i j : ℕ) : ℤ :=
  if h : i < k ∧ j < l then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- An entry inside the table. -/
theorem tabAt_of_lt {k l : ℕ} (M : Fin k → Fin l → ℤ) {i j : ℕ} (hi : i < k) (hj : j < l) :
    tabAt M i j = M ⟨i, hi⟩ ⟨j, hj⟩ :=
  dite_eq_left ⟨hi, hj⟩

/-- An entry at `Fin` indices. -/
theorem tabAt_fin {k l : ℕ} (M : Fin k → Fin l → ℤ) (i : Fin k) (j : Fin l) :
    tabAt M i.val j.val = M i j :=
  tabAt_of_lt M i.2 j.2

/-- An entry outside the table is `0`. -/
theorem tabAt_of_not {k l : ℕ} (M : Fin k → Fin l → ℤ) {i j : ℕ} (h : ¬(i < k ∧ j < l)) :
    tabAt M i j = 0 :=
  dite_eq_right h

/-! ### The step `(*)` -/

theorem iRed_of_not {s : IState n m} {κ l : Fin n} (hc : ¬s.d (l.val + 1) < 2 * |s.lam κ l|) :
    iRed s κ l = s := by
  unfold iRed
  rw [IState.memo_eq, ite_eq_right hc]

/-- `(*)` keeps the subscript `k`. -/
theorem iRed_k (s : IState n m) (κ l : Fin n) : (iRed s κ l).k = s.k := by
  unfold iRed
  rw [IState.memo_eq]
  split_ifs <;> rfl

/-- `(*)` keeps the numbers `d`. -/
theorem iRed_d (s : IState n m) (κ l : Fin n) : (iRed s κ l).d = s.d := by
  unfold iRed
  rw [IState.memo_eq]
  split_ifs <;> rfl

/-- `(*)` on the basis: row `κ` becomes `b_κ − r b_l`. -/
theorem iRed_b {s : IState n m} {κ l : Fin n} (hc : s.d (l.val + 1) < 2 * |s.lam κ l|)
    {i c : ℕ} (hi : i < n) (hcm : c < m) :
    tabAt (iRed s κ l).b i c = if i = κ.val then
      tabAt s.b κ c - roundDiv (s.lam κ l) (s.d (l.val + 1)) * tabAt s.b l c
    else tabAt s.b i c := by
  unfold iRed
  rw [IState.memo_eq, ite_eq_left hc]
  dsimp only
  rw [tabAt_of_lt _ hi hcm, tabAt_of_lt _ κ.2 hcm, tabAt_of_lt _ l.2 hcm]
  by_cases hik : i = κ.val
  · have e : (⟨i, hi⟩ : Fin n) = κ := Fin.ext hik
    rw [ite_eq_left hik, e, Function.update_self]
    simp
  · have e : (⟨i, hi⟩ : Fin n) ≠ κ := fun h => hik (congrArg Fin.val h)
    rw [ite_eq_right hik, Function.update_of_ne e, tabAt_of_lt _ hi hcm]

/-- `(*)` on `λ`: `λ_κj − r λ_lj` for `j < l`, `λ_κl − r d_{l+1}` for `j = l`, the rest unchanged. -/
theorem iRed_lam {s : IState n m} {κ l : Fin n} (hc : s.d (l.val + 1) < 2 * |s.lam κ l|)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    tabAt (iRed s κ l).lam i j =
      if i = κ.val ∧ j < l.val then
        tabAt s.lam κ j - roundDiv (s.lam κ l) (s.d (l.val + 1)) * tabAt s.lam l j
      else if i = κ.val ∧ j = l.val then
        s.lam κ l - roundDiv (s.lam κ l) (s.d (l.val + 1)) * s.d (l.val + 1)
      else tabAt s.lam i j := by
  unfold iRed
  rw [IState.memo_eq, ite_eq_left hc]
  dsimp only
  rw [tabAt_of_lt _ hi hj]
  by_cases hik : i = κ.val
  · have e : (⟨i, hi⟩ : Fin n) = κ := Fin.ext hik
    rw [e, Function.update_self]
    by_cases hjl : j < l.val
    · rw [ite_eq_left (show i = κ.val ∧ j < l.val from ⟨hik, hjl⟩),
        ite_eq_left (show (⟨j, hj⟩ : Fin n) < l from hjl), tabAt_of_lt _ κ.2 hj,
        tabAt_of_lt _ l.2 hj]
    · rw [ite_eq_right (show ¬(i = κ.val ∧ j < l.val) from fun h => hjl h.2),
        ite_eq_right (show ¬(⟨j, hj⟩ : Fin n) < l from hjl)]
      by_cases hjl' : j = l.val
      · rw [ite_eq_left (show i = κ.val ∧ j = l.val from ⟨hik, hjl'⟩),
          ite_eq_left (show (⟨j, hj⟩ : Fin n) = l from Fin.ext hjl')]
      · rw [ite_eq_right (show ¬(i = κ.val ∧ j = l.val) from fun h => hjl' h.2),
          ite_eq_right (show ¬(⟨j, hj⟩ : Fin n) = l from fun h => hjl' (congrArg Fin.val h)),
          hik, tabAt_of_lt _ κ.2 hj]
  · have e : (⟨i, hi⟩ : Fin n) ≠ κ := fun h => hik (congrArg Fin.val h)
    rw [Function.update_of_ne e, ite_eq_right (fun h => hik h.1),
      ite_eq_right (fun h => hik h.1), tabAt_of_lt _ hi hj]

/-! ### The exchange -/

theorem iSwap_k (s : IState n m) (p κ : Fin n) : (iSwap s p κ).k = s.k := by
  unfold iSwap
  rw [IState.memo_eq]

/-- The numbers `d` after the exchange. -/
theorem iSwap_d (s : IState n m) (p κ : Fin n) :
    (iSwap s p κ).d = Function.update s.d (p.val + 1) (swapD s p κ) := by
  unfold iSwap
  rw [IState.memo_eq]

/-- The exchange on the basis: rows `p` and `κ` are exchanged. -/
theorem iSwap_b (s : IState n m) (p κ : Fin n) {i c : ℕ} (hi : i < n) (hcm : c < m) :
    tabAt (iSwap s p κ).b i c =
      if i = p.val then tabAt s.b κ c else if i = κ.val then tabAt s.b p c else tabAt s.b i c := by
  unfold iSwap
  rw [IState.memo_eq]
  dsimp only
  rw [tabAt_of_lt _ hi hcm, Function.comp_apply, Equiv.swap_apply_def]
  by_cases hip : i = p.val
  · have e : (⟨i, hi⟩ : Fin n) = p := Fin.ext hip
    rw [ite_eq_left e, ite_eq_left hip, tabAt_of_lt _ κ.2 hcm]
  · have e : (⟨i, hi⟩ : Fin n) ≠ p := fun h => hip (congrArg Fin.val h)
    rw [ite_eq_right e, ite_eq_right hip]
    by_cases hik : i = κ.val
    · have e' : (⟨i, hi⟩ : Fin n) = κ := Fin.ext hik
      rw [ite_eq_left e', ite_eq_left hik, tabAt_of_lt _ p.2 hcm]
    · have e' : (⟨i, hi⟩ : Fin n) ≠ κ := fun h => hik (congrArg Fin.val h)
      rw [ite_eq_right e', ite_eq_right hik, tabAt_of_lt _ hi hcm]

/-- The new `λ` table of the exchange, entry by entry (`swapLam`). -/
theorem tabAt_swapLam (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) (p κ : Fin n) (Bn : ℤ) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    tabAt (swapLam lam d p κ Bn) i j =
      if i = p.val ∧ j < p.val then tabAt lam κ j
      else if i = κ.val ∧ j < p.val then tabAt lam p j
      else if κ.val < i ∧ j = κ.val then
        (d (κ.val + 1) * tabAt lam i p - lam κ p * tabAt lam i κ) / d (p.val + 1)
      else if κ.val < i ∧ j = p.val then
        (Bn * tabAt lam i κ + lam κ p *
          ((d (κ.val + 1) * tabAt lam i p - lam κ p * tabAt lam i κ) / d (p.val + 1))) /
            d (κ.val + 1)
      else tabAt lam i j := by
  rw [tabAt_of_lt _ hi hj, tabAt_of_lt _ κ.2 hj, tabAt_of_lt _ p.2 hj, tabAt_of_lt _ hi p.2,
    tabAt_of_lt _ hi κ.2, tabAt_of_lt _ hi hj]
  unfold swapLam
  have c1 : ((⟨i, hi⟩ : Fin n) = p ∧ (⟨j, hj⟩ : Fin n) < p) ↔ (i = p.val ∧ j < p.val) := by
    rw [Fin.ext_iff, Fin.lt_def]
  have c2 : ((⟨i, hi⟩ : Fin n) = κ ∧ (⟨j, hj⟩ : Fin n) < p) ↔ (i = κ.val ∧ j < p.val) := by
    rw [Fin.ext_iff, Fin.lt_def]
  have c3 : (κ < (⟨i, hi⟩ : Fin n) ∧ (⟨j, hj⟩ : Fin n) = κ) ↔ (κ.val < i ∧ j = κ.val) := by
    rw [Fin.ext_iff, Fin.lt_def]
  have c4 : (κ < (⟨i, hi⟩ : Fin n) ∧ (⟨j, hj⟩ : Fin n) = p) ↔ (κ.val < i ∧ j = p.val) := by
    rw [Fin.ext_iff, Fin.lt_def]
  simp only [c1, c2, c3, c4]

/-- The table `λ` after the exchange. -/
theorem iSwap_lam (s : IState n m) (p κ : Fin n) :
    (iSwap s p κ).lam = swapLam s.lam s.d p κ (swapD s p κ) := by
  unfold iSwap
  rw [IState.memo_eq]

/-! ### Passes and runs -/

theorem iStep_of {s : IState n m} (h : 2 ≤ s.k ∧ s.k ≤ n) :
    iStep s = iStepAt s ⟨s.k - 2, by omega⟩ ⟨s.k - 1, by omega⟩ := by
  unfold iStep
  rw [IState.memo_eq, dite_eq_left h]

/-- A pass outside `2 ≤ k ≤ n` changes nothing. -/
theorem iStep_of_not {s : IState n m} (h : ¬(2 ≤ s.k ∧ s.k ≤ n)) : iStep s = s := by
  unfold iStep
  rw [IState.memo_eq, dite_eq_right h]

/-- `iRedLoop` one step at a time. -/
theorem iRedLoop_succ (s : IState n m) (κ : Fin n) {t : ℕ} (h : t + 2 ≤ κ.val) :
    iRedLoop s κ (t + 1) = iRed (iRedLoop s κ t) κ ⟨κ.val - 2 - t, by omega⟩ := by
  rw [iRedLoop, dite_eq_left h]

/-- The loop of `(*)` keeps the subscript `k`. -/
theorem iRedLoop_k (s : IState n m) (κ : Fin n) : ∀ t, (iRedLoop s κ t).k = s.k
  | 0 => rfl
  | t + 1 => by
    by_cases h : t + 2 ≤ κ.val
    · rw [iRedLoop_succ s κ h, iRed_k, iRedLoop_k s κ t]
    · rw [iRedLoop, dite_eq_right h, iRedLoop_k s κ t]

/-- **A run, one pass at a time**: the last pass of `F + 1` passes is a pass from the state
after `F` passes, unless the run has stopped. -/
theorem iRun_succ_snoc : ∀ (F : ℕ) (s : IState n m),
    iRun (F + 1) s = if (iRun F s).k ≤ n then iStep (iRun F s) else iRun F s
  | 0, s => by
    show (if s.k ≤ n then iRun 0 (iStep s) else s) = if s.k ≤ n then iStep s else s
    rfl
  | F + 1, s => by
    have e : iRun (F + 2) s = if s.k ≤ n then iRun (F + 1) (iStep s) else s := rfl
    have e' : iRun (F + 1) s = if s.k ≤ n then iRun F (iStep s) else s := rfl
    rw [e, e']
    by_cases hk : s.k ≤ n
    · rw [ite_eq_left hk, ite_eq_left hk, iRun_succ_snoc F (iStep s)]
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]

/-- A run that has stopped stays put. -/
theorem iRun_stable {F : ℕ} {s : IState n m} (h : n < (iRun F s).k) :
    ∀ G, iRun (F + G) s = iRun F s
  | 0 => rfl
  | G + 1 => by
    rw [← Nat.add_assoc, iRun_succ_snoc, iRun_stable h G, ite_eq_right (by omega)]

/-! ### The bounds on every stored integer -/

/-- Every integer stored by `s` is below `2 ^ K` in absolute value, and `d_l ≥ 1` for `l ≤ n`
(only the entries `λ_ij`, `j < i`, are bounded: the others are never read). -/
structure LLLBnd (K : ℕ) (s : IState n m) : Prop where
  d_pos : ∀ l ≤ n, 1 ≤ s.d l
  d_lt : ∀ l ≤ n, (s.d l).natAbs < 2 ^ K
  b_lt : ∀ i c, (tabAt s.b i c).natAbs < 2 ^ K
  lam_lt : ∀ i j, j < i → (tabAt s.lam i j).natAbs < 2 ^ K

/-- Raising the bit bound keeps the bounds. -/
theorem LLLBnd.mono {K K' : ℕ} {s : IState n m} (h : LLLBnd K s) (hK : K ≤ K') : LLLBnd K' s := by
  have hp : 2 ^ K ≤ 2 ^ K' := Nat.pow_le_pow_right (by norm_num) hK
  exact ⟨h.d_pos, fun l hl => lt_of_lt_of_le (h.d_lt l hl) hp,
    fun i c => lt_of_lt_of_le (h.b_lt i c) hp, fun i j hji => lt_of_lt_of_le (h.lam_lt i j hji) hp⟩

/-- The bound does not involve `k`. -/
theorem LLLBnd.setK {K : ℕ} {s : IState n m} (h : LLLBnd K s) (k : ℕ) : LLLBnd K { s with k := k } :=
  ⟨h.d_pos, h.d_lt, h.b_lt, h.lam_lt⟩

/-- The bounds do not depend on the subscript `k`. -/
theorem LLLBnd.of_setK {K k : ℕ} {s : IState n m} (h : LLLBnd K { s with k := k }) : LLLBnd K s :=
  ⟨h.d_pos, h.d_lt, h.b_lt, h.lam_lt⟩

/-- The bit bound `4 n (⌊log₂ B⌋ + 1)` of [LLL82, (1.26)], `B = maxNormSq z`. -/
def lllBits (z : Fin n → Fin m → ℤ) : ℕ := 4 * n * (Nat.log 2 (maxNormSq z) + 1)

/-- `StoredBound` gives `LLLBnd` with the bit bound. -/
theorem lllBnd_of_storedBound {s : IState n m} {B : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    (h : StoredBound B s) : LLLBnd (4 * n * (Nat.log 2 B + 1)) s := by
  obtain ⟨hd, hl, hb⟩ := natAbs_lt_of_storedBound hB hn h
  refine ⟨h.d_ge, hd, fun i c => ?_, fun i j hji => ?_⟩
  · by_cases hic : i < n ∧ c < m
    · rw [tabAt_of_lt _ hic.1 hic.2]
      exact hb _ _
    · rw [tabAt_of_not _ hic, Int.natAbs_zero]
      exact Nat.two_pow_pos _
  · by_cases hij : i < n ∧ j < n
    · rw [tabAt_of_lt _ hij.1 hij.2]
      exact hl _ _ (by rw [Fin.lt_def]; exact hji)
    · rw [tabAt_of_not _ hij, Int.natAbs_zero]
      exact Nat.two_pow_pos _

/-- **The bounds at every pass start** of the run of `lllInt`. -/
theorem lllBnd_run (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) (hn : 1 ≤ n) (F : ℕ) :
    LLLBnd (lllBits z) (iRun F (iInit z)) :=
  lllBnd_of_storedBound (one_le_maxNormSq z) hn (iRun_storedBound z hz F)

/-- **The bounds inside every pass**: after `(*)` at `(k − 1, k − 2)`, and after each further step
of the loop of `(*)`. -/
theorem lllBnd_mid (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) (F : ℕ)
    (hk : 2 ≤ (iRun F (iInit z)).k ∧ (iRun F (iInit z)).k ≤ n) (t : ℕ)
    (ht : t ≤ (iRun F (iInit z)).k - 2) :
    LLLBnd (lllBits z) (iRedLoop (iRed (iRun F (iInit z)) ⟨(iRun F (iInit z)).k - 1, by omega⟩
      ⟨(iRun F (iInit z)).k - 2, by omega⟩) ⟨(iRun F (iInit z)).k - 1, by omega⟩ t) :=
  lllBnd_of_storedBound (one_le_maxNormSq z) (by omega) (iRun_storedBound_mid z hz F hk t ht)

/-- **The bounds after a pass**: the next pass start. -/
theorem lllBnd_next (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) (F : ℕ)
    (hk : (iRun F (iInit z)).k ≤ n) (hn : 1 ≤ n) :
    LLLBnd (lllBits z) (iStep (iRun F (iInit z))) := by
  have h := lllBnd_run z hz hn (F + 1)
  rw [iRun_succ_snoc, ite_eq_left hk] at h
  exact h

end ShortestVectorLIP.LLL

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.LLL

/-! ### Integers outside the table region -/

/-- An integer `z` at `P` that avoids the table region `[lo, hi)`: it lies below `lo`, or it
starts at or above `hi` and lies below `F`. -/
def IntOut (w : ℕ) (mem : ℕ → ℕ) (P : ℕ) (z : ℤ) (lo hi F : ℕ) : Prop :=
  IntAt w mem P z lo ∨ (hi ≤ P ∧ IntAt w mem P z F)

namespace IntOut

variable {w : ℕ} {mem mem' : ℕ → ℕ} {P : ℕ} {z : ℤ} {lo hi F F' : ℕ}

/-- The integer lies below `F`. -/
theorem intAt (h : IntOut w mem P z lo hi F) (hlo : lo ≤ F) : IntAt w mem P z F := by
  rcases h with h | ⟨-, h⟩
  · exact h.mono hlo
  · exact h

/-- Raising the bound keeps the integer. -/
theorem mono (h : IntOut w mem P z lo hi F) (hF : F ≤ F') : IntOut w mem P z lo hi F' := by
  rcases h with h | ⟨hP, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hP, h.mono hF⟩

/-- **Frame.** Changes inside the table region or at or above `F` keep the integer. -/
theorem frame (h : IntOut w mem P z lo hi F)
    (hm : ∀ a < F, (a < lo ∨ hi ≤ a) → mem' a = mem a) (hlo : lo ≤ F) :
    IntOut w mem' P z lo hi F := by
  rcases h with h | ⟨hP, h⟩
  · exact Or.inl (h.mono_mem fun a ha => hm a (by omega) (Or.inl ha))
  · exact Or.inr ⟨hP, h.frame fun a ha ha' => hm a ha' (Or.inr (by omega))⟩

/-- **Frame.** Memory unchanged below `F` keeps the integer. -/
theorem of_mem (h : IntOut w mem P z lo hi F) (hm : ∀ a < F, mem' a = mem a) (hlo : lo ≤ F) :
    IntOut w mem' P z lo hi F :=
  h.frame (fun a ha _ => hm a ha) hlo

/-- A new integer at or above `hi`. -/
theorem new (h : IntAt w mem P z F) (hP : hi ≤ P) : IntOut w mem P z lo hi F :=
  Or.inr ⟨hP, h⟩

end IntOut

/-! ### The tables of a state -/

/-- **The tables of a state**: the basis at `Pb`, `λ` at `Pl` and `d` at `Pd`. The headers are
`n, m` at `Pb`, `n, n` at `Pl` and `n + 1` at `Pd`; the pointer cells `Pb + 2 + i m + c`
(`i < n`, `c < m`), `Pl + 2 + i n + j` (`i, j < n`) and `Pd + 1 + l` (`l ≤ n`) point to the
integers `bv i c`, `lv i j` and `dv l`, which avoid the table region `[lo, hi)`. -/
structure TabsAt (w : ℕ) (mem : ℕ → ℕ) (Pb Pl Pd n m : ℕ) (bv lv : ℕ → ℕ → ℤ) (dv : ℕ → ℤ)
    (lo hi F : ℕ) : Prop where
  hdr : mem Pb = n ∧ mem (Pb + 1) = m ∧ mem Pl = n ∧ mem (Pl + 1) = n ∧ mem Pd = n + 1
  b : ∀ i < n, ∀ c < m, IntOut w mem (mem (Pb + 2 + i * m + c)) (bv i c) lo hi F
  lam : ∀ i < n, ∀ j < n, IntOut w mem (mem (Pl + 2 + i * n + j)) (lv i j) lo hi F
  d : ∀ l ≤ n, IntOut w mem (mem (Pd + 1 + l)) (dv l) lo hi F

/-- **The layout of the tables**: the basis, `λ` and `d` one after the other in `[lo, hi)`. -/
def TabsLayout (Pb Pl Pd n m lo hi : ℕ) : Prop :=
  lo ≤ Pb ∧ Pl = Pb + 2 + n * m ∧ Pd = Pl + 2 + n * n ∧ Pd + n + 2 ≤ hi

/-- The tables of an integral state `s`. -/
abbrev StAt (w : ℕ) (mem : ℕ → ℕ) (Pb Pl Pd : ℕ) {n m : ℕ} (s : IState n m) (lo hi F : ℕ) :
    Prop :=
  TabsAt w mem Pb Pl Pd n m (tabAt s.b) (tabAt s.lam) s.d lo hi F

/-- Row-major cells of a row lie before the next row. -/
theorem lll_row_lt {i c m n : ℕ} (hi : i < n) (hc : c < m) : i * m + c < n * m := by
  have : i * m + c < (i + 1) * m := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi)

/-- Two rows: a cell of an earlier row lies before the start of a later row. -/
theorem lll_row_lt_row {i i' c m : ℕ} (hii : i < i') (hc : c < m) : i * m + c < i' * m := by
  have : i * m + c < (i + 1) * m := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hii)

namespace TabsAt

variable {w : ℕ} {mem mem' : ℕ → ℕ} {Pb Pl Pd n m : ℕ} {bv lv : ℕ → ℕ → ℤ} {dv : ℕ → ℤ}
  {lo hi F F' : ℕ}

/-- Raising the bound keeps the tables. -/
theorem mono (h : TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F) (hF : F ≤ F') :
    TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F' :=
  ⟨h.hdr, fun i hi c hc => (h.b i hi c hc).mono hF, fun i hi j hj => (h.lam i hi j hj).mono hF,
    fun l hl => (h.d l hl).mono hF⟩

/-- **Frame.** Memory unchanged below `F` keeps the tables, which lie below `hi ≤ F`. -/
theorem of_mem (h : TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhi : hi ≤ F) (hm : ∀ a < F, mem' a = mem a) :
    TabsAt w mem' Pb Pl Pd n m bv lv dv lo hi F := by
  obtain ⟨hlo, hPl, hPd, hhiPd⟩ := hlay
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb, hl, hd⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi c hc => ?_, fun i hi j hj => ?_, fun l hl' => ?_⟩
  · rw [hm _ (by omega), h1]
  · rw [hm _ (by omega), h2]
  · rw [hm _ (by omega), h3]
  · rw [hm _ (by omega), h4]
  · rw [hm _ (by omega), h5]
  · have := lll_row_lt hi hc
    rw [hm _ (by omega)]
    exact (hb i hi c hc).of_mem hm (by omega)
  · have := lll_row_lt hi hj
    rw [hm _ (by omega)]
    exact (hl i hi j hj).of_mem hm (by omega)
  · rw [hm _ (by omega)]
    exact (hd l hl').of_mem hm (by omega)

end TabsAt

/-! ### Digit counts from bit bounds -/

/-- A number below `2 ^ K` has at most `K` digits. -/
theorem lll_digitLen_le {w : ℕ} (hw : 2 ≤ w) {N K : ℕ} (h : N < 2 ^ K) : digitLen w N ≤ K := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 := digitLen_le_log hw N
    have h2 := Nat.log_lt_of_lt_pow hN.ne' h
    omega

/-- A number below `2 ^ K`, `K ≥ 1`, has binary logarithm below `K`. -/
theorem lll_log_lt {N K : ℕ} (hK : 1 ≤ K) (h : N < 2 ^ K) : Nat.log 2 N + 1 ≤ K := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.log_zero_right, Nat.zero_add]
    exact hK
  · have := Nat.log_lt_of_lt_pow hN.ne' h
    omega

/-- A nonzero integer below `2 ^ K` forces `K ≥ 1`. -/
theorem lll_one_le_of_ne {e : ℤ} {K : ℕ} (he0 : e ≠ 0) (heK : e.natAbs < 2 ^ K) : 1 ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · exfalso
    apply he0
    rw [pow_zero] at heK
    exact Int.natAbs_eq_zero.1 (by omega)
  · exact h

/-- Products of numbers below `2 ^ K`. -/
theorem lll_mul_lt {a b K : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) : a * b < 2 ^ (2 * K) := by
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' ha hb

/-- The numerator `a b − c d` of an entry is below `2 ^ (2 K + 1)`. -/
theorem lll_numer_lt {a b c d : ℤ} {K : ℕ} (ha : a.natAbs < 2 ^ K) (hb : b.natAbs < 2 ^ K)
    (hc : c.natAbs < 2 ^ K) (hd : d.natAbs < 2 ^ K) :
    (a * b - c * d).natAbs < 2 ^ (2 * K + 1) := by
  have h1 : (a * b - c * d).natAbs ≤ (a * b).natAbs + (c * d).natAbs := Int.natAbs_sub_le _ _
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have h2 := lll_mul_lt ha hb
  have h3 := lll_mul_lt hc hd
  rw [pow_succ]
  omega

/-! ### One entry `(a b − c d) / e` -/

namespace LLLEntryW

open BareissEntry

/-- **One entry, Euclidean quotient.** `BareissEntry.program` computes `(a b − c d) / e` for every
`e ≠ 0` (Lean's `Int.ediv`; no divisibility is needed). For integers `a, b, c, d, e` at
`pa, …, pe` below the frontier `f`, all below `2 ^ K` in absolute value, the program writes
`(a b − c d) / e` as a fresh integer at an address `≥ f` in `res`, within `time K` instructions
and `alloc K` cells. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 57) {a b c d e : ℤ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (ha : IntAt w x.mem (x.regs pa) a f) (hb : IntAt w x.mem (x.regs pb) b f)
    (hc : IntAt w x.mem (x.regs pc) c f) (hd : IntAt w x.mem (x.regs pd) d f)
    (he : IntAt w x.mem (x.regs pe) e f) (he0 : e ≠ 0)
    (haK : a.natAbs < 2 ^ K) (hbK : b.natAbs < 2 ^ K) (hcK : c.natAbs < 2 ^ K)
    (hdK : d.natAbs < 2 ^ K) (heK : e.natAbs < 2 ^ K) (hfit : Fits w (f + alloc K)) :
    ∃ y, ExecWithin w program x y (time K) ∧
      f ≤ y.regs res ∧ IntAt w y.mem (y.regs res) ((a * b - c * d) / e) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc K ∧ (∀ a < f, y.mem a = x.mem a) := by
  have hla : digitLen w a.natAbs ≤ K := lll_digitLen_le hw haK
  have hlb : digitLen w b.natAbs ≤ K := lll_digitLen_le hw hbK
  have hlc : digitLen w c.natAbs ≤ K := lll_digitLen_le hw hcK
  have hld : digitLen w d.natAbs ≤ K := lll_digitLen_le hw hdK
  have hle : digitLen w e.natAbs ≤ K := lll_digitLen_le hw heK
  have hab : digitLen w (a * b).natAbs ≤ 2 * K := by
    rw [Int.natAbs_mul]; have := NatMul.digitLen_mul_le hw a.natAbs b.natAbs; omega
  have hcd : digitLen w (c * d).natAbs ≤ 2 * K := by
    rw [Int.natAbs_mul]; have := NatMul.digitLen_mul_le hw c.natAbs d.natAbs; omega
  have hnum := lll_numer_lt haK hbK hcK hdK
  have hlog : Nat.log 2 (a * b - c * d).natAbs + 1 ≤ 2 * K + 1 := lll_log_lt (by omega) hnum
  have hdl : digitLen w (a * b - c * d).natAbs ≤ 2 * K + 1 := lll_digitLen_le hw hnum
  have hallocK := alloc_le (K := K) (nb := Nat.log 2 (a * b - c * d).natAbs + 1) hlog hdl hle
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  obtain ⟨pE, hpE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  rw [hpA] at ha
  rw [hpB] at hb
  rw [hpC] at hc
  rw [hpD] at hd
  rw [hpE] at he
  unfold program
  -- The first product `a b`.
  wram_exec [hpA, hpB, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs mulPa = pA := by subst hx₁; wram_simp [hpA]
  have e₂ : x₁.regs mulPb = pB := by subst hx₁; wram_simp [hpB]
  have e₃ : x₁.regs mulBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs mulFrontier = f := by subst hx₁; wram_simp [hf]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntMul.exec hw (x₁.comap (natBank (k := 36) (n := 57) (by norm_num)))
    (z₁ := a) (z₂ := b) (f := f) e₃ e₄
    (by show IntAt w x₁.mem (x₁.regs mulPa) a f; rw [e₁, em₁]; exact ha)
    (by show IntAt w x₁.mem (x₁.regs mulPb) b f; rw [e₂, em₁]; exact hb)
    (by unfold IntMul.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hint₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs mulRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs mulFrontier = F := ⟨_, rfl⟩
  have hint₁' : IntAt w y₁.mem f (a * b) F₁ := hF₁ ▸ hint₁
  have hhi₁' : F₁ ≤ f + IntMul.alloc (digitLen w a.natAbs) (digitLen w b.natAbs) := hF₁ ▸ hhi₁
  unfold IntMul.alloc at hhi₁'
  have hlo₁ : f < F₁ := hint₁'.lt
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁c : y₁.regs pc = pC := by
    rw [hout₁ pc (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpC]
  have k₁d : y₁.regs pd = pD := by
    rw [hout₁ pd (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpD]
  have k₁e : y₁.regs pe = pE := by
    rw [hout₁ pe (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpE]
  have k₁β : y₁.regs beta = radix w := by
    rw [hout₁ beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by
    rw [hout₁ half (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hhalf]
  -- The second product `c d`.
  wram_exec [hr₁, hF₁, k₁c, k₁d, k₁β]
  refine WP.name fun x₂ hx₂ => ?_
  have f₁ : x₂.regs mulPa = pC := by subst hx₂; wram_simp [k₁c]
  have f₂ : x₂.regs mulPb = pD := by subst hx₂; wram_simp [k₁d]
  have f₃ : x₂.regs mulBeta = radix w := by subst hx₂; wram_simp [k₁β]
  have f₄ : x₂.regs mulFrontier = F₁ := by subst hx₂; wram_simp [hF₁]
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntMul.exec hw (x₂.comap (natBank (k := 36) (n := 57) (by norm_num)))
    (z₁ := c) (z₂ := d) (f := F₁) f₃ f₄
    (by show IntAt w x₂.mem (x₂.regs mulPa) c F₁; rw [f₁, em₂]
        exact (hc.mono_mem hm₁).mono hlo₁.le)
    (by show IntAt w x₂.mem (x₂.regs mulPb) d F₁; rw [f₂, em₂]
        exact (hd.mono_mem hm₁).mono hlo₁.le)
    (by unfold IntMul.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mulRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mulFrontier = F := ⟨_, rfl⟩
  have hint₂' : IntAt w y₂.mem F₁ (c * d) F₂ := hF₂ ▸ hint₂
  have hhi₂' : F₂ ≤ F₁ + IntMul.alloc (digitLen w c.natAbs) (digitLen w d.natAbs) := hF₂ ▸ hhi₂
  unfold IntMul.alloc at hhi₂'
  have hlo₂ : F₁ < F₂ := hint₂'.lt
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂1 : y₂.regs t1 = f := by
    rw [hout₂ t1 (natBank_ne _ (by decide))]; subst hx₂; wram_simp [hr₁]
  have k₂e : y₂.regs pe = pE := by
    rw [hout₂ pe (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁e]
  have k₂β : y₂.regs beta = radix w := by
    rw [hout₂ beta (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by
    rw [hout₂ half (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁h]
  -- The difference `a b - c d`.
  wram_exec [hr₂, hF₂, k₂1, k₂β]
  refine WP.name fun x₃ hx₃ => ?_
  have g₁ : x₃.regs subPa = f := by subst hx₃; wram_simp [k₂1]
  have g₂ : x₃.regs subPb = F₁ := by subst hx₃; wram_simp [hr₂]
  have g₃ : x₃.regs subBeta = radix w := by subst hx₃; wram_simp [k₂β]
  have g₄ : x₃.regs subFrontier = F₂ := by subst hx₃; wram_simp [hF₂]
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (IntSub.exec hw (x₃.comap (natBank (k := 30) (n := 57) (by norm_num)))
    (z₁ := a * b) (z₂ := c * d) (f := F₂) g₃ g₄
    (by show IntAt w x₃.mem (x₃.regs subPa) (a * b) F₂; rw [g₁, em₃]
        exact (hint₁'.mono_mem fun a ha => hm₂ a ha).mono hlo₂.le)
    (by show IntAt w x₃.mem (x₃.regs subPb) (c * d) F₂; rw [g₂, em₃]; exact hint₂')
    (by unfold IntSub.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hint₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs subRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs subFrontier = F := ⟨_, rfl⟩
  have hint₃' : IntAt w y₃.mem F₂ (a * b - c * d) F₃ := hF₃ ▸ hint₃
  have hhi₃' : F₃ ≤ F₂ + IntSub.alloc (digitLen w (a * b).natAbs)
      (digitLen w (c * d).natAbs) := hF₃ ▸ hhi₃
  unfold IntSub.alloc at hhi₃'
  have hlo₃ : F₂ < F₃ := hint₃'.lt
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have k₃e : y₃.regs pe = pE := by
    rw [hout₃ pe (natBank_ne _ (by decide))]; subst hx₃; wram_simp [k₂e]
  have k₃β : y₃.regs beta = radix w := by
    rw [hout₃ beta (natBank_ne _ (by decide))]; subst hx₃; wram_simp [k₂β]
  have k₃h : y₃.regs half = w / 2 := by
    rw [hout₃ half (natBank_ne _ (by decide))]; subst hx₃; wram_simp [k₂h]
  -- The Euclidean quotient by `e`.
  wram_exec [hr₃, hF₃, k₃e, k₃β, k₃h]
  refine WP.name fun x₄ hx₄ => ?_
  have h₁ : x₄.regs divPa = F₂ := by subst hx₄; wram_simp [hr₃]
  have h₂ : x₄.regs divPb = pE := by subst hx₄; wram_simp [k₃e]
  have h₃ : x₄.regs divBeta = radix w := by subst hx₄; wram_simp [k₃β]
  have h₄ : x₄.regs divHalf = w / 2 := by subst hx₄; wram_simp [k₃h]
  have h₅ : x₄.regs divFrontier = F₃ := by subst hx₄; wram_simp [hF₃]
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have heF₃ : IntAt w y₃.mem pE e F₃ := by
    have h1 : IntAt w y₁.mem pE e F₁ := (he.mono_mem hm₁).mono hlo₁.le
    have h2 : IntAt w y₂.mem pE e F₂ := (h1.mono_mem fun a ha => hm₂ a ha).mono hlo₂.le
    exact (h2.mono_mem fun a ha => hm₃ a ha).mono hlo₃.le
  wram_call (IntDiv.exec hw (x₄.comap (natBank (k := 45) (n := 57) (by norm_num)))
    (z := a * b - c * d) (d := e) (f := F₃) h₃ h₄ h₅
    (by show IntAt w x₄.mem (x₄.regs divPa) (a * b - c * d) F₃; rw [h₁, em₄]; exact hint₃')
    (by show IntAt w x₄.mem (x₄.regs divPb) e F₃; rw [h₂, em₄]; exact heF₃) he0
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hr₄, hR₄, hint₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨Q₄, hQ₄⟩ : ∃ q, y₄.regs divResq = q := ⟨_, rfl⟩
  have hRQ : F₃ ≤ Q₄ := by
    have h := hR₄.lt
    rw [show y₄.regs (natBank (k := 45) (n := 57) (by norm_num) IntDiv.resq) = Q₄ from hQ₄] at h
    omega
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs divFrontier = F := ⟨_, rfl⟩
  have hint₄' : IntAt w y₄.mem Q₄ ((a * b - c * d) / e) F₄ := hQ₄ ▸ hF₄ ▸ hint₄
  have hhi₄' : F₄ ≤ F₃ + IntDiv.alloc (Nat.log 2 (a * b - c * d).natAbs + 1)
      (digitLen w (a * b - c * d).natAbs) (digitLen w e.natAbs) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  wram_exec [hF₄, hQ₄]
  refine ⟨?_, by wram_simp; omega, by wram_simp [hF₄]; exact hint₄', by wram_simp; omega,
    fun a ha => ?_⟩
  · have := time_le hla hlb hlc hld hab hcd hlog hdl hle
    omega
  · simp only [Data.set_mem]
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]

/-- **One entry on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 57 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {a b c d e : ℤ} {K f : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (ha : IntAt w x.mem (x.regs (g pa)) a f) (hb : IntAt w x.mem (x.regs (g pb)) b f)
    (hc : IntAt w x.mem (x.regs (g pc)) c f) (hd : IntAt w x.mem (x.regs (g pd)) d f)
    (he : IntAt w x.mem (x.regs (g pe)) e f) (he0 : e ≠ 0)
    (haK : a.natAbs < 2 ^ K) (hbK : b.natAbs < 2 ^ K) (hcK : c.natAbs < 2 ^ K)
    (hdK : d.natAbs < 2 ^ K) (heK : e.natAbs < 2 ^ K) (hfit : Fits w (f + alloc K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time K) ∧
      f ≤ y.regs (g res) ∧
      IntAt w y.mem (y.regs (g res)) ((a * b - c * d) / e) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf ha hb hc hd he he0 haK hbK hcK
      hdK heK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLEntryW

end ShortestVectorLIP.WordRAM
