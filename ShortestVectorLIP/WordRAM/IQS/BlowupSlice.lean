import ShortestVectorLIP.WordRAM.IQS.BlowupPencil

/-!
# [IQS18] on the word RAM, XII: the slices of a list of blown-up vectors

The last step of the [IQS18]-based shrunk-subspace oracle (`Algorithm.iqsProjOfCert`) slices the spanning vectors
`w : α × Fin (d + 1) → ℚ` of the certificate at `0`, `w ↦ w(·, 0)` (`sliceMap 0`). This module writes the list of
slices `L.map (sliceMap 0)` (`FVecListAt`) of a list `L` (`FVecListAt`) by pointer copies: entry `a` of slice `i` is
the entry `(a, 0)` of `L[i]`, whose index is `e(a) (d + 1)` (`SliceW.symm_slice`). It proves no numbered lemma of the
paper.

## The program

`SliceW.program` (18 registers), for `N = |L|` and `n = card α` in `nn`, `d + 1` in `dd`, at the frontier `f`:

* the header `N, n` of the output list at `f`, its `N` pointer cells at `f + 2`, and the output vectors one after the
  other with the stride `n + 1` from `OB = f + 2 + N` on;
* a prologue loop (`ptrBody`, as in `PadFamW`): the pointer cell `f + 2 + i` of vector `i` and its length cell `n`;
* one counted loop over the `N n` entries (`cellBody`): entry `a` of vector `i` (`i = e / n`, `a = e % n`) points to
  the rational of entry `a (d + 1)` of `L[i]`. No number is read or written.

## Costs

`SliceW.time N n = 17 N n + 7 N + 20` instructions and `SliceW.alloc N n = (N + 1)(n + 1) + N + 2` cells (the
frontier advances by exactly `N (n + 1) + N + 2`). Both are polynomial in the dimensions only.

## Main results

* `SliceW.exec`, `SliceW.exec_rename`; `time_mono`, `alloc_mono`, `time_le`, `alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace SliceW

/-! ### The slices -/

/-- The slice: `(sliceMap k u) a = u (a, k)`. -/
theorem sliceMap_apply' {α : Type*} {D : ℕ} (k : Fin D) (u : α × Fin D → ℚ) (a : α) :
    sliceMap (K := ℚ) k u a = u (a, k) := rfl

/-- Entry `i` of the list of slices. -/
theorem get_map_slice {α : Type*} {d : ℕ} (L : List (α × Fin (d + 1) → ℚ))
    (i : Fin (L.map (sliceMap (K := ℚ) (n := α) (0 : Fin (d + 1)))).length) (a : α) :
    (L.map (sliceMap (K := ℚ) (n := α) (0 : Fin (d + 1)))).get i a =
      L.get (Fin.cast (List.length_map _) i) (a, 0) := by
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  rfl

/-- **The entry `(a, 0)` of a blown-up vector** has the index `a (d + 1)`. -/
theorem symm_slice {α : Type*} [FinEnum α] {d a : ℕ} (ha : a < FinEnum.card α)
    (h : a * (d + 1) < FinEnum.card (α × Fin (d + 1))) :
    (FinEnum.equiv.symm ⟨a * (d + 1), h⟩ : α × Fin (d + 1)) = (FinEnum.equiv.symm ⟨a, ha⟩, 0) := by
  have hq : a * (d + 1) / (d + 1) = a := Nat.mul_div_cancel a (Nat.succ_pos d)
  have hr : a * (d + 1) % (d + 1) = 0 := Nat.mul_mod_left a (d + 1)
  obtain ⟨h₁, h₂⟩ := PencilW.symm_prod_fin (α := α) (d' := d + 1) ⟨a * (d + 1), h⟩
    (by show a * (d + 1) / (d + 1) < FinEnum.card α; rw [hq]; exact ha)
  refine Prod.ext ?_ (Fin.ext ?_)
  · rw [h₁]; congr 1; exact Fin.ext hq
  · rw [h₂, Fin.val_zero]; exact hr

/-- Two entry cells `OB + i (n + 1) + 1 + a` of the output (`a < n`) of different entries `i n + a` differ. -/
theorem cell_ne {n i a i' a' : ℕ} (ha : a < n) (ha' : a' < n) (hlt : i' * n + a' < i * n + a) :
    i' * (n + 1) + 1 + a' ≠ i * (n + 1) + 1 + a := by
  rcases Nat.lt_or_ge i' i with h | h
  · have h1 : (i' + 1) * (n + 1) ≤ i * (n + 1) := Nat.mul_le_mul_right _ h
    have h2 : (i' + 1) * (n + 1) = i' * (n + 1) + n + 1 := by ring
    omega
  · rcases Nat.lt_or_ge i i' with h' | h'
    · have h3 : (i + 1) * n ≤ i' * n := Nat.mul_le_mul_right _ h'
      have h4 : (i + 1) * n = i * n + n := by ring
      omega
    · have e : i = i' := le_antisymm h h'
      subst e
      omega

/-- The length cell `OB + i' (n + 1)` of an output vector is no entry cell `OB + i (n + 1) + 1 + a` (`a < n`). -/
theorem head_ne_cell {n i a i' : ℕ} (ha : a < n) : i' * (n + 1) ≠ i * (n + 1) + 1 + a := by
  rcases Nat.lt_or_ge i i' with h | h
  · have h1 : (i + 1) * (n + 1) ≤ i' * (n + 1) := Nat.mul_le_mul_right _ h
    have h2 : (i + 1) * (n + 1) = i * (n + 1) + n + 1 := by ring
    omega
  · have h1 : i' * (n + 1) ≤ i * (n + 1) := Nat.mul_le_mul_right _ h
    omega

/-! ### Registers -/

/-- Input: the list `L` (preserved). -/
abbrev pL : Fin 18 := 0
/-- Input: the length `n = card α` of the slices (preserved). -/
abbrev nn : Fin 18 := 1
/-- Input: `d + 1` (preserved). -/
abbrev dd : Fin 18 := 2
/-- The frontier. -/
abbrev frontier : Fin 18 := 3
/-- Output: the list of slices, at the initial frontier. -/
abbrev res : Fin 18 := 4
/-- Constant one. -/
abbrev one : Fin 18 := 5
/-- Constant two. -/
abbrev two : Fin 18 := 6
/-- The length `N = |L|`. -/
abbrev nL : Fin 18 := 7
/-- The pointer cells of the output list. -/
abbrev fb : Fin 18 := 8
/-- The first output vector. -/
abbrev ob : Fin 18 := 9
/-- The stride `n + 1`. -/
abbrev sz : Fin 18 := 10
/-- The vector index `i`. -/
abbrev gi : Fin 18 := 11
/-- The address of output vector `i` (prologue). -/
abbrev og : Fin 18 := 12
/-- The entry index `e`. -/
abbrev ix : Fin 18 := 13
/-- The entry `a = e % n`. -/
abbrev ai : Fin 18 := 14
/-- Scratch. -/
abbrev s : Fin 18 := 15
/-- Scratch. -/
abbrev t : Fin 18 := 16
/-- The number `N n` of entries. -/
abbrev cnt : Fin 18 := 17

/-! ### The program -/

/-- One output vector `i` (prologue): its pointer cell `fb + i` and its length cell `n` at `og`. -/
def ptrBody : Code .standard 18 := ram[ s ← fb + gi; *s ← og; *og ← nn; og ← og + sz; gi ← gi + one ]

/-- One entry `e` (`i = e / n`, `a = e % n`): the pointer of entry `a (d + 1)` of `L[i]` goes into the entry cell
`ob + i (n + 1) + 1 + a`. -/
def cellBody : Code .standard 18 := ram[
  gi ← ix / nn; ai ← ix % nn; s ← pL + two; s ← s + gi; s ← *s; s ← s + one; t ← ai * dd; s ← s + t; t ← *s;
  s ← gi * sz; s ← ob + s; s ← s + one; s ← s + ai; *s ← t; ix ← ix + one ]

/-- **The slices** `L.map (sliceMap 0)` of the list `L` at `pL`, for `n = card α` in `nn` and `d + 1` in `dd`. -/
def program : Code .standard 18 := ram[
  one ← #1; two ← #2; nL ← *pL;
  res ← frontier; *res ← nL; t ← res + one; *t ← nn;
  fb ← res + two; ob ← fb + nL; sz ← nn + one; t ← nL * sz; frontier ← ob + t;
  gi ← #0; og ← ob;
  while gi < nL do [ ⟪ptrBody⟫ ];
  cnt ← nL * nn; ix ← #0;
  while ix < cnt do [ ⟪cellBody⟫ ] ]

/-- The instruction bound, for `N` vectors and slices of length `n`. -/
def time (N n : ℕ) : ℕ := 17 * (N * n) + 7 * N + 20

/-- The cells allocated at the frontier (an upper bound: the frontier advances by `N (n + 1) + N + 2`, the header, the
pointer cells and the `N` vectors; the factor `N + 1` keeps `n + 1` below the bound when `N = 0`). -/
def alloc (N n : ℕ) : ℕ := (N + 1) * (n + 1) + N + 2

/-- `time` is monotone. -/
theorem time_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') : time N n ≤ time N' n' := by
  unfold time
  have := Nat.mul_le_mul hN hn
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') : alloc N n ≤ alloc N' n' := by
  unfold alloc
  have := Nat.mul_le_mul (Nat.add_le_add_right hN 1) (Nat.add_le_add_right hn 1)
  omega

/-- **Closed form** of `time`: `time N n ≤ 44 (N + 1)(n + 1)`. -/
theorem time_le (N n : ℕ) : time N n ≤ 44 * ((N + 1) * (n + 1)) := by
  unfold time
  have h : (N + 1) * (n + 1) = N * n + N + n + 1 := by ring
  rw [h]
  omega

/-- **Closed form** of `alloc`: `alloc N n ≤ 4 (N + 1)(n + 1)`. -/
theorem alloc_le (N n : ℕ) : alloc N n ≤ 4 * ((N + 1) * (n + 1)) := by
  unfold alloc
  have h : N + 1 ≤ (N + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! #### The prologue loop -/

/-- The invariant of the prologue loop after `i` rounds, from the data `y₀` at its start: the pointer cells `FB + i'`
and the length cells `OB + i' S` of the vectors `i' < i`. -/
def PInv (y₀ : Data 18) (FB OB S n : ℕ) (i : ℕ) (y : Data 18) : Prop :=
  (∀ q : Fin 18, q ≠ s → q ≠ og → q ≠ gi → y.regs q = y₀.regs q) ∧ y.regs og = OB + i * S ∧
    (∀ i' < i, y.mem (FB + i') = OB + i' * S) ∧ (∀ i' < i, y.mem (OB + i' * S) = n) ∧
    (∀ a, ¬(FB ≤ a ∧ a < FB + i) → (∀ i' < i, a ≠ OB + i' * S) → y.mem a = y₀.mem a)

/-- **One output vector of the prologue.** -/
theorem ptrBody_exec {w : ℕ} (y₀ : Data 18) {FB OB S n N : ℕ} (hfb : y₀.regs fb = FB) (hsz : y₀.regs sz = S)
    (hnn : y₀.regs nn = n) (hone : y₀.regs one = 1) (hS : 0 < S) (hOB : FB + N ≤ OB)
    (hfit : Fits w (OB + N * S)) (y : Data 18) (hy : PInv y₀ FB OB S n (y.regs gi) y) (hlt : y.regs gi < N) :
    ∃ z, ExecWithin w ptrBody y z 5 ∧ PInv y₀ FB OB S n (y.regs gi + 1) z ∧ z.regs gi = y.regs gi + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs gi = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hog, hpre, hhead, hrest⟩ := hy
  have r_fb : y.regs fb = FB := by rw [hregs fb (by decide) (by decide) (by decide), hfb]
  have r_sz : y.regs sz = S := by rw [hregs sz (by decide) (by decide) (by decide), hsz]
  have r_nn : y.regs nn = n := by rw [hregs nn (by decide) (by decide) (by decide), hnn]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  obtain ⟨iS, hiS⟩ : ∃ v, i * S = v := ⟨_, rfl⟩
  have hiS' : (i + 1) * S = iS + S := by rw [← hiS]; ring
  have hle : (i + 1) * S ≤ N * S := Nat.mul_le_mul_right _ hlt
  rw [hiS] at hog
  have hlow : ∀ i' < i, i' * S + S ≤ iS := fun i' hi' => by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hi')
    rw [Nat.succ_mul, hiS] at this
    exact this
  have hf₁ : Fits w (FB + i) := hfit.of_le (by omega)
  have hf₂ : Fits w (OB + iS + S) := hfit.of_le (by omega)
  have hf₃ : Fits w (i + 1) := hfit.of_le (by omega)
  unfold ptrBody
  wram_exec [r_fb, hi, hog, r_nn, r_sz, r_one]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, ?_, fun i' hi' => ?_, fun i' hi' => ?_, fun a ha₁ ha₂ => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₁ h₂ h₃
  · wram_simp
    rw [hiS']
    omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · have := hlow i' h
      have e₁ := hpre i' h
      wram_simp
      exact e₁
    · subst h
      wram_simp
      rw [hiS]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · have := hlow i' h
      have e₁ := hhead i' h
      wram_simp
      exact e₁
    · subst h
      rw [hiS]
      wram_simp
  · have hne₁ : a ≠ FB + i := fun h => ha₁ ⟨by omega, by omega⟩
    have hne₂ : a ≠ OB + iS := fun h => ha₂ i (by omega) (by rw [hiS]; exact h)
    wram_simp
    exact hrest a (fun h => ha₁ ⟨h.1, by omega⟩) fun i' hi' => ha₂ i' (by omega)

/-! #### The entries -/

/-- The invariant of the loop over the entries after `e` rounds, from the data `y₀` at its start: the entry cells
`OB + i S + 1 + a` (`a < n`) of the entries `i n + a < e` hold `src i a`, and every other cell is unchanged. -/
def CInv (y₀ : Data 18) (OB n : ℕ) (src : ℕ → ℕ → ℕ) (e : ℕ) (y : Data 18) : Prop :=
  (∀ q : Fin 18, q ≠ gi → q ≠ ai → q ≠ s → q ≠ t → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ i a, a < n → i * n + a < e → y.mem (OB + (i * (n + 1) + 1 + a)) = src i a) ∧
    (∀ c, (∀ i a, a < n → i * n + a < e → c ≠ OB + (i * (n + 1) + 1 + a)) → y.mem c = y₀.mem c)

/-- **One entry.** -/
theorem cellBody_exec {w : ℕ} (y₀ : Data 18) {PL OB D n N f : ℕ} (hpL : y₀.regs pL = PL)
    (hnn : y₀.regs nn = n) (hdd : y₀.regs dd = D) (hob : y₀.regs ob = OB) (hsz : y₀.regs sz = n + 1)
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hfOB : f ≤ OB)
    (hsrc : ∀ i < N, ∀ a < n, PL + 2 + i < f ∧ y₀.mem (PL + 2 + i) + 1 + a * D < f)
    (hfit : Fits w (OB + N * (n + 1))) (y : Data 18)
    (hy : CInv y₀ OB n (fun i a => y₀.mem (y₀.mem (PL + 2 + i) + 1 + a * D)) (y.regs ix) y)
    (hlt : y.regs ix < N * n) :
    ∃ z, ExecWithin w cellBody y z 15 ∧
      CInv y₀ OB n (fun i a => y₀.mem (y₀.mem (PL + 2 + i) + 1 + a * D)) (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pL : y.regs pL = PL := by rw [hregs pL (by decide) (by decide) (by decide) (by decide) (by decide), hpL]
  have r_nn : y.regs nn = n := by rw [hregs nn (by decide) (by decide) (by decide) (by decide) (by decide), hnn]
  have r_dd : y.regs dd = D := by rw [hregs dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  have r_ob : y.regs ob = OB := by rw [hregs ob (by decide) (by decide) (by decide) (by decide) (by decide), hob]
  have r_sz : y.regs sz = n + 1 := by
    rw [hregs sz (by decide) (by decide) (by decide) (by decide) (by decide), hsz]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by
    rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hlt; omega
  obtain ⟨i, hi⟩ : ∃ v, e / n = v := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ v, e % n = v := ⟨_, rfl⟩
  have hiN : i < N := hi ▸ (Nat.div_lt_iff_lt_mul hn).2 hlt
  have han : a < n := ha ▸ Nat.mod_lt _ hn
  have hea : e = i * n + a := by rw [← hi, ← ha, Nat.mul_comm]; exact (Nat.div_add_mod e n).symm
  have hie : i ≤ e := hi ▸ Nat.div_le_self e n
  have hae : a ≤ e := ha ▸ Nat.mod_le e n
  have hNn : N * n ≤ N * (n + 1) := Nat.mul_le_mul_left N (Nat.le_add_right n 1)
  obtain ⟨h₁, h₂⟩ := hsrc i hiN a han
  -- the cell written
  obtain ⟨iS, hiS⟩ : ∃ v, i * (n + 1) = v := ⟨_, rfl⟩
  have hiS' : iS + (n + 1) ≤ N * (n + 1) := by
    rw [← hiS]
    have := Nat.mul_le_mul_right (n + 1) hiN
    rw [Nat.succ_mul] at this
    exact this
  -- the loads read unchanged cells
  have hnc : ∀ c < OB, ∀ i' a', a' < n → i' * n + a' < e → c ≠ OB + (i' * (n + 1) + 1 + a') :=
    fun c hc i' a' _ _ => by omega
  have m₁ : y.mem (PL + 2 + i) = y₀.mem (PL + 2 + i) := hrest _ (hnc _ (by omega))
  obtain ⟨V, hV⟩ : ∃ v, y₀.mem (PL + 2 + i) = v := ⟨_, rfl⟩
  rw [hV] at h₂
  have m₂ : y.mem (V + 1 + a * D) = y₀.mem (V + 1 + a * D) := hrest _ (hnc _ (by omega))
  have hf₁ : Fits w i := hfit.of_le (by omega)
  have hf₂ : Fits w a := hfit.of_le (by omega)
  have hf₃ : Fits w (PL + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (PL + 2 + i) := hfit.of_le (by omega)
  have hf₅ : Fits w (V + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (a * D) := hfit.of_le (by omega)
  have hf₇ : Fits w (V + 1 + a * D) := hfit.of_le (by omega)
  have hf₈ : Fits w iS := hfit.of_le (by omega)
  have hf₉ : Fits w (OB + iS) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (OB + iS + 1) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (OB + iS + 1 + a) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (e + 1) := hfit.of_le (by omega)
  have hii : e / n = i := hi
  have haa : e % n = a := ha
  have hwr : OB + iS + 1 + a = OB + (i * (n + 1) + 1 + a) := by rw [hiS]; omega
  unfold cellBody
  wram_exec [he, r_nn, hii, haa, r_pL, r_two, m₁, hV, r_one, r_dd, m₂, r_sz, r_ob, hiS]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, fun i' a' ha' hlt' => ?_, fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₁ h₂ h₃ h₄ h₅
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
    · have hne := cell_ne han ha' (show i' * n + a' < i * n + a by omega)
      have e₁ := hpre i' a' ha' h
      have hne' : OB + (i' * (n + 1) + 1 + a') ≠ OB + iS + 1 + a := by rw [hwr]; omega
      wram_simp
      exact e₁
    · obtain ⟨q₁, q₂⟩ := rowMajor_div_mod' (a := i') ha'
      obtain ⟨p₁, p₂⟩ := rowMajor_div_mod' (a := i) han
      rw [h, hea] at q₁ q₂
      have ei : i' = i := q₁.symm.trans p₁
      have ea : a' = a := q₂.symm.trans p₂
      subst ei ea
      rw [← hwr]
      beta_reduce
      rw [hV]
      wram_simp
  · have hne : c ≠ OB + iS + 1 + a := by rw [hwr]; exact hc i a han (by omega)
    wram_simp
    exact hrest c fun i' a' ha' hlt' => hc i' a' ha' (by omega)

set_option maxHeartbeats 4000000 in
/-- **The slices on the word RAM.** For a list `L` of vectors `α × Fin (d + 1) → ℚ` at `pL` (`FVecListAt`) below the
frontier `f`, `card α` in `nn` and `d + 1` in `dd`, the program writes the list of slices `L.map (sliceMap 0)`
(`FVecListAt`), whose entries point to entries of the vectors of `L`, at `f`, leaves `f` in `res` and advances the
frontier to `f + alloc |L| (card α)`, within `time |L| (card α)` instructions. Memory below `f`, `pL`, `nn` and `dd`
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 18) {α : Type*} [FinEnum α] {d PL f : ℕ}
    {L : List (α × Fin (d + 1) → ℚ)} (hf : x.regs frontier = f) (hpL : x.regs pL = PL)
    (hnn : x.regs nn = FinEnum.card α) (hdd : x.regs dd = d + 1) (hL : FVecListAt w x.mem PL L f)
    (hfit : Fits w (f + alloc L.length (FinEnum.card α))) :
    ∃ y, ExecWithin w program x y (time L.length (FinEnum.card α)) ∧
      FVecListAt w y.mem (y.regs res) (L.map (sliceMap (K := ℚ) (n := α) (0 : Fin (d + 1))))
        (y.regs frontier) ∧ y.regs res = f ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc L.length (FinEnum.card α) ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pL = PL ∧
      y.regs nn = FinEnum.card α ∧ y.regs dd = d + 1 := by
  obtain ⟨N, hN⟩ : ∃ v, L.length = v := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ v, FinEnum.card α = v := ⟨_, rfl⟩
  have hL' := hL
  obtain ⟨hPf, hmN, hmK, hvec⟩ := hL'
  rw [hN] at hPf hmN hfit
  rw [hn] at hnn hfit
  have hK : FinEnum.card (α × Fin (d + 1)) = n * (d + 1) := by rw [PencilW.card_prod_fin, hn]
  have hal : alloc N n = (N + 1) * (n + 1) + N + 2 := rfl
  rw [hal] at hfit
  have hA1 : (N + 1) * (n + 1) = N * (n + 1) + (n + 1) := by ring
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + N) := hfit.of_le (by omega)
  have hf₄ : Fits w (n + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (N * (n + 1)) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + N + N * (n + 1)) := hfit.of_le (by omega)
  have hmN' : x.mem PL = N := hmN
  unfold program
  wram_exec [hf, hpL, hmN', hnn]
  refine WP.name fun y₀ hy₀ => ?_
  -- the prologue loop
  have y₀fb : y₀.regs fb = f + 2 := by subst hy₀; wram_simp
  have y₀sz : y₀.regs sz = n + 1 := by subst hy₀; wram_simp
  have y₀nn : y₀.regs nn = n := by subst hy₀; wram_simp [hnn]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀gi : y₀.regs gi = 0 := by subst hy₀; wram_simp
  have y₀og : y₀.regs og = f + 2 + N := by subst hy₀; wram_simp
  have y₀nL : y₀.regs nL = N := by subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 18, q ≠ one → q ≠ two → q ≠ nL → q ≠ res → q ≠ t → q ≠ fb → q ≠ ob → q ≠ sz →
      q ≠ frontier → q ≠ gi → q ≠ og → y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁; subst hy₀; wram_simp
  have y₀m : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  have y₀h : y₀.mem f = N ∧ y₀.mem (f + 1) = n := by subst hy₀; constructor <;> wram_simp
  obtain ⟨y₁, hrun₁, ⟨q_regs, q_og, q_pre, q_head, q_rest⟩, -⟩ := ExecWithin.loop_count (index := gi)
    (limit := nL) (N := N) (body := ptrBody) (PInv y₀ (f + 2) (f + 2 + N) (n + 1) n)
    (fun z hz => by rw [hz.1 nL (by decide) (by decide) (by decide), y₀nL])
    (ptrBody_exec y₀ y₀fb y₀sz y₀nn y₀one (by omega) le_rfl (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ _ => rfl, by rw [y₀gi, y₀og]; simp, fun i hi => by rw [y₀gi] at hi; omega,
      fun i hi => by rw [y₀gi] at hi; omega, fun _ _ _ => rfl⟩
  rw [y₀gi, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  have y₁nL : y₁.regs nL = N := by rw [q_regs nL (by decide) (by decide) (by decide), y₀nL]
  have y₁nn : y₁.regs nn = n := by rw [q_regs nn (by decide) (by decide) (by decide), y₀nn]
  have hf₇ : Fits w (N * n) := hfit.of_le (by
    have := Nat.mul_le_mul_left N (Nat.le_add_right n 1)
    omega)
  wram_exec [y₁nL, y₁nn]
  refine WP.name fun y₂ hy₂ => ?_
  have y₂ix : y₂.regs ix = 0 := by subst hy₂; wram_simp
  have y₂m : y₂.mem = y₁.mem := by subst hy₂; rfl
  have y₂r : ∀ q : Fin 18, q ≠ cnt → q ≠ ix → y₂.regs q = y₁.regs q := by
    intro q h₁ h₂; subst hy₂; wram_simp
  have y₂cnt : y₂.regs cnt = N * n := by subst hy₂; wram_simp [y₁nL, y₁nn]
  -- the regs of `y₂`
  have k : ∀ q : Fin 18, q ≠ cnt → q ≠ ix → q ≠ s → q ≠ og → q ≠ gi → y₂.regs q = y₀.regs q :=
    fun q h₁ h₂ h₃ h₄ h₅ => by rw [y₂r q h₁ h₂, q_regs q h₃ h₄ h₅]
  have k_pL : y₂.regs pL = PL := by
    rw [k pL (by decide) (by decide) (by decide) (by decide) (by decide),
      y₀r pL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpL]
  have k_nn : y₂.regs nn = n := by rw [k nn (by decide) (by decide) (by decide) (by decide) (by decide), y₀nn]
  have k_dd : y₂.regs dd = d + 1 := by
    rw [k dd (by decide) (by decide) (by decide) (by decide) (by decide),
      y₀r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hdd]
  have k_ob : y₂.regs ob = f + 2 + N := by
    rw [k ob (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp
  have k_sz : y₂.regs sz = n + 1 := by rw [k sz (by decide) (by decide) (by decide) (by decide) (by decide), y₀sz]
  have k_one : y₂.regs one = 1 := by
    rw [k one (by decide) (by decide) (by decide) (by decide) (by decide), y₀one]
  have k_two : y₂.regs two = 2 := by
    rw [k two (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp
  have k_res : y₂.regs res = f := by
    rw [k res (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp [hf]
  have k_fr : y₂.regs frontier = f + 2 + N + N * (n + 1) := by
    rw [k frontier (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp [hf]
  -- the sources of the entries
  have y₂mf : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [y₂m, q_rest a (fun h => by omega) (fun i' _ => by omega), y₀m a ha]
  have hsrc : ∀ i < N, ∀ a < n, PL + 2 + i < f ∧ y₂.mem (PL + 2 + i) + 1 + a * (d + 1) < f := by
    intro i hi a ha
    refine ⟨by omega, ?_⟩
    have hv := (hvec ⟨i, by rw [hN]; exact hi⟩).1
    rw [hK] at hv
    have e₁ : y₂.mem (PL + 2 + i) = x.mem (PL + 2 + i) := y₂mf _ (by omega)
    rw [e₁]
    have : (a + 1) * (d + 1) ≤ n * (d + 1) := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    simp only at hv
    omega
  obtain ⟨y, hrun, ⟨c_regs, c_pre, c_rest⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := cnt)
    (N := N * n) (body := cellBody)
    (CInv y₂ (f + 2 + N) n (fun i a => y₂.mem (y₂.mem (PL + 2 + i) + 1 + a * (d + 1))))
    (fun z hz => by rw [hz.1 cnt (by decide) (by decide) (by decide) (by decide) (by decide), y₂cnt])
    (cellBody_exec y₂ k_pL k_nn k_dd k_ob k_sz k_one k_two (by omega) hsrc (hfit.of_le (by omega)))
    (by omega) ⟨fun _ _ _ _ _ _ => rfl, fun i a _ h => by rw [y₂ix] at h; omega, fun _ _ => rfl⟩
  rw [y₂ix, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  -- the result
  have hyfr : y.regs frontier = f + 2 + N + N * (n + 1) := by
    rw [c_regs frontier (by decide) (by decide) (by decide) (by decide) (by decide), k_fr]
  have hyres : y.regs res = f := by rw [c_regs res (by decide) (by decide) (by decide) (by decide) (by decide), k_res]
  have hmlow : ∀ a < f + 2 + N, y.mem a = y₂.mem a := fun a ha =>
    c_rest a fun i' a' _ _ => by omega
  have hmf : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [hmlow a (by omega), y₂mf a ha]
  refine ⟨by unfold time; rw [hN, hn]; omega, ?_, hyres, by omega, by rw [hyfr, hN, hn, hal]; omega, hmf, ?_, ?_,
    ?_⟩
  · rw [hyres, hyfr]
    refine ⟨by simp only [List.length_map]; omega, by rw [hmlow f (by omega), y₂m, q_rest f (fun h => by omega)
      (fun i' _ => by omega), y₀h.1, List.length_map, hN], by rw [hmlow (f + 1) (by omega), y₂m,
      q_rest (f + 1) (fun h => by omega) (fun i' _ => by omega), y₀h.2, hn], fun i => ?_⟩
    have hi : (i : ℕ) < N := by have := i.2; simp only [List.length_map] at this; omega
    obtain ⟨iS, hiS⟩ : ∃ v, (i : ℕ) * (n + 1) = v := ⟨_, rfl⟩
    have hiS' : iS + (n + 1) ≤ N * (n + 1) := by
      rw [← hiS]
      have := Nat.mul_le_mul_right (n + 1) hi
      rw [Nat.succ_mul] at this
      exact this
    have hptr : y.mem (f + 2 + i) = f + 2 + N + iS := by
      rw [hmlow _ (by omega), y₂m, q_pre i hi, hiS]
    rw [hptr]
    have hhead : y.mem (f + 2 + N + iS) = n := by
      rw [c_rest _ (fun i' a' ha' _ => by
          have := head_ne_cell (i := i') (i' := i) (a := a') ha'
          rw [hiS] at this
          omega), y₂m, ← hiS, q_head i hi]
    refine ⟨by rw [hn]; omega, by rw [hhead, hn], fun a => ?_⟩
    have ha : (a : ℕ) < n := by have := a.2; omega
    have hcell := c_pre i a ha (by
      have := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at this
      omega)
    rw [hiS] at hcell
    have e₁ : f + 2 + N + iS + 1 + a = f + 2 + N + (iS + 1 + a) := by omega
    rw [e₁, hcell]
    beta_reduce
    have hi' : (i : ℕ) < L.length := by rw [hN]; exact hi
    have hvi := hvec ⟨i, hi'⟩
    have hb : (a : ℕ) * (d + 1) < FinEnum.card (α × Fin (d + 1)) := by
      rw [hK]
      exact Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos d)
    have hent := hvi.2.2 ⟨a * (d + 1), hb⟩
    beta_reduce at hent
    rw [Function.comp_apply, symm_slice a.2 hb] at hent
    have e₂ : y₂.mem (PL + 2 + i) = x.mem (PL + 2 + i) := y₂mf _ (by omega)
    have e₃ : y₂.mem (x.mem (PL + 2 + i) + 1 + a * (d + 1)) = x.mem (x.mem (PL + 2 + i) + 1 + a * (d + 1)) :=
      y₂mf _ (by
        have hv := hvi.1
        rw [hK] at hv
        have : (a + 1) * (d + 1) ≤ n * (d + 1) := Nat.mul_le_mul_right _ ha
        rw [Nat.succ_mul] at this
        simp only at hv
        omega)
    rw [e₂, e₃, Function.comp_apply, get_map_slice]
    have e₄ : x.mem (PL + 2 + ↑i) + 1 + ↑a * (d + 1) = x.mem (PL + 2 + ↑(⟨i, hi'⟩ : Fin L.length)) + 1 +
        ↑(⟨a * (d + 1), hb⟩ : Fin (FinEnum.card (α × Fin (d + 1)))) := rfl
    rw [e₄]
    exact (hent.mono_mem fun c hc => hmf c hc).mono (by omega)
  · rw [c_regs pL (by decide) (by decide) (by decide) (by decide) (by decide), k_pL]
  · rw [c_regs nn (by decide) (by decide) (by decide) (by decide) (by decide), k_nn, hn]
  · rw [c_regs dd (by decide) (by decide) (by decide) (by decide) (by decide), k_dd]

/-- `SliceW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 18 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α : Type*} [FinEnum α] {d PL f : ℕ} {L : List (α × Fin (d + 1) → ℚ)} (hf : x.regs (g frontier) = f)
    (hpL : x.regs (g pL) = PL) (hnn : x.regs (g nn) = FinEnum.card α) (hdd : x.regs (g dd) = d + 1)
    (hL : FVecListAt w x.mem PL L f) (hfit : Fits w (f + alloc L.length (FinEnum.card α))) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length (FinEnum.card α)) ∧
      FVecListAt w y.mem (y.regs (g res)) (L.map (sliceMap (K := ℚ) (n := α) (0 : Fin (d + 1))))
        (y.regs (g frontier)) ∧ y.regs (g res) = f ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc L.length (FinEnum.card α) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pL) = PL ∧ y.regs (g nn) = FinEnum.card α ∧ y.regs (g dd) = d + 1 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpL hnn hdd hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end SliceW

end ShortestVectorLIP.WordRAM.IqsW
