import SingleExponentialLIP.WordRAM.Linear.HalvingTools6

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 8: `centBasis` and the summands

Two linear-algebra steps of Lemma 16 of the paper (*A balanced subspace with a small orbit*,
Section 5.1; Level F in `Algorithm/HalvingTools.lean` and `Algorithm/BalancedSplitF.lean`), on the
word RAM, refining the Level-F lists exactly (same vectors, same order):

* "compute `B = End_A(T)` by linear equations": `centBasis eqs Tb mats`;
* "intersections with sums of the original-coordinate spaces of Lemma 15": the basis
  `eqsBasis (eqs ++ rowsOf (sumMat FO mats I))` of `T ∩ ⨆_{j ∈ I} E_j`.

No numbered statement of the paper is proved here. No oracle is called (so the hazard of cited
outputs sharing reserved cells does not arise; reserved cells are written before they are read).

## Level F

* `coefRow`: the coefficients of a linear functional on matrices in the standard basis (the rows
  of the system solved by `matKer`); `matKer_eq_eqsBasis`, `map_flat_centBasis`: `centBasis` is
  the kernel basis `eqsBasis` of the coefficient rows of `centEqs`, read back as matrices.
* `outerRow`, `commRow`, `coefRow_eqFun`, `coefRow_commFun`: the rows of `eqFun r t`
  (`r (k / d) · t (k % d)`) and of `commFun n t i` (`[k / d = i] (n t)(k % d) - n i (k / d) ·
  t (k % d)`); `map_coefRow_centEqs`, `getElem?_centRows_outer`, `getElem?_centRows_comm`,
  `length_centRows`: the rows of `centEqs` in their Level-F order.
* `centBits d β = 2 (4 β d + 3 + 2 β)`, `ratBits_outerRow`, `ratBits_commRow`, `ratBits_centRows`:
  entries of `eqs`, `Tb`, `mats` of at most `β` bits give rows of at most `centBits d β` bits.
* `sumMat_bounds`, `length_rowsOf`, `get_append_rowsOf_left`/`_right`, `eqsBasis_append_sumMat`
  (through `sumMat_eq_isoSum` of `WordRAM/Linear/HalvingTools5.lean`).

## Programs

* `OuterRowW` (91 registers; `RatMul`), `CommRowW` (95 registers; `RatMul`, `RatSub`): one row,
  the pointer cells reserved first, every entry above them (`VecAbove`);
  `OuterRowW.time d β ℓ = d² (RatMul.time (2β) (2ℓ) + 24) + 20`,
  `CommRowW.time d β ℓ VB VL = d² (RatMul.time (2β) (2ℓ) + RatSub.time (VB + 2 + 2β)
  (VL + 1 + 2ℓ) + 42) + 20`, `alloc = d² + 1 + d² · (the cells of one entry)`.
* `CentRowsW` (136 registers; `ResVecW`, `OuterRowW`, `CommRowW`): the list
  `(centEqs eqs Tb mats).map coefRow` (`R = |eqs| |Tb| + |mats| |Tb| d` rows), with the values
  `resVec Tb n` computed once per matrix; `time d ne nt nm β = nm (ResVecW.time nt d β β + 18) +
  R (rowTime d β + 2) + 60`.
* `CentBasisW` (145 registers): `CentRowsW`, then `EqsBasisW` (`IsoRowTabW`, `IsoKerW`) at
  `centBits d β`; **`CentBasisW.exec`** gives `IsoMat.MatListAt … (centBasis eqs Tb mats)`.
* `IsoSumMatW` (149 registers, the register file and loop body of `IsoSumBasisW`): the product
  `IsoSum.sumMat L z I` (`IsoSumBasisW` stopped before its kernel call).
* `AppendRowsW` (22 registers; `ArrayCopy`): the list `eqs ++ rowsOf A` (pointer copies);
  `time ne d = 7 ne + d (7 d + 19) + 40`, `alloc ne d = 2 + ne + d + d (d + 1)`.
* `SumEqsBasisW` (160 registers): `IsoSumMatW`, `AppendRowsW`, `EqsBasisW`;
  **`SumEqsBasisW.exec_sumMat`** gives `eqsBasis (eqs ++ rowsOf (sumMat FO mats I))`.

Every routine has `exec` and `exec_rename`, explicit `time` and `alloc`, and a program that does
not depend on instance data.
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF
open scoped Matrix

/-! ### Level F: the coefficient rows of `centEqs` -/

section CentF

variable {d : ℕ}

/-- **The coefficients of a functional on matrices** in the standard basis: the row of the system
solved by `matKer`. -/
def coefRow (φ : Mat d →ₗ[ℚ] ℚ) : Vec (d * d) := fun k => φ ((flatEquiv d).symm (Pi.single k 1))

/-- `kerOfFn` depends only on the rows. -/
theorem kerOfFn_congr {r r' c : ℕ} (h : r = r') {f : Fin r → Fin c → ℚ} {g : Fin r' → Fin c → ℚ}
    (hfg : ∀ i, f i = g (Fin.cast h i)) : kerOfFn r c f = kerOfFn r' c g := by
  subst h
  congr 1
  funext i
  exact hfg i

/-- **`matKer` is the kernel basis of the coefficient rows**, read back as matrices. -/
theorem matKer_eq_eqsBasis (fs : List (Mat d →ₗ[ℚ] ℚ)) :
    matKer fs = (eqsBasis (fs.map coefRow)).map (flatEquiv d).symm := by
  unfold matKer eqsBasis
  congr 1
  refine kerOfFn_congr (List.length_map _).symm fun i => ?_
  funext k
  simp [coefRow]

/-- **The flattened `centBasis`** is the kernel basis of the coefficient rows of `centEqs`. -/
theorem map_flat_centBasis (eqs Tb : List (Vec d)) (mats : List (Mat d)) :
    (centBasis eqs Tb mats).map (flatEquiv d) = eqsBasis ((centEqs eqs Tb mats).map coefRow) := by
  rw [centBasis, matKer_eq_eqsBasis, List.map_map]
  conv_rhs => rw [← List.map_id (eqsBasis _)]
  refine List.map_congr_left fun v _ => ?_
  simp

/-- The entries of the elementary matrix of the coordinate `k`. -/
theorem symm_single_apply (k : Fin (d * d)) (a b : Fin d) :
    (flatEquiv d).symm (Pi.single k 1 : Fin (d * d) → ℚ) a b =
      if a = k.divNat ∧ b = k.modNat then 1 else 0 := by
  show (Pi.single k 1 : Fin (d * d) → ℚ) (finProdFinEquiv (a, b)) = _
  rw [Pi.single_apply]
  by_cases h : a = k.divNat ∧ b = k.modNat
  · rw [ite_eq_left h]
    have : finProdFinEquiv (a, b) = k := by
      rw [← Equiv.eq_symm_apply, finProdFinEquiv_symm_apply, h.1, h.2]
    rw [ite_eq_left this]
  · rw [ite_eq_right h]
    have : finProdFinEquiv (a, b) ≠ k := by
      rw [Ne, ← Equiv.eq_symm_apply, finProdFinEquiv_symm_apply, Prod.mk.injEq]
      exact h
    rw [ite_eq_right this]

/-- **The elementary matrix of the coordinate `k` on a vector.** -/
theorem elem_mulVec (k : Fin (d * d)) (u : Vec d) :
    (flatEquiv d).symm (Pi.single k 1 : Fin (d * d) → ℚ) *ᵥ u =
      fun a => if a = k.divNat then u k.modNat else 0 := by
  funext a
  simp only [Matrix.mulVec, dotProduct, symm_single_apply]
  by_cases ha : a = k.divNat
  · simp [ha]
  · simp [ha]

/-- The row of `eqFun r t`: the flattened outer product of `r` and `t`. -/
def outerRow (r t : Vec d) : Vec (d * d) := fun k => r k.divNat * t k.modNat

/-- The row of `commFun n t i` for the row `a` of `n` at `i` and `v = n t`. -/
def commRow (a t v : Vec d) (i : ℕ) : Vec (d * d) :=
  fun k => (if (k.divNat : ℕ) = i then v k.modNat else 0) - a k.divNat * t k.modNat

/-- **The coefficients of `eqFun r t`.** -/
theorem coefRow_eqFun (r t : Vec d) : coefRow (eqFun r t) = outerRow r t := by
  funext k
  show r ⬝ᵥ ((flatEquiv d).symm (Pi.single k 1) *ᵥ t) = r k.divNat * t k.modNat
  rw [elem_mulVec]
  simp [dotProduct]

/-- **The coefficients of `commFun n t i`.** -/
theorem coefRow_commFun (n : Mat d) (t : Vec d) (i : Fin d) :
    coefRow (commFun n t i) = commRow (fun A => n i A) t (n *ᵥ t) i := by
  funext k
  show (((flatEquiv d).symm (Pi.single k 1) * n - n * (flatEquiv d).symm (Pi.single k 1)) *ᵥ t) i =
    _
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, elem_mulVec, elem_mulVec]
  simp only [commRow, Pi.sub_apply]
  congr 1
  · by_cases h : i = k.divNat
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (Fin.ext e.symm))]
  · simp [Matrix.mulVec, dotProduct]

/-- The rows of the equations `X T ⊆ T`. -/
def outerRows (eqs Tb : List (Vec d)) : List (Vec (d * d)) :=
  eqs.flatMap fun r => Tb.map fun t => outerRow r t

/-- The rows of the equations `[X, n] = 0` on `T`. -/
def commRows (Tb : List (Vec d)) (mats : List (Mat d)) : List (Vec (d * d)) :=
  mats.flatMap fun n => Tb.flatMap fun t =>
    (List.finRange d).map fun (i : Fin d) => commRow (fun A => n i A) t (n *ᵥ t) (i : ℕ)

/-- **The coefficient rows of `centEqs`**, in its order. -/
theorem map_coefRow_centEqs (eqs Tb : List (Vec d)) (mats : List (Mat d)) :
    (centEqs eqs Tb mats).map coefRow = outerRows eqs Tb ++ commRows Tb mats := by
  rw [centEqs, List.map_append]
  congr 1
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun r _ => ?_
    rw [List.map_map]
    exact List.map_congr_left fun t _ => coefRow_eqFun r t
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun n _ => ?_
    rw [List.map_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    rw [List.map_map]
    exact List.map_congr_left fun i _ => coefRow_commFun n t i

/-- The length of a `flatMap` with pieces of a constant length. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) {c : ℕ}
    (hc : ∀ a ∈ l, (g a).length = c) : (l.flatMap g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hc a (by simp),
      ih (fun b hb => hc b (by simp [hb])), List.length_cons]
    ring

/-- **The entries of a `flatMap` with pieces of a constant length.** -/
theorem getElem?_flatMap_const {α β : Type*} (l : List α) (g : α → List β) {c : ℕ}
    (hc : ∀ a ∈ l, (g a).length = c) (hc0 : 0 < c) (ρ : ℕ) :
    (l.flatMap g)[ρ]? = (l[ρ / c]?).bind fun a => (g a)[ρ % c]? := by
  induction l generalizing ρ with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha := hc a (by simp)
    by_cases hρ : ρ < c
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hρ, Nat.mod_eq_of_lt hρ]
      simp
    · have hρ' : c ≤ ρ := by omega
      rw [List.getElem?_append_right (by omega), ha, ih (fun b hb => hc b (by simp [hb])),
        Nat.div_eq_sub_div hc0 hρ', Nat.mod_eq_sub_mod hρ']
      simp

/-- The number of rows `X T ⊆ T`. -/
theorem length_outerRows (eqs Tb : List (Vec d)) :
    (outerRows eqs Tb).length = eqs.length * Tb.length :=
  length_flatMap_const _ _ fun _ _ => List.length_map _

/-- The number of rows `[X, n] = 0`. -/
theorem length_commRows (Tb : List (Vec d)) (mats : List (Mat d)) :
    (commRows Tb mats).length = mats.length * (Tb.length * d) :=
  length_flatMap_const _ _ fun _ _ =>
    (length_flatMap_const _ _ fun _ _ => by rw [List.length_map, List.length_finRange])

/-- **The number of coefficient rows.** -/
theorem length_centRows (eqs Tb : List (Vec d)) (mats : List (Mat d)) :
    ((centEqs eqs Tb mats).map coefRow).length =
      eqs.length * Tb.length + mats.length * (Tb.length * d) := by
  rw [map_coefRow_centEqs, List.length_append, length_outerRows, length_commRows]

/-- **The row `ρ < |eqs| |Tb|`**: the outer product of `eqs[ρ / |Tb|]` and `Tb[ρ % |Tb|]`. -/
theorem getElem?_centRows_outer (eqs Tb : List (Vec d)) (mats : List (Mat d)) {ρ : ℕ}
    (hρ : ρ < eqs.length * Tb.length) (ha : ρ / Tb.length < eqs.length)
    (hj : ρ % Tb.length < Tb.length) :
    ((centEqs eqs Tb mats).map coefRow)[ρ]? =
      some (outerRow eqs[ρ / Tb.length] Tb[ρ % Tb.length]) := by
  have hnt : 0 < Tb.length := by
    rcases Nat.eq_zero_or_pos Tb.length with h | h
    · rw [h, Nat.mul_zero] at hρ; omega
    · exact h
  rw [map_coefRow_centEqs, List.getElem?_append_left (by rw [length_outerRows]; exact hρ),
    outerRows, getElem?_flatMap_const _ _ (fun _ _ => List.length_map _) hnt,
    List.getElem?_eq_getElem ha]
  simp [List.getElem?_eq_getElem hj]

/-- **The row `|eqs| |Tb| + ρ'`** for `ρ' = b (|Tb| d) + j d + i`: the commutator row of
`mats[b]`, `Tb[j]` and `i`. -/
theorem getElem?_centRows_comm (eqs Tb : List (Vec d)) (mats : List (Mat d)) {ρ' : ℕ}
    (hb : ρ' / (Tb.length * d) < mats.length)
    (hj : ρ' % (Tb.length * d) / d < Tb.length) (hi : ρ' % (Tb.length * d) % d < d) :
    ((centEqs eqs Tb mats).map coefRow)[eqs.length * Tb.length + ρ']? =
      some (commRow (fun A => mats[ρ' / (Tb.length * d)] ⟨ρ' % (Tb.length * d) % d, hi⟩ A)
        Tb[ρ' % (Tb.length * d) / d]
        (mats[ρ' / (Tb.length * d)] *ᵥ Tb[ρ' % (Tb.length * d) / d])
        (ρ' % (Tb.length * d) % d)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hi
  have hntd : 0 < Tb.length * d := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hj) hd0
  rw [map_coefRow_centEqs, List.getElem?_append_right (by rw [length_outerRows]; omega),
    length_outerRows, Nat.add_sub_cancel_left, commRows,
    getElem?_flatMap_const _ _ (fun _ _ => length_flatMap_const _ _ fun _ _ => by
      rw [List.length_map, List.length_finRange]) hntd, List.getElem?_eq_getElem hb]
  simp only [Option.bind_some]
  rw [getElem?_flatMap_const _ _ (fun _ _ => by rw [List.length_map, List.length_finRange]) hd0,
    List.getElem?_eq_getElem hj]
  simp only [Option.bind_some]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi),
    Option.map_some, List.getElem_finRange]
  rfl

/-- The bit bound of the coefficient rows, for entries of at most `β` bits. -/
def centBits (d β : ℕ) : ℕ := 2 * (4 * β * d + 3 + 2 * β)

/-- **Heights of the rows `X T ⊆ T`.** -/
theorem ratBits_outerRow {w : ℕ} (hw : 2 ≤ w) {r t : Vec d} {β : ℕ}
    (hr : ∀ j, ratBits (r j) ≤ β) (ht : ∀ j, ratBits (t j) ≤ β) (k : Fin (d * d)) :
    ratBits (outerRow r t k) ≤ centBits d β := by
  have h := (sizes_rat_mul hw (r k.divNat) (t k.modNat)).1
  have h₁ := hr k.divNat
  have h₂ := ht k.modNat
  unfold outerRow centBits
  omega

/-- `ratBits 0 = 2`. -/
theorem ratBits_zero : ratBits (0 : ℚ) = 2 := by simp [ratBits]

/-- **Heights of the rows `[X, n] = 0`**, for `v = n t` with entries of at most `4 β d + 3` bits
(`sizes_mulVec`). -/
theorem ratBits_commRow {w : ℕ} (hw : 2 ≤ w) {a t v : Vec d} {β : ℕ}
    (ha : ∀ j, ratBits (a j) ≤ β) (ht : ∀ j, ratBits (t j) ≤ β)
    (hv : ∀ j, ratBits (v j) ≤ 4 * β * d + 3) (i : ℕ) (k : Fin (d * d)) :
    ratBits (commRow a t v i k) ≤ centBits d β := by
  have hm := (sizes_rat_mul hw (a k.divNat) (t k.modNat)).1
  have h₁ := ha k.divNat
  have h₂ := ht k.modNat
  have hval : ratBits (if (k.divNat : ℕ) = i then v k.modNat else 0) ≤ 4 * β * d + 3 := by
    split_ifs
    · exact hv _
    · rw [ratBits_zero]; omega
  have hs := (ShellW.sizes_rat_sub hw (if (k.divNat : ℕ) = i then v k.modNat else 0)
    (a k.divNat * t k.modNat)).1
  unfold commRow centBits
  omega

end CentF

/-! ### Rows with entries above the row -/

/-- The entries `k < K` of a row `v` at `f` (`N` entries): the pointer cell `f + 1 + k` points at
or above `f + N + 1` to a rational `v k` whose two pointers lie above it. -/
def RowEntries (w : ℕ) {N : ℕ} (v : Fin N → ℚ) (f K F : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ k : Fin N, (k : ℕ) < K → f + N + 1 ≤ m (f + 1 + k) ∧
    m (f + 1 + k) + 2 ≤ m (m (f + 1 + k)) ∧ m (f + 1 + k) + 2 ≤ m (m (f + 1 + k) + 1) ∧
    RatAt w m (m (f + 1 + k)) (v k) F

/-- **One more entry.** After an entry `q = v K` written at `F` (pointers above `F + 2`) by a
routine leaving memory below `F` unchanged, and its address stored in the pointer cell
`f + 1 + K`, the entries `k < K + 1` are in place. -/
theorem RowEntries.succ {w : ℕ} {N : ℕ} {v : Fin N → ℚ} {f K F F' : ℕ} {m m₁ : ℕ → ℕ}
    (h : RowEntries w v f K F m) (hK : K < N) (hF : f + N + 1 ≤ F) (hFF : F ≤ F')
    (hm : ∀ a < F, m₁ a = m a) (hq : RatAt w m₁ F (v ⟨K, hK⟩) F')
    (hp : F + 2 ≤ m₁ F) (hp' : F + 2 ≤ m₁ (F + 1)) :
    RowEntries w v f (K + 1) F' (Function.update m₁ (f + 1 + K) F) := by
  intro k hk
  by_cases hkK : (k : ℕ) = K
  · have hk' : k = ⟨K, hK⟩ := Fin.ext hkK
    subst hk'
    simp only [Function.update_self]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ⟨hF, hp, hp', RatVec.ratAt_update_of_lt hq (by omega) (by omega) (by omega)⟩
  · have hk' : (k : ℕ) < K := by omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k hk'
    have hP := h₄.1
    have hne : f + 1 + (k : ℕ) ≠ f + 1 + K := by omega
    have r₀ : m₁ (f + 1 + k) = m (f + 1 + k) := hm _ (by omega)
    have r₁ : m₁ (m (f + 1 + k)) = m (m (f + 1 + k)) := hm _ (by omega)
    have r₂ : m₁ (m (f + 1 + k) + 1) = m (m (f + 1 + k) + 1) := hm _ (by omega)
    rw [Function.update_of_ne hne, r₀, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), r₁, r₂]
    refine ⟨h₁, h₂, h₃, ?_⟩
    exact RatVec.ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm a ha).mono hFF)
      (by omega) (by omega) (by omega)

/-- **Frame for rows.** Entries below `F` survive a routine leaving memory below `F` unchanged. -/
theorem RowEntries.mono {w : ℕ} {N : ℕ} {v : Fin N → ℚ} {f K F F' : ℕ} {m m' : ℕ → ℕ}
    (h : RowEntries w v f K F m) (hm : ∀ a < F, m' a = m a) (hF : F ≤ F') :
    RowEntries w v f K F' m' := by
  intro k hk
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h k hk
  have hP := h₄.1
  have hk' := k.2
  rw [hm _ (by omega), hm _ (by omega), hm _ (by omega)]
  exact ⟨h₁, h₂, h₃, (h₄.mono_mem fun a ha => hm a ha).mono hF⟩

/-- **A complete row** is a vector above its address. -/
theorem RowEntries.vecAbove {w : ℕ} {N : ℕ} {v : Fin N → ℚ} {f F : ℕ} {m : ℕ → ℕ}
    (h : RowEntries w v f N F m) (hlen : m f = N) (hF : f + N < F) :
    VecAbove w m f v f F :=
  ⟨le_rfl, ⟨hF, hlen, fun k => (h k k.2).2.2.2⟩, fun k =>
    ⟨by have := (h k k.2).1; omega, by have := (h k k.2).2.1; omega,
      by have := (h k k.2).2.2.1; omega⟩⟩

/-- The index `(k / d, k % d)` of the entry `k < d d`. -/
theorem div_mod_lt {d k : ℕ} (hk : k < d * d) : 0 < d ∧ k / d < d ∧ k % d < d := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hk
    · exact h
  exact ⟨hd, (Nat.div_lt_iff_lt_mul hd).2 hk, Nat.mod_lt _ hd⟩

/-- The entry `k` of `outerRow`. -/
theorem outerRow_apply {d : ℕ} (r t : Vec d) {k : ℕ} (hk : k < d * d) (hA : k / d < d)
    (hB : k % d < d) : outerRow r t ⟨k, hk⟩ = r ⟨k / d, hA⟩ * t ⟨k % d, hB⟩ := by
  unfold outerRow
  congr 2

/-- The entry `k` of `commRow`. -/
theorem commRow_apply {d : ℕ} (a t v : Vec d) (i : ℕ) {k : ℕ} (hk : k < d * d) (hA : k / d < d)
    (hB : k % d < d) : commRow a t v i ⟨k, hk⟩ =
      (if k / d = i then v ⟨k % d, hB⟩ else 0) - a ⟨k / d, hA⟩ * t ⟨k % d, hB⟩ := by
  have e₁ : (⟨k, hk⟩ : Fin (d * d)).divNat = ⟨k / d, hA⟩ := Fin.ext (by rw [Fin.coe_divNat])
  have e₂ : (⟨k, hk⟩ : Fin (d * d)).modNat = ⟨k % d, hB⟩ := Fin.ext (by rw [Fin.coe_modNat])
  unfold commRow
  rw [e₁, e₂]

/-! ### The rows `X T ⊆ T` -/

namespace OuterRowW

open RatVec

/-- `RatMul.pa` in the bank. -/
abbrev mPa : Fin 91 := 57
/-- `RatMul.pb` in the bank. -/
abbrev mPb : Fin 91 := 58
/-- `RatMul.beta` in the bank. -/
abbrev mBeta : Fin 91 := 59
/-- `RatMul.half` in the bank. -/
abbrev mHalf : Fin 91 := 60
/-- `RatMul.frontier` in the bank. -/
abbrev mFr : Fin 91 := 61
/-- `RatMul.res` in the bank. -/
abbrev mRes : Fin 91 := 62
/-- The entries of `r` (`PtrsAt`; preserved). -/
abbrev pr : Fin 91 := 77
/-- The entries of `t` (`PtrsAt`; preserved). -/
abbrev pt : Fin 91 := 78
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 91 := 79
/-- The radix (preserved). -/
abbrev beta : Fin 91 := 80
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 91 := 81
/-- The frontier. -/
abbrev frontier : Fin 91 := 82
/-- The result: the address of the row, the initial frontier. -/
abbrev res : Fin 91 := 83
/-- Constant one. -/
abbrev one : Fin 91 := 84
/-- The length `d d` of the row. -/
abbrev len : Fin 91 := 85
/-- The entry index `k`. -/
abbrev kk : Fin 91 := 86
/-- `k / d`. -/
abbrev aa : Fin 91 := 87
/-- `k % d`. -/
abbrev bb : Fin 91 := 88
/-- Scratch. -/
abbrev tm : Fin 91 := 89
/-- The pointer cell of the entry. -/
abbrev out : Fin 91 := 90

/-- Entry `k`: `r (k / d) · t (k % d)` (`RatMul`), its address into the pointer cell `k`. -/
def body : Code .standard 91 := ram[
  aa ← kk / dd; bb ← kk % dd;
  tm ← pr + one; tm ← tm + aa; tm ← *tm; mPa ← tm;
  tm ← pt + one; tm ← tm + bb; tm ← *tm; mPb ← tm;
  mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  tm ← mRes; out ← res + one; out ← out + kk; *out ← tm; frontier ← mFr;
  kk ← kk + one ]

/-- **The row `outerRow r t`** (the coefficients of `eqFun r t`): the length cell and the `d²`
pointer cells at the frontier, then the entries above them. -/
def program : Code .standard 91 := ram[
  one ← #1; len ← dd * dd; res ← frontier; *res ← len; tm ← len + one; frontier ← frontier + tm;
  kk ← #0;
  while kk < len do [ ⟪body⟫ ] ]

/-- The instruction bound of one entry, for entries of at most `β` bits and `ℓ` digits. -/
def entryTime (β ℓ : ℕ) : ℕ := RatMul.time (2 * β) (2 * ℓ) + 22

/-- The cells of one entry. -/
def entryAlloc (β ℓ : ℕ) : ℕ := RatMul.alloc (2 * β) (2 * ℓ)

/-- The instruction bound. -/
def time (d β ℓ : ℕ) : ℕ := d * d * (entryTime β ℓ + 2) + 20

/-- The cells allocated: the row and its entries. -/
def alloc (d β ℓ : ℕ) : ℕ := d * d + 1 + d * d * entryAlloc β ℓ

/-- The invariant of the loop after `K` entries. -/
def Inv (w : ℕ) (x : Data 91) {d : ℕ} (r t : Vec d) (f E K : ℕ) (y : Data 91) : Prop :=
  y.regs pr = x.regs pr ∧ y.regs pt = x.regs pt ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = d * d ∧
    f + d * d + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + d * d + 1 + K * E ∧
    y.mem f = d * d ∧ RowEntries w (outerRow r t) f K (y.regs frontier) y.mem ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 2000000 in
/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 91) {d : ℕ} {r t : Vec d} {f β ℓ : ℕ}
    (hr : PtrsAt w x.mem (x.regs pr) r f) (ht : PtrsAt w x.mem (x.regs pt) t f)
    (hrb : ∀ j, ratBits (r j) ≤ β) (hrd : ∀ j, ratDigits w (r j) ≤ ℓ)
    (htb : ∀ j, ratBits (t j) ≤ β) (htd : ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc d β ℓ)) (y : Data 91)
    (hy : Inv w x r t f (entryAlloc β ℓ) (y.regs kk) y) (hlt : y.regs kk < d * d) :
    ∃ z, ExecWithin w body y z (entryTime β ℓ) ∧
      Inv w x r t f (entryAlloc β ℓ) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨K, hK⟩ : ∃ K, y.regs kk = K := ⟨_, rfl⟩
  rw [hK] at hy hlt ⊢
  obtain ⟨g_pr, g_pt, g_dd, g_beta, g_half, g_res, g_one, g_len, hF0, hF, hk, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pR, hpR⟩ : ∃ p, x.regs pr = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpR] at hr g_pr
  rw [hpT] at ht g_pt
  obtain ⟨hd, hA, hB⟩ := div_mod_lt hlt
  have hrow := (hr.mono_mem hmem).mono (show f ≤ F by omega)
  have hcol := (ht.mono_mem hmem).mono (show f ≤ F by omega)
  have hRA := hrow.2 ⟨K / d, hA⟩
  have hRB := hcol.2 ⟨K % d, hB⟩
  simp only at hRA hRB
  obtain ⟨PA, hPA⟩ : ∃ p, y.mem (pR + 1 + K / d) = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y.mem (pT + 1 + K % d) = p := ⟨_, rfl⟩
  rw [hPA] at hRA
  rw [hPB] at hRB
  have hal : alloc d β ℓ = d * d + 1 + d * d * entryAlloc β ℓ := rfl
  have hKA : (K + 1) * entryAlloc β ℓ ≤ d * d * entryAlloc β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (K + 1) * entryAlloc β ℓ = K * entryAlloc β ℓ + entryAlloc β ℓ := Nat.succ_mul _ _
  have hpr := hr.1
  have hpt := ht.1
  have hb₁ := hrb ⟨K / d, hA⟩
  have hb₂ := htb ⟨K % d, hB⟩
  have hd₁ := hrd ⟨K / d, hA⟩
  have hd₂ := htd ⟨K % d, hB⟩
  have htm := ratMul_time_mono (n' := 2 * β) (l' := 2 * ℓ)
    (show ratBits (r ⟨K / d, hA⟩) + ratBits (t ⟨K % d, hB⟩) ≤ 2 * β by omega)
    (show ratDigits w (r ⟨K / d, hA⟩) + ratDigits w (t ⟨K % d, hB⟩) ≤ 2 * ℓ by omega)
  have ham := ratMul_alloc_mono (n' := 2 * β) (l' := 2 * ℓ)
    (show ratBits (r ⟨K / d, hA⟩) + ratBits (t ⟨K % d, hB⟩) ≤ 2 * β by omega)
    (show ratDigits w (r ⟨K / d, hA⟩) + ratDigits w (t ⟨K % d, hB⟩) ≤ 2 * ℓ by omega)
  have hea : entryAlloc β ℓ = RatMul.alloc (2 * β) (2 * ℓ) := rfl
  have f1 : Fits w (pR + 1 + K / d) := hfit.of_le (by omega)
  have f2 : Fits w (pT + 1 + K % d) := hfit.of_le (by omega)
  have f3 : Fits w (pR + 1) := hfit.of_le (by omega)
  have f4 : Fits w (pT + 1) := hfit.of_le (by omega)
  have f5 : Fits w (K / d) := hfit.of_le (by omega)
  have f6 : Fits w (K % d) := hfit.of_le (by omega)
  rw [show entryTime β ℓ = RatMul.time (2 * β) (2 * ℓ) + 22 from rfl]
  unfold body
  wram_exec [hK, g_dd, g_pr, g_one, hPA, g_pt, hPB, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs mPa = PA := by subst hx₁; wram_simp
  have e₂ : x₁.regs mPb = PB := by subst hx₁; wram_simp
  have e₃ : x₁.regs mBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs mFr = F := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 91, 77 ≤ q.val → q ≠ aa → q ≠ bb → q ≠ tm → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 91) (by norm_num)))
    (q₁ := r ⟨K / d, hA⟩) (q₂ := t ⟨K % d, hB⟩) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs mPa) _ F; rw [e₁, em₁]; exact hRA)
    (by show RatAt w x₁.mem (x₁.regs mPb) _ F; rw [e₂, em₁]; exact hRB)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFr = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (outerRow r t ⟨K, hlt⟩) F₁ := by
    rw [outerRow_apply r t hlt hA hB]; exact hF₁ ▸ hR₁
  have hhi₁₀ : F₁ ≤ F + RatMul.alloc (ratBits (r ⟨K / d, hA⟩) + ratBits (t ⟨K % d, hB⟩))
      (ratDigits w (r ⟨K / d, hA⟩) + ratDigits w (t ⟨K % d, hB⟩)) := hF₁ ▸ hhi₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (2 * β) (2 * ℓ) := by omega
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ q : Fin 91, 77 ≤ q.val → q ≠ aa → q ≠ bb → q ≠ tm → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁ h₂ h₃]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide) (by decide) (by decide), g_res]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide) (by decide) (by decide), g_one]
  have y₁kk : y₁.regs kk = K := by rw [k₁ kk (by decide) (by decide) (by decide) (by decide), hK]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (f + 1 + K) := hfit.of_le (by omega)
  have hfo' : Fits w (f + 1) := hfit.of_le (by omega)
  have hfc : Fits w (K + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁res, y₁one, y₁kk, hF₁]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₁ pr (by decide) (by decide) (by decide) (by decide), g_pr, hpR]
  · wram_simp; rw [k₁ pt (by decide) (by decide) (by decide) (by decide), g_pt, hpT]
  · wram_simp; rw [k₁ dd (by decide) (by decide) (by decide) (by decide), g_dd]
  · wram_simp; rw [k₁ beta (by decide) (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide) (by decide) (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; rw [k₁ len (by decide) (by decide) (by decide) (by decide), g_len]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk]
  · wram_simp
    exact hent.succ hlt hF0 (by omega) hm₁ hR₁' hp₁ hq₁
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]


set_option maxHeartbeats 2000000 in
/-- **The row `outerRow r t` on the word RAM** (the coefficients of `eqFun r t`, `coefRow_eqFun`).
For `w ≥ 2`, vectors `r`, `t` of length `d` at `pr`, `pt` (`PtrsAt`) below the frontier `f`, `d` in
`dd`, the radix in `beta`, `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and
`f + alloc d β ℓ` fitting a word, the program writes `outerRow r t` at `f` (`VecAbove`: the length
cell, the pointer cells, and the entries at or above `f + d² + 1`, each with its two pointers above
it), leaves `f` in `res` and advances the frontier past it, within `time d β ℓ` instructions.
Memory below `f` and the registers `beta`, `half`, `pr`, `pt`, `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 91) {d : ℕ} {r t : Vec d} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hr : PtrsAt w x.mem (x.regs pr) r f) (ht : PtrsAt w x.mem (x.regs pt) t f)
    (hrb : ∀ j, ratBits (r j) ≤ β) (hrd : ∀ j, ratDigits w (r j) ≤ ℓ)
    (htb : ∀ j, ratBits (t j) ≤ β) (htd : ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc d β ℓ)) :
    ∃ y, ExecWithin w program x y (time d β ℓ) ∧ y.regs res = f ∧
      VecAbove w y.mem f (outerRow r t) f (y.regs frontier) ∧
      f + d * d + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pr = x.regs pr ∧ y.regs pt = x.regs pt ∧ y.regs dd = d := by
  have hal : alloc d β ℓ = d * d + 1 + d * d * entryAlloc β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfk : Fits w (f + (d * d + 1)) := hfit.of_le (by omega)
  have hk1 : Fits w (d * d + 1) := hfit.of_le (by omega)
  have hk0 : Fits w (d * d) := hfit.of_le (by omega)
  unfold program
  wram_exec [hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀k : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x r t f (entryAlloc β ℓ) (x₀.regs kk) x₀ := by
    rw [hx₀k]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hdd],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp [hf], by subst hx₀; wram_simp, by subst hx₀; wram_simp [hdd],
      by subst hx₀; wram_simp [hf]; omega, by subst hx₀; wram_simp [hf]; omega,
      by subst hx₀; wram_simp [hf, hdd], fun k hk => absurd hk (Nat.not_lt_zero _),
      fun a ha => ?_⟩
    have hne : a ≠ f := by omega
    subst hx₀; wram_simp [hf, hne]
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (N := d * d) (body := body) (T := entryTime β ℓ)
    (Inv w x r t f (entryAlloc β ℓ)) (fun y hy => hy.2.2.2.2.2.2.2.1)
    (fun y hy hlt => body_step hw x hr ht hrb hrd htb htd hfit y hy hlt)
    (by rw [hx₀k]; exact Nat.zero_le _) hx₀P
  rw [hx₀k, Nat.sub_zero] at hrun
  obtain ⟨g_pr, g_pt, g_dd, g_beta, g_half, g_res, -, -, hF0, hF, hk, hent, hmem⟩ := hPy
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_res, hent.vecAbove hk (by omega), hF0,
    by omega, hmem, g_beta, g_half, g_pr, g_pt, g_dd⟩

/-- **The row `outerRow r t` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 91 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d : ℕ} {r t : Vec d} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hr : PtrsAt w x.mem (x.regs (g pr)) r f) (ht : PtrsAt w x.mem (x.regs (g pt)) t f)
    (hrb : ∀ j, ratBits (r j) ≤ β) (hrd : ∀ j, ratDigits w (r j) ≤ ℓ)
    (htb : ∀ j, ratBits (t j) ≤ β) (htd : ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d β ℓ) ∧ y.regs (g res) = f ∧
      VecAbove w y.mem f (outerRow r t) f (y.regs (g frontier)) ∧
      f + d * d + 1 ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pr) = x.regs (g pr) ∧ y.regs (g pt) = x.regs (g pt) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hr ht hrb hrd htb htd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end OuterRowW

/-- `ratDigits w 0 = 1`. -/
theorem ratDigits_zero {w : ℕ} (hw : 2 ≤ w) : ratDigits w (0 : ℚ) = 1 := by
  unfold ratDigits
  rw [Rat.num_zero, Int.natAbs_zero, Rat.den_zero, digitLen_zero, NatAddBit.digitLen_one hw]

/-! ### The rows `[X, n] = 0` on `T` -/

namespace CommRowW

open RatVec

/-- `RatArith.pa` in the bank. -/
abbrev mPa : Fin 95 := 57
/-- `RatArith.pb` in the bank. -/
abbrev mPb : Fin 95 := 58
/-- `RatArith.beta` in the bank. -/
abbrev mBeta : Fin 95 := 59
/-- `RatArith.half` in the bank. -/
abbrev mHalf : Fin 95 := 60
/-- `RatArith.frontier` in the bank. -/
abbrev mFr : Fin 95 := 61
/-- `RatArith.res` in the bank. -/
abbrev mRes : Fin 95 := 62
/-- The entries of `a` (the row `i` of `n`; `PtrsAt`; preserved). -/
abbrev pa : Fin 95 := 77
/-- The entries of `t` (`PtrsAt`; preserved). -/
abbrev pt : Fin 95 := 78
/-- The entries of `v = n t` (`PtrsAt`; preserved). -/
abbrev pv : Fin 95 := 79
/-- A rational `0` (`RatAt`; preserved). -/
abbrev pz : Fin 95 := 80
/-- The row index `i` (preserved). -/
abbrev ii : Fin 95 := 81
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 95 := 82
/-- The radix (preserved). -/
abbrev beta : Fin 95 := 83
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 95 := 84
/-- The frontier. -/
abbrev frontier : Fin 95 := 85
/-- The result: the address of the row, the initial frontier. -/
abbrev res : Fin 95 := 86
/-- Constant one. -/
abbrev one : Fin 95 := 87
/-- The length `d d` of the row. -/
abbrev len : Fin 95 := 88
/-- The entry index `k`. -/
abbrev kk : Fin 95 := 89
/-- `k / d`. -/
abbrev aa : Fin 95 := 90
/-- `k % d`. -/
abbrev bb : Fin 95 := 91
/-- Scratch. -/
abbrev tm : Fin 95 := 92
/-- The product `a (k / d) · t (k % d)`. -/
abbrev u : Fin 95 := 93
/-- The pointer cell of the entry. -/
abbrev out : Fin 95 := 94

/-- The first operand of the difference: `v (k % d)` if `k / d = i`, else `0`. -/
def sel : Code .standard 95 := ram[
  if aa = ii then [ tm ← pv + one; tm ← tm + bb; tm ← *tm ] else [ tm ← pz ] ]

/-- Entry `k`: `[k / d = i] v (k % d) - a (k / d) · t (k % d)` (`RatMul`, then `RatSub`), its
address into the pointer cell `k`. -/
def body : Code .standard 95 := ram[
  aa ← kk / dd; bb ← kk % dd;
  tm ← pa + one; tm ← tm + aa; tm ← *tm; mPa ← tm;
  tm ← pt + one; tm ← tm + bb; tm ← *tm; mPb ← tm;
  mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  u ← mRes; frontier ← mFr;
  ⟪sel⟫;
  mPa ← tm; mPb ← u; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪RatSub.program.rename (natBank (by norm_num))⟫;
  tm ← mRes; out ← res + one; out ← out + kk; *out ← tm; frontier ← mFr;
  kk ← kk + one ]

/-- **The row `commRow a t v i`** (the coefficients of `commFun n t i` for `a` the row `i` of `n`
and `v = n t`, `coefRow_commFun`): the length cell and the `d²` pointer cells at the frontier, then
the entries above them. -/
def program : Code .standard 95 := ram[
  one ← #1; len ← dd * dd; res ← frontier; *res ← len; tm ← len + one; frontier ← frontier + tm;
  kk ← #0;
  while kk < len do [ ⟪body⟫ ] ]

/-- The instruction bound of one entry, for entries of `a`, `t` of at most `β` bits and `ℓ` digits
and of `v` of at most `VB` bits and `VL` digits. -/
def entryTime (β ℓ VB VL : ℕ) : ℕ :=
  RatMul.time (2 * β) (2 * ℓ) + RatSub.time (VB + 2 + 2 * β) (VL + 1 + 2 * ℓ) + 40

/-- The cells of one entry. -/
def entryAlloc (β ℓ VB VL : ℕ) : ℕ :=
  RatMul.alloc (2 * β) (2 * ℓ) + RatSub.alloc (VB + 2 + 2 * β) (VL + 1 + 2 * ℓ)

/-- The instruction bound. -/
def time (d β ℓ VB VL : ℕ) : ℕ := d * d * (entryTime β ℓ VB VL + 2) + 20

/-- The cells allocated: the row and its entries. -/
def alloc (d β ℓ VB VL : ℕ) : ℕ := d * d + 1 + d * d * entryAlloc β ℓ VB VL

/-- **The selection.** -/
theorem sel_exec {w : ℕ} (y : Data 95) {d : ℕ} {v : Vec d} {F B : ℕ} (hB : B < d)
    (hone : y.regs one = 1) (hbb : y.regs bb = B) (hpv : PtrsAt w y.mem (y.regs pv) v F)
    (hpz : RatAt w y.mem (y.regs pz) 0 F) (hfit : Fits w F) :
    ∃ z, ExecWithin w sel y z 5 ∧ z.mem = y.mem ∧ (∀ q, q ≠ tm → z.regs q = y.regs q) ∧
      RatAt w y.mem (z.regs tm) (if y.regs aa = y.regs ii then v ⟨B, hB⟩ else 0) F := by
  obtain ⟨PV, hPV⟩ : ∃ p, y.regs pv = p := ⟨_, rfl⟩
  rw [hPV] at hpv
  have hpvf := hpv.1
  have f1 : Fits w (PV + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PV + 1 + B) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold sel
  by_cases h : y.regs aa = y.regs ii
  · wram_exec [h, hPV, hbb, hone]
    refine ⟨by wram_simp, fun q hq => by wram_simp [hq], ?_⟩
    rw [ite_eq_left h]
    wram_simp
    exact hpv.2 ⟨B, hB⟩
  · wram_exec [h]
    refine ⟨by wram_simp, fun q hq => by wram_simp [hq], ?_⟩
    rw [ite_eq_right h]
    wram_simp
    exact hpz

/-- The invariant of the loop after `K` entries. -/
def Inv (w : ℕ) (x : Data 95) {d : ℕ} (a t v : Vec d) (i f E K : ℕ) (y : Data 95) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pt = x.regs pt ∧ y.regs pv = x.regs pv ∧
    y.regs pz = x.regs pz ∧ y.regs ii = i ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = d * d ∧
    f + d * d + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + d * d + 1 + K * E ∧
    y.mem f = d * d ∧ RowEntries w (commRow a t v i) f K (y.regs frontier) y.mem ∧
    (∀ c < f, y.mem c = x.mem c)

set_option maxHeartbeats 4000000 in
/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 95) {d : ℕ} {a t v : Vec d}
    {i f β ℓ VB VL : ℕ}
    (ha : PtrsAt w x.mem (x.regs pa) a f) (ht : PtrsAt w x.mem (x.regs pt) t f)
    (hv : PtrsAt w x.mem (x.regs pv) v f) (hz : RatAt w x.mem (x.regs pz) 0 f)
    (hab : ∀ j, ratBits (a j) ≤ β) (had : ∀ j, ratDigits w (a j) ≤ ℓ)
    (htb : ∀ j, ratBits (t j) ≤ β) (htd : ∀ j, ratDigits w (t j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ VB) (hvd : ∀ j, ratDigits w (v j) ≤ VL)
    (hfit : Fits w (f + alloc d β ℓ VB VL)) (y : Data 95)
    (hy : Inv w x a t v i f (entryAlloc β ℓ VB VL) (y.regs kk) y) (hlt : y.regs kk < d * d) :
    ∃ z, ExecWithin w body y z (entryTime β ℓ VB VL) ∧
      Inv w x a t v i f (entryAlloc β ℓ VB VL) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨K, hK⟩ : ∃ K, y.regs kk = K := ⟨_, rfl⟩
  rw [hK] at hy hlt ⊢
  obtain ⟨g_pa, g_pt, g_pv, g_pz, g_ii, g_dd, g_beta, g_half, g_res, g_one, g_len, hF0, hF, hk,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hpA] at ha g_pa
  rw [hpT] at ht g_pt
  obtain ⟨hd, hA, hB⟩ := div_mod_lt hlt
  have hrow := (ha.mono_mem hmem).mono (show f ≤ F by omega)
  have hcol := (ht.mono_mem hmem).mono (show f ≤ F by omega)
  have hRA := hrow.2 ⟨K / d, hA⟩
  have hRB := hcol.2 ⟨K % d, hB⟩
  simp only at hRA hRB
  obtain ⟨PA, hPA⟩ : ∃ p, y.mem (pA + 1 + K / d) = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y.mem (pT + 1 + K % d) = p := ⟨_, rfl⟩
  rw [hPA] at hRA
  rw [hPB] at hRB
  have hal : alloc d β ℓ VB VL = d * d + 1 + d * d * entryAlloc β ℓ VB VL := rfl
  have hKA : (K + 1) * entryAlloc β ℓ VB VL ≤ d * d * entryAlloc β ℓ VB VL :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (K + 1) * entryAlloc β ℓ VB VL = K * entryAlloc β ℓ VB VL +
      entryAlloc β ℓ VB VL := Nat.succ_mul _ _
  have hea : entryAlloc β ℓ VB VL = RatMul.alloc (2 * β) (2 * ℓ) +
      RatSub.alloc (VB + 2 + 2 * β) (VL + 1 + 2 * ℓ) := rfl
  have hpa := ha.1
  have hpt := ht.1
  have hb₁ := hab ⟨K / d, hA⟩
  have hb₂ := htb ⟨K % d, hB⟩
  have hd₁ := had ⟨K / d, hA⟩
  have hd₂ := htd ⟨K % d, hB⟩
  have htm := ratMul_time_mono (n' := 2 * β) (l' := 2 * ℓ)
    (show ratBits (a ⟨K / d, hA⟩) + ratBits (t ⟨K % d, hB⟩) ≤ 2 * β by omega)
    (show ratDigits w (a ⟨K / d, hA⟩) + ratDigits w (t ⟨K % d, hB⟩) ≤ 2 * ℓ by omega)
  have ham := ratMul_alloc_mono (n' := 2 * β) (l' := 2 * ℓ)
    (show ratBits (a ⟨K / d, hA⟩) + ratBits (t ⟨K % d, hB⟩) ≤ 2 * β by omega)
    (show ratDigits w (a ⟨K / d, hA⟩) + ratDigits w (t ⟨K % d, hB⟩) ≤ 2 * ℓ by omega)
  have f1 : Fits w (pA + 1 + K / d) := hfit.of_le (by omega)
  have f2 : Fits w (pT + 1 + K % d) := hfit.of_le (by omega)
  have f3 : Fits w (pA + 1) := hfit.of_le (by omega)
  have f4 : Fits w (pT + 1) := hfit.of_le (by omega)
  have f5 : Fits w (K / d) := hfit.of_le (by omega)
  have f6 : Fits w (K % d) := hfit.of_le (by omega)
  rw [show entryTime β ℓ VB VL = RatMul.time (2 * β) (2 * ℓ) +
    RatSub.time (VB + 2 + 2 * β) (VL + 1 + 2 * ℓ) + 40 from rfl]
  unfold body
  wram_exec [hK, g_dd, g_pa, g_one, hPA, g_pt, hPB, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs mPa = PA := by subst hx₁; wram_simp
  have e₂ : x₁.regs mPb = PB := by subst hx₁; wram_simp
  have e₃ : x₁.regs mBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs mFr = F := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 95, 77 ≤ q.val → q ≠ aa → q ≠ bb → q ≠ tm → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁aa : x₁.regs aa = K / d := by subst hx₁; wram_simp
  have x₁bb : x₁.regs bb = K % d := by subst hx₁; wram_simp
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 95) (by norm_num)))
    (q₁ := a ⟨K / d, hA⟩) (q₂ := t ⟨K % d, hB⟩) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs mPa) _ F; rw [e₁, em₁]; exact hRA)
    (by show RatAt w x₁.mem (x₁.regs mPb) _ F; rw [e₂, em₁]; exact hRB)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFr = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩) F₁ := hF₁ ▸ hR₁
  have hhi₁₀ : F₁ ≤ F + RatMul.alloc (ratBits (a ⟨K / d, hA⟩) + ratBits (t ⟨K % d, hB⟩))
      (ratDigits w (a ⟨K / d, hA⟩) + ratDigits w (t ⟨K % d, hB⟩)) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ q : Fin 95, 77 ≤ q.val → q ≠ aa → q ≠ bb → q ≠ tm → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁ h₂ h₃]
  have y₁aa : y₁.regs aa = K / d := by rw [hout₁ aa (natBank_ne _ (by decide)), x₁aa]
  have y₁bb : y₁.regs bb = K % d := by rw [hout₁ bb (natBank_ne _ (by decide)), x₁bb]
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hres₁', hF₁]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have k₂ : ∀ q : Fin 95, q ≠ u → q ≠ frontier → y₂.regs q = y₁.regs q := by
    intro q h₁ h₂; subst hy₂; wram_simp
  have y₂fr : y₂.regs frontier = F₁ := by subst hy₂; wram_simp
  have y₂u : y₂.regs u = F := by subst hy₂; wram_simp
  have hmx : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [em₂, hm₁ c (by omega), hmem c hc]
  have hpv₂ : PtrsAt w y₂.mem (y₂.regs pv) v F₁ := by
    rw [k₂ pv (by decide) (by decide), k₁ pv (by decide) (by decide) (by decide) (by decide), g_pv]
    exact (hv.mono_mem hmx).mono (by omega)
  have hpz₂ : RatAt w y₂.mem (y₂.regs pz) 0 F₁ := by
    rw [k₂ pz (by decide) (by decide), k₁ pz (by decide) (by decide) (by decide) (by decide), g_pz]
    exact (hz.mono_mem hmx).mono (by omega)
  have y₂bb : y₂.regs bb = K % d := by rw [k₂ bb (by decide) (by decide), y₁bb]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide), k₁ one (by decide) (by decide) (by decide) (by decide),
      g_one]
  wram_call (sel_exec y₂ hB y₂one y₂bb hpv₂ hpz₂ (hfit.of_le (by omega))) with y₃ ⟨em₃, k₃, hsel₃⟩
  have y₂aa : y₂.regs aa = K / d := by rw [k₂ aa (by decide) (by decide), y₁aa]
  have y₂ii : y₂.regs ii = i := by
    rw [k₂ ii (by decide) (by decide), k₁ ii (by decide) (by decide) (by decide) (by decide), g_ii]
  rw [y₂aa, y₂ii] at hsel₃
  obtain ⟨Q₁, hQ₁⟩ : ∃ p, y₃.regs tm = p := ⟨_, rfl⟩
  rw [hQ₁] at hsel₃
  have y₃u : y₃.regs u = F := by rw [k₃ u (by decide), y₂u]
  have y₃fr : y₃.regs frontier = F₁ := by rw [k₃ frontier (by decide), y₂fr]
  have y₃beta : y₃.regs beta = radix w := by
    rw [k₃ beta (by decide), k₂ beta (by decide) (by decide),
      k₁ beta (by decide) (by decide) (by decide) (by decide), g_beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [k₃ half (by decide), k₂ half (by decide) (by decide),
      k₁ half (by decide) (by decide) (by decide) (by decide), g_half]
  -- the sizes of the difference
  set q₁ : ℚ := if K / d = i then v ⟨K % d, hB⟩ else 0 with hq₁def
  have hq₁b : ratBits q₁ ≤ VB + 2 := by
    rw [hq₁def]; split_ifs
    · have := hvb ⟨K % d, hB⟩; omega
    · rw [ratBits_zero]; omega
  have hq₁d : ratDigits w q₁ ≤ VL + 1 := by
    rw [hq₁def]; split_ifs
    · have := hvd ⟨K % d, hB⟩; omega
    · rw [ratDigits_zero hw]; omega
  obtain ⟨hmb, hmd⟩ := sizes_rat_mul hw (a ⟨K / d, hA⟩) (t ⟨K % d, hB⟩)
  have hts := VecSubW.ratSub_time_mono (n' := VB + 2 + 2 * β) (l' := VL + 1 + 2 * ℓ)
    (show ratBits q₁ + ratBits (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩) ≤ VB + 2 + 2 * β by omega)
    (show ratDigits w q₁ + ratDigits w (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩) ≤ VL + 1 + 2 * ℓ by
      omega)
  have has := VecSubW.ratSub_alloc_mono (n' := VB + 2 + 2 * β) (l' := VL + 1 + 2 * ℓ)
    (show ratBits q₁ + ratBits (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩) ≤ VB + 2 + 2 * β by omega)
    (show ratDigits w q₁ + ratDigits w (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩) ≤ VL + 1 + 2 * ℓ by
      omega)
  wram_exec [hQ₁, y₃u, y₃beta, y₃half, y₃fr]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have e₆ : x₄.regs mPa = Q₁ := by subst hx₄; wram_simp
  have e₇ : x₄.regs mPb = F := by subst hx₄; wram_simp
  have e₈ : x₄.regs mBeta = radix w := by subst hx₄; wram_simp
  have e₉ : x₄.regs mHalf = w / 2 := by subst hx₄; wram_simp
  have e₁₀ : x₄.regs mFr = F₁ := by subst hx₄; wram_simp
  have g₄ : ∀ q : Fin 95, 77 ≤ q.val → x₄.regs q = y₃.regs q := by
    intro q hq
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFr := fin_ne_of_lt hq (by decide)
    subst hx₄; wram_simp
  wram_call (RatSub.exec hw (x₄.comap (natBank (k := 77) (n := 95) (by norm_num)))
    (q₁ := q₁) (q₂ := a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩) (f := F₁) e₈ e₉ e₁₀
    (by show RatAt w x₄.mem (x₄.regs mPa) _ F₁; rw [e₆, em₄, em₃]; exact hsel₃)
    (by
      show RatAt w x₄.mem (x₄.regs mPb) _ F₁
      rw [e₇, em₄, em₃, em₂]; exact hR₁')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨hres₅, hR₅, hp₅, hq₅, hhi₅, hmem₅, -, -, -, -⟩, hout₅⟩
  have hres₅' : y₅.regs mRes = F₁ := hres₅
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₅.regs mFr = F' := ⟨_, rfl⟩
  have hR₅' : RatAt w y₅.mem F₁ (commRow a t v i ⟨K, hlt⟩) F₂ := by
    rw [commRow_apply a t v i hlt hA hB]; exact hF₂ ▸ hR₅
  have hhi₅₀ : F₂ ≤ F₁ + RatSub.alloc (ratBits q₁ + ratBits (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩))
      (ratDigits w q₁ + ratDigits w (a ⟨K / d, hA⟩ * t ⟨K % d, hB⟩)) := hF₂ ▸ hhi₅
  have hFF₂ : F₁ + 1 < F₂ := hR₅'.1
  have k₅ : ∀ q : Fin 95, 77 ≤ q.val → q ≠ aa → q ≠ bb → q ≠ tm → q ≠ u → q ≠ frontier →
      y₅.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    rw [hout₅ q (natBank_ne _ hq), g₄ q hq, k₃ q h₃, k₂ q h₄ h₅, k₁ q hq h₁ h₂ h₃]
  have y₅res : y₅.regs res = f := by
    rw [k₅ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  have y₅one : y₅.regs one = 1 := by
    rw [k₅ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₅kk : y₅.regs kk = K := by
    rw [k₅ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hK]
  have hm₅ : ∀ c < F₁, y₅.mem c = y₁.mem c := fun c hc => by
    rw [hmem₅ c hc, em₄, em₃, em₂]
  have hfo : Fits w (f + 1 + K) := hfit.of_le (by omega)
  have hfo' : Fits w (f + 1) := hfit.of_le (by omega)
  have hfc : Fits w (K + 1) := hfit.of_le (by omega)
  wram_exec [hres₅', y₅res, y₅one, y₅kk, hF₂]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩,
    by wram_simp⟩
  · wram_simp
    rw [k₅ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pa, hpA]
  · wram_simp
    rw [k₅ pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pt, hpT]
  · wram_simp
    rw [k₅ pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pv]
  · wram_simp
    rw [k₅ pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pz]
  · wram_simp
    rw [k₅ ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_ii]
  · wram_simp
    rw [k₅ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_dd]
  · wram_simp
    rw [k₅ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · wram_simp
    rw [k₅ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  · wram_simp; exact y₅res
  · wram_simp; exact y₅one
  · wram_simp
    rw [k₅ len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_len]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₅ f (by omega), hm₁ f (by omega), hk]
  · wram_simp
    have hent₁ : RowEntries w (commRow a t v i) f K F₁ y₁.mem :=
      hent.mono (fun c hc => hm₁ c hc) (by omega)
    exact hent₁.succ hlt (by omega) (by omega) hm₅ hR₅' hp₅ hq₅
  · wram_simp
    rw [hm₅ c (by omega), hm₁ c (by omega), hmem c hc]


set_option maxHeartbeats 2000000 in
/-- **The row `commRow a t v i` on the word RAM** (the coefficients of `commFun n t i`,
`coefRow_commFun`, for `a` the row `i` of `n` and `v = n t`). For `w ≥ 2`, vectors `a`, `t`, `v` of
length `d` at `pa`, `pt`, `pv` (`PtrsAt`) and a rational `0` at `pz` below the frontier `f`, `i` in
`ii`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`, entries of `a`, `t` of at most `β` bits
and `ℓ` digits and of `v` of at most `VB` bits and `VL` digits, and `f + alloc d β ℓ VB VL`
fitting a word, the program writes `commRow a t v i` at `f` (`VecAbove`), leaves `f` in `res` and
advances the frontier past it, within `time d β ℓ VB VL` instructions. Memory below `f` and the
input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 95) {d : ℕ} {a t v : Vec d} {i f β ℓ VB VL : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hii : x.regs ii = i)
    (ha : PtrsAt w x.mem (x.regs pa) a f) (ht : PtrsAt w x.mem (x.regs pt) t f)
    (hv : PtrsAt w x.mem (x.regs pv) v f) (hz : RatAt w x.mem (x.regs pz) 0 f)
    (hab : ∀ j, ratBits (a j) ≤ β) (had : ∀ j, ratDigits w (a j) ≤ ℓ)
    (htb : ∀ j, ratBits (t j) ≤ β) (htd : ∀ j, ratDigits w (t j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ VB) (hvd : ∀ j, ratDigits w (v j) ≤ VL)
    (hfit : Fits w (f + alloc d β ℓ VB VL)) :
    ∃ y, ExecWithin w program x y (time d β ℓ VB VL) ∧ y.regs res = f ∧
      VecAbove w y.mem f (commRow a t v i) f (y.regs frontier) ∧
      f + d * d + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β ℓ VB VL ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pa = x.regs pa ∧ y.regs pt = x.regs pt ∧ y.regs pv = x.regs pv ∧
      y.regs pz = x.regs pz ∧ y.regs ii = i ∧ y.regs dd = d := by
  have hal : alloc d β ℓ VB VL = d * d + 1 + d * d * entryAlloc β ℓ VB VL := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfk : Fits w (f + (d * d + 1)) := hfit.of_le (by omega)
  have hk1 : Fits w (d * d + 1) := hfit.of_le (by omega)
  have hk0 : Fits w (d * d) := hfit.of_le (by omega)
  unfold program
  wram_exec [hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀k : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x a t v i f (entryAlloc β ℓ VB VL) (x₀.regs kk) x₀ := by
    rw [hx₀k]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp [hii], by subst hx₀; wram_simp [hdd],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp [hf], by subst hx₀; wram_simp, by subst hx₀; wram_simp [hdd],
      by subst hx₀; wram_simp [hf]; omega, by subst hx₀; wram_simp [hf]; omega,
      by subst hx₀; wram_simp [hf, hdd], fun k hk => absurd hk (Nat.not_lt_zero _),
      fun c hc => ?_⟩
    have hne : c ≠ f := by omega
    subst hx₀; wram_simp [hf, hne]
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (N := d * d) (body := body) (T := entryTime β ℓ VB VL)
    (Inv w x a t v i f (entryAlloc β ℓ VB VL)) (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.1)
    (fun y hy hlt => body_step hw x ha ht hv hz hab had htb htd hvb hvd hfit y hy hlt)
    (by rw [hx₀k]; exact Nat.zero_le _) hx₀P
  rw [hx₀k, Nat.sub_zero] at hrun
  obtain ⟨g_pa, g_pt, g_pv, g_pz, g_ii, g_dd, g_beta, g_half, g_res, -, -, hF0, hF, hk, hent,
    hmem⟩ := hPy
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_res, hent.vecAbove hk (by omega), hF0,
    by omega, hmem, g_beta, g_half, g_pa, g_pt, g_pv, g_pz, g_ii, g_dd⟩

/-- **The row `commRow a t v i` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 95 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d : ℕ} {a t v : Vec d} {i f β ℓ VB VL : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d) (hii : x.regs (g ii) = i)
    (ha : PtrsAt w x.mem (x.regs (g pa)) a f) (ht : PtrsAt w x.mem (x.regs (g pt)) t f)
    (hv : PtrsAt w x.mem (x.regs (g pv)) v f) (hz : RatAt w x.mem (x.regs (g pz)) 0 f)
    (hab : ∀ j, ratBits (a j) ≤ β) (had : ∀ j, ratDigits w (a j) ≤ ℓ)
    (htb : ∀ j, ratBits (t j) ≤ β) (htd : ∀ j, ratDigits w (t j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ VB) (hvd : ∀ j, ratDigits w (v j) ≤ VL)
    (hfit : Fits w (f + alloc d β ℓ VB VL)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d β ℓ VB VL) ∧ y.regs (g res) = f ∧
      VecAbove w y.mem f (commRow a t v i) f (y.regs (g frontier)) ∧
      f + d * d + 1 ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d β ℓ VB VL ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pt) = x.regs (g pt) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g pz) = x.regs (g pz) ∧ y.regs (g ii) = i ∧
      y.regs (g dd) = d ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hii ha ht hv hz hab had htb htd hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

end CommRowW

/-! ### The coefficient rows of `centEqs` -/

/-- The six cells of a rational `0` at `Z`: pointers to the integer `0` at `Z + 2` and to the
block of `1` at `Z + 4`. -/
def ZeroCells (m : ℕ → ℕ) (Z : ℕ) : Prop :=
  m Z = Z + 2 ∧ m (Z + 1) = Z + 4 ∧ m (Z + 2) = 0 ∧ m (Z + 3) = 0 ∧ m (Z + 4) = 1 ∧
    m (Z + 5) = 1

/-- The rational `0` of the six cells. -/
theorem ZeroCells.ratAt {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {Z f : ℕ} (h : ZeroCells m Z)
    (hf : Z + 6 ≤ f) : RatAt w m Z 0 f :=
  RatVec.ratAt_zero hw h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hf

/-- **Frame for the six cells.** -/
theorem ZeroCells.frame {m m' : ℕ → ℕ} {Z : ℕ} (h : ZeroCells m Z)
    (hm : ∀ c, Z ≤ c → c < Z + 6 → m' c = m c) : ZeroCells m' Z := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm Z le_rfl (by omega), h₀]
  · rw [hm (Z + 1) (by omega) (by omega), h₁]
  · rw [hm (Z + 2) (by omega) (by omega), h₂]
  · rw [hm (Z + 3) (by omega) (by omega), h₃]
  · rw [hm (Z + 4) (by omega) (by omega), h₄]
  · rw [hm (Z + 5) (by omega) (by omega), h₅]

/-- **A block of a vector** of length `n d`: the entries `j d + B` for `B < d` as a pointer array at
`p + j d`. -/
theorem ptrsAt_block {w : ℕ} {m : ℕ → ℕ} {p n d f : ℕ} {V : Fin (n * d) → ℚ}
    (h : VecAt w m p V f) {j : ℕ} (hj : j < n) :
    RatVec.PtrsAt w m (p + j * d) (fun B : Fin d => V ⟨j * d + B, idx_lt_mul hj B.2⟩) f := by
  obtain ⟨hp, -, hV⟩ := h
  have hjd : j * d + d ≤ n * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  refine ⟨by omega, fun B => ?_⟩
  have e : p + j * d + 1 + (B : ℕ) = p + 1 + (j * d + B) := by omega
  rw [e]
  exact hV ⟨j * d + B, idx_lt_mul hj B.2⟩

/-- The block `j` of `resVec Tb X` is `X Tb[j]`. -/
theorem resVec_block {d : ℕ} (Tb : List (Vec d)) (X : Mat d) {j : ℕ} (hj : j < Tb.length) :
    (fun B : Fin d => resVec Tb X ⟨j * d + B, idx_lt_mul hj B.2⟩) = X *ᵥ Tb[j] := by
  funext B
  rw [resVec_apply Tb X hj B.2 (idx_lt_mul hj B.2)]
  rfl

namespace CentRowsW

open RatVec

/-- `OuterRowW.pr` in the bank. -/
abbrev oPr : Fin 136 := 77
/-- `OuterRowW.pt` in the bank. -/
abbrev oPt : Fin 136 := 78
/-- `OuterRowW.dd` in the bank. -/
abbrev oDd : Fin 136 := 79
/-- `OuterRowW.beta` in the bank. -/
abbrev oBeta : Fin 136 := 80
/-- `OuterRowW.half` in the bank. -/
abbrev oHalf : Fin 136 := 81
/-- `OuterRowW.frontier` in the bank. -/
abbrev oFr : Fin 136 := 82
/-- `OuterRowW.res` in the bank. -/
abbrev oRes : Fin 136 := 83
/-- `CommRowW.pa` in the bank. -/
abbrev cPa : Fin 136 := 77
/-- `CommRowW.pt` in the bank. -/
abbrev cPt : Fin 136 := 78
/-- `CommRowW.pv` in the bank. -/
abbrev cPv : Fin 136 := 79
/-- `CommRowW.pz` in the bank. -/
abbrev cPz : Fin 136 := 80
/-- `CommRowW.ii` in the bank. -/
abbrev cIi : Fin 136 := 81
/-- `CommRowW.dd` in the bank. -/
abbrev cDd : Fin 136 := 82
/-- `CommRowW.beta` in the bank. -/
abbrev cBeta : Fin 136 := 83
/-- `CommRowW.half` in the bank. -/
abbrev cHalf : Fin 136 := 84
/-- `CommRowW.frontier` in the bank. -/
abbrev cFr : Fin 136 := 85
/-- `CommRowW.res` in the bank. -/
abbrev cRes : Fin 136 := 86
/-- `ResVecW.pm` in the bank. -/
abbrev vPm : Fin 136 := 90
/-- `ResVecW.ptb` in the bank. -/
abbrev vPtb : Fin 136 := 91
/-- `ResVecW.dd` in the bank. -/
abbrev vDd : Fin 136 := 92
/-- `ResVecW.beta` in the bank. -/
abbrev vBeta : Fin 136 := 93
/-- `ResVecW.half` in the bank. -/
abbrev vHalf : Fin 136 := 94
/-- `ResVecW.frontier` in the bank. -/
abbrev vFr : Fin 136 := 95
/-- `ResVecW.res` in the bank. -/
abbrev vRes : Fin 136 := 96
/-- Input: the equations `eqs` of `T` (`VecListAt`; preserved). -/
abbrev pe : Fin 136 := 107
/-- Input: the basis `Tb` of `T` (`VecListAt`; preserved). -/
abbrev ptb : Fin 136 := 108
/-- Input: the matrices `mats` (`IsoMat.MatListAt`; preserved). -/
abbrev pm : Fin 136 := 109
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 136 := 110
/-- The radix (preserved). -/
abbrev beta : Fin 136 := 111
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 136 := 112
/-- The frontier. -/
abbrev frontier : Fin 136 := 113
/-- Output: the address of the list of rows, the initial frontier. -/
abbrev res : Fin 136 := 114
/-- Constant one. -/
abbrev one : Fin 136 := 115
/-- Constant two. -/
abbrev two : Fin 136 := 116
/-- Constant zero. -/
abbrev zero : Fin 136 := 117
/-- `|eqs|`. -/
abbrev ne : Fin 136 := 118
/-- `|Tb|`. -/
abbrev nt : Fin 136 := 119
/-- `|mats|`. -/
abbrev nm : Fin 136 := 120
/-- `d²`. -/
abbrev d2 : Fin 136 := 121
/-- `|eqs| |Tb|`, the number of rows `X T ⊆ T`. -/
abbrev r1 : Fin 136 := 122
/-- `|Tb| d`. -/
abbrev ntd : Fin 136 := 123
/-- The number of rows. -/
abbrev nr : Fin 136 := 124
/-- The first pointer cell of the list, `res + 2`. -/
abbrev lp : Fin 136 := 125
/-- The rational `0`. -/
abbrev z : Fin 136 := 126
/-- The array of the vectors `resVec Tb n` for `n ∈ mats`. -/
abbrev ntp : Fin 136 := 127
/-- The index of a matrix. -/
abbrev b : Fin 136 := 128
/-- The index of a row. -/
abbrev rho : Fin 136 := 129
/-- The index of an equation. -/
abbrev aa : Fin 136 := 130
/-- The index of a vector of `Tb`. -/
abbrev jj : Fin 136 := 131
/-- The index `i` of a commutator row. -/
abbrev ii : Fin 136 := 132
/-- Scratch. -/
abbrev q : Fin 136 := 133
/-- Scratch: the address of the new row. -/
abbrev s : Fin 136 := 134
/-- Scratch. -/
abbrev tm : Fin 136 := 135

/-- The header `R, d²` and the `R` pointer cells of the list, the rational `0`, the array of the
values `resVec Tb n`. -/
def setup : Code .standard 136 := ram[
  one ← #1; two ← #2; zero ← #0;
  ne ← *pe; nt ← *ptb; nm ← *pm;
  d2 ← dd * dd; r1 ← ne * nt; ntd ← nt * dd; tm ← nm * ntd; nr ← r1 + tm;
  res ← frontier; *res ← nr; tm ← res + one; *tm ← d2;
  lp ← res + two; z ← lp + nr;
  tm ← z + two; *z ← tm; s ← z + one; tm ← tm + two; *s ← tm;
  s ← s + one; *s ← zero; s ← s + one; *s ← zero; s ← s + one; *s ← one; s ← s + one; *s ← one;
  ntp ← s + one; tm ← ntp + nm; frontier ← tm ]

/-- Matrix `b`: `resVec Tb mats[b]` (`ResVecW`), its address into the cell `b` of the array. -/
def resBody : Code .standard 136 := ram[
  tm ← pm + two; tm ← tm + b; tm ← *tm; vPm ← tm; vPtb ← ptb; vDd ← dd; vBeta ← beta;
  vHalf ← half; vFr ← frontier;
  ⟪ResVecW.program.rename (natBank (by norm_num))⟫;
  tm ← ntp + b; s ← vRes; *tm ← s; frontier ← vFr;
  b ← b + one ]

/-- The loop over the matrices. -/
def loop1 : Code .standard 136 := .loop (.lt b nm) resBody

/-- Row `ρ < |eqs| |Tb|`: `outerRow eqs[ρ / |Tb|] Tb[ρ % |Tb|]` (`OuterRowW`). -/
def outerBranch : Code .standard 136 := ram[
  aa ← rho / nt; jj ← rho % nt;
  tm ← pe + two; tm ← tm + aa; tm ← *tm; oPr ← tm;
  tm ← ptb + two; tm ← tm + jj; tm ← *tm; oPt ← tm;
  oDd ← dd; oBeta ← beta; oHalf ← half; oFr ← frontier;
  ⟪OuterRowW.program.rename (natBank (by norm_num))⟫;
  s ← oRes; frontier ← oFr ]

/-- Row `|eqs| |Tb| + b (|Tb| d) + j d + i`: the commutator row of `mats[b]`, `Tb[j]` and `i`
(`CommRowW`, the row `i` of `mats[b]` and the block `j` of `resVec Tb mats[b]` read in place). -/
def commBranch : Code .standard 136 := ram[
  q ← rho - r1; b ← q / ntd; q ← q % ntd; jj ← q / dd; ii ← q % dd;
  tm ← pm + two; tm ← tm + b; tm ← *tm; s ← ii * dd; tm ← tm + s; cPa ← tm;
  tm ← ptb + two; tm ← tm + jj; tm ← *tm; cPt ← tm;
  tm ← ntp + b; tm ← *tm; s ← jj * dd; tm ← tm + s; cPv ← tm;
  cPz ← z; cIi ← ii; cDd ← dd; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪CommRowW.program.rename (natBank (by norm_num))⟫;
  s ← cRes; frontier ← cFr ]

/-- The address of the new row into the pointer cell `ρ` of the list. -/
def rowTail : Code .standard 136 := ram[ tm ← lp + rho; *tm ← s; rho ← rho + one ]

/-- Row `ρ`, its address into the pointer cell `ρ` of the list. -/
def rowBody : Code .standard 136 := ram[
  if rho < r1 then [ ⟪outerBranch⟫ ] else [ ⟪commBranch⟫ ];
  ⟪rowTail⟫ ]

/-- The loop over the rows. -/
def loop2 : Code .standard 136 := .loop (.lt rho nr) rowBody

/-- **The coefficient rows of `centEqs eqs Tb mats`** in their Level-F order
(`(centEqs eqs Tb mats).map coefRow`, `map_coefRow_centEqs`): the list header with its pointer
cells, the rational `0` and the array of the values `resVec Tb n` at the frontier, the values
(`ResVecW`), then the rows (`OuterRowW`, `CommRowW`). No oracle is called. -/
def program : Code .standard 136 := ram[
  ⟪setup⟫; b ← #0; ⟪loop1⟫; rho ← #0; ⟪loop2⟫ ]

/-- The bit bound `4 β d + 3` of the values `n t` (`sizes_mulVec`). -/
abbrev vB (d β : ℕ) : ℕ := 4 * β * d + 3

/-- The digit bound `(4 β + 1) d + 2` of the values `n t`. -/
abbrev vL (d β : ℕ) : ℕ := (4 * β + 1) * d + 2

/-- The instruction bound of a row (entries of at most `β` bits). -/
def rowTime (d β : ℕ) : ℕ :=
  OuterRowW.time d β β + CommRowW.time d β β (vB d β) (vL d β) + 60

/-- The cells of a row. -/
def rowAlloc (d β : ℕ) : ℕ :=
  OuterRowW.alloc d β β + CommRowW.alloc d β β (vB d β) (vL d β)

/-- The number of rows. -/
abbrev nRows (d ne nt nm : ℕ) : ℕ := ne * nt + nm * (nt * d)

/-- The instruction bound, for `ne` equations, `nt` basis vectors and `nm` matrices of dimension
`d`, entries of at most `β` bits. -/
def time (d ne nt nm β : ℕ) : ℕ :=
  nm * (ResVecW.time nt d β β + 18) + nRows d ne nt nm * (rowTime d β + 2) + 60

/-- The cells allocated (with the word-size slack `d² + nt d` for the products of the setup). -/
def alloc (d ne nt nm β : ℕ) : ℕ :=
  d * d + nt * d + 8 + nRows d ne nt nm + nm + nm * ResVecW.alloc nt d β β +
    nRows d ne nt nm * rowAlloc d β

/-- The registers written by the loop over the matrices. -/
def loop1Regs : List (Fin 136) := [frontier, b, tm, s]

/-- The registers written by the loop over the rows. -/
def loop2Regs : List (Fin 136) := [frontier, rho, aa, jj, ii, q, b, s, tm]

/-- The invariant of the loop over the matrices after `B` matrices (`R` rows, `M` the memory
below `f`, `x₀` the data after the setup). -/
def Inv1 (w : ℕ) {d : ℕ} (Tb : List (Vec d)) (mats : List (Mat d)) (f R F0 E : ℕ)
    (M : ℕ → ℕ) (x₀ : Data 136) (B : ℕ) (y : Data 136) : Prop :=
  (∀ r : Fin 136, 107 ≤ r.val → r ∉ loop1Regs → y.regs r = x₀.regs r) ∧
    F0 ≤ y.regs frontier ∧ y.regs frontier ≤ F0 + B * E ∧
    (∀ c < f, y.mem c = M c) ∧ y.mem f = R ∧ y.mem (f + 1) = d * d ∧
    ZeroCells y.mem (f + 2 + R) ∧
    ∀ k (hk : k < mats.length), k < B →
      VecAbove w y.mem (y.mem (f + 8 + R + k)) (resVec Tb mats[k]) F0 (y.regs frontier)

/-- The invariant of the loop over the rows after `ρ` rows (`F1` the frontier after the values,
`x₁` the data at the start of the loop). -/
def Inv2 (w : ℕ) {d : ℕ} (eqs Tb : List (Vec d)) (mats : List (Mat d)) (f F0 F1 E : ℕ)
    (M : ℕ → ℕ) (x₁ : Data 136) (ρ : ℕ) (y : Data 136) : Prop :=
  (∀ r : Fin 136, 107 ≤ r.val → r ∉ loop2Regs → y.regs r = x₁.regs r) ∧
    F1 ≤ y.regs frontier ∧ y.regs frontier ≤ F1 + ρ * E ∧
    (∀ c < f, y.mem c = M c) ∧ y.mem f = nRows d eqs.length Tb.length mats.length ∧
    y.mem (f + 1) = d * d ∧ ZeroCells y.mem (f + 2 + nRows d eqs.length Tb.length mats.length) ∧
    (∀ k (hk : k < mats.length),
      VecAbove w y.mem (y.mem (f + 8 + nRows d eqs.length Tb.length mats.length + k))
        (resVec Tb mats[k]) F0 F1) ∧
    ∀ r' (hr : r' < ((centEqs eqs Tb mats).map coefRow).length), r' < ρ →
      VecAbove w y.mem (y.mem (f + 2 + r')) (((centEqs eqs Tb mats).map coefRow)[r']) F1
        (y.regs frontier)

set_option maxHeartbeats 4000000 in
/-- **One matrix** of the loop over the matrices. -/
theorem res_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {Tb : List (Vec d)} {mats : List (Mat d)}
    {f R F0 β pM pT : ℕ} {M : ℕ → ℕ} {x₀ : Data 136}
    (hM : IsoMat.MatListAt w M pM mats f) (hT : VecListAt w M pT Tb.get f)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hpm : x₀.regs pm = pM) (hptb : x₀.regs ptb = pT) (hdd : x₀.regs dd = d)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2) (hone : x₀.regs one = 1)
    (htwo : x₀.regs two = 2) (hntp : x₀.regs ntp = f + 8 + R)
    (hF0 : F0 = f + 8 + R + mats.length)
    (hfit : Fits w (F0 + mats.length * ResVecW.alloc Tb.length d β β)) (y : Data 136)
    (hy : Inv1 w Tb mats f R F0 (ResVecW.alloc Tb.length d β β) M x₀ (y.regs b) y)
    (hlt : y.regs b < mats.length) :
    ∃ y', ExecWithin w resBody y y' (ResVecW.time Tb.length d β β + 16) ∧
      Inv1 w Tb mats f R F0 (ResVecW.alloc Tb.length d β β) M x₀ (y.regs b + 1) y' ∧
      y'.regs b = y.regs b + 1 := by
  obtain ⟨B, hB⟩ : ∃ B, y.regs b = B := ⟨_, rfl⟩
  rw [hB] at hy hlt ⊢
  obtain ⟨hfz, hF0y, hFy, hmem, hm0, hm1, hzc, hres⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0y hFy hres
  have r : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → y.regs q = x₀.regs q := hfz
  have y_pm : y.regs pm = pM := by rw [r pm (by decide) (by decide), hpm]
  have y_ptb : y.regs ptb = pT := by rw [r ptb (by decide) (by decide), hptb]
  have y_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have y_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide), hhalf]
  have y_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have y_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have y_ntp : y.regs ntp = f + 8 + R := by rw [r ntp (by decide) (by decide), hntp]
  have hMl := matListAt_length hM
  have hXv : VecAt w M (M (pM + 2 + B)) (flatEquiv d mats[B]) f := matListAt_entry hM hlt
  have hrd : y.mem (pM + 2 + B) = M (pM + 2 + B) := hmem _ (by omega)
  obtain ⟨PX, hPX⟩ : ∃ p, M (pM + 2 + B) = p := ⟨_, rfl⟩
  rw [hPX] at hXv hrd
  have hXv' : VecAt w y.mem PX (flatEquiv d mats[B]) F :=
    (hXv.mono_mem fun c hc => hmem c hc).mono (by omega)
  have hTv : VecListAt w y.mem pT Tb.get F :=
    VecListAt.mono_cosets (VecListAt.mono_mem hT fun c hc => hmem c hc) (by omega)
  have hXb : ∀ i j, ratBits (mats[B] i j) ≤ β := hMb _ (List.getElem_mem hlt)
  have hXd : ∀ i j, ratDigits w (mats[B] i j) ≤ β := fun i j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (hXb i j)
  have hTd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ β := fun t ht j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (hTb t ht j)
  have hBA : (B + 1) * ResVecW.alloc Tb.length d β β ≤
      mats.length * ResVecW.alloc Tb.length d β β := Nat.mul_le_mul_right _ hlt
  have hsA : (B + 1) * ResVecW.alloc Tb.length d β β =
      B * ResVecW.alloc Tb.length d β β + ResVecW.alloc Tb.length d β β := Nat.succ_mul _ _
  have f1 : Fits w (pM + 2 + B) := hfit.of_le (by omega)
  have f2 : Fits w (pM + 2) := hfit.of_le (by omega)
  have f3 : Fits w (f + 8 + R + B) := hfit.of_le (by omega)
  have f4 : Fits w (B + 1) := hfit.of_le (by omega)
  unfold resBody
  wram_exec [y_pm, y_two, hB, hrd, y_ptb, y_dd, y_beta, y_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 136, 107 ≤ q.val → q ≠ tm → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ vPm := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ vPtb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ vDd := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ vBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ vHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ vFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (ResVecW.exec hw (x₁.comap (natBank (k := 107) (n := 136) (by norm_num)))
    (d := d) (Tb := Tb) (X := mats[B]) (f := F) (β := β) (ℓ := β)
    (by show x₁.regs vBeta = radix w; subst hx₁; wram_simp [y_beta])
    (by show x₁.regs vHalf = w / 2; subst hx₁; wram_simp [y_half])
    (by show x₁.regs vFr = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs vDd = d; subst hx₁; wram_simp [y_dd])
    (by show VecAt w x₁.mem (x₁.regs vPm) _ F; rw [em₁]; subst hx₁; wram_simp; exact hXv')
    (by show VecListAt w x₁.mem (x₁.regs vPtb) _ F; rw [em₁]; subst hx₁; wram_simp [y_ptb]
        exact hTv)
    hXb hXd hTb hTd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, hab₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs vRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs vFr = F' := ⟨_, rfl⟩
  have hV₁' : VecAbove w y₁.mem F (resVec Tb mats[B]) F F₁ := by
    refine ⟨le_rfl, hF₁ ▸ hV₁, fun i => ?_⟩
    obtain ⟨a₁, a₂, a₃⟩ := hab₁ i
    exact ⟨by omega, by omega, by omega⟩
  have hlo₁' : F + Tb.length * d + 1 ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + ResVecW.alloc Tb.length d β β := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 136, 107 ≤ q.val → q ≠ tm → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁]
  have y₁ntp : y₁.regs ntp = f + 8 + R := by rw [k₁ ntp (by decide) (by decide), y_ntp]
  have y₁b : y₁.regs b = B := by rw [k₁ b (by decide) (by decide), hB]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), y_one]
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [y₁ntp, y₁b, hres₁', hF₁, y₁one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, ?_, ?_, ?_, fun k hk hkB => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loop1Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
    wram_simp
    rw [k₁ q hq b₃, r q hq hS]
  · wram_simp
    rw [hm₁ c (by omega), hmem c hc]
  · wram_simp
    rw [hm₁ f (by omega), hm0]
  · wram_simp
    rw [hm₁ (f + 1) (by omega), hm1]
  · wram_simp
    refine hzc.frame fun c h₁ h₂ => ?_
    rw [Function.update_of_ne (by omega), hm₁ c (by omega)]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hkB with hk' | rfl
    · have hne : f + 8 + R + k ≠ f + 8 + R + B := by omega
      wram_simp [hne]
      rw [hm₁ _ (by omega)]
      exact (((hres k hk hk').mono_mem fun c hc => hm₁ c hc).mono (by omega)).update_of_lt
        (by omega)
    · wram_simp
      exact (hV₁'.anti (by omega)).update_of_lt (by omega)


set_option maxHeartbeats 4000000 in
/-- **A row `X T ⊆ T`**: `outerRow eqs[ρ / |Tb|] Tb[ρ % |Tb|]` at the frontier. -/
theorem outer_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 136) {d : ℕ} {eqs Tb : List (Vec d)}
    {f F β pE pT ρ : ℕ}
    (he : VecListAt w y.mem pE eqs.get f) (hT : VecListAt w y.mem pT Tb.get f) (hfF : f ≤ F)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hrho : y.regs rho = ρ) (hnt : y.regs nt = Tb.length) (hpe : y.regs pe = pE)
    (hptb : y.regs ptb = pT) (hdd : y.regs dd = d) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (htwo : y.regs two = 2) (hF : y.regs frontier = F)
    (ha : ρ / Tb.length < eqs.length) (hj : ρ % Tb.length < Tb.length)
    (hfit : Fits w (F + OuterRowW.alloc d β β)) :
    ∃ z, ExecWithin w outerBranch y z (OuterRowW.time d β β + 20) ∧ z.regs s = F ∧
      VecAbove w z.mem F (outerRow eqs[ρ / Tb.length] Tb[ρ % Tb.length]) F (z.regs frontier) ∧
      F + d * d + 1 ≤ z.regs frontier ∧ z.regs frontier ≤ F + OuterRowW.alloc d β β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ q : Fin 136, 107 ≤ q.val → q ≠ aa → q ≠ jj → q ≠ tm → q ≠ s → q ≠ frontier →
        z.regs q = y.regs q := by
  have hnt0 : 0 < Tb.length := lt_of_le_of_lt (Nat.zero_le _) hj
  have hev := he.2.2.2 ⟨_, ha⟩
  have htv := hT.2.2.2 ⟨_, hj⟩
  simp only [List.get_eq_getElem] at hev htv
  obtain ⟨PR, hPR⟩ : ∃ p, y.mem (pE + 2 + ρ / Tb.length) = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, y.mem (pT + 2 + ρ % Tb.length) = p := ⟨_, rfl⟩
  rw [hPR] at hev
  rw [hPT] at htv
  have hpr : PtrsAt w y.mem PR eqs[ρ / Tb.length] F := (ptrsAt_of_vecAt hev).mono hfF
  have hpt : PtrsAt w y.mem PT Tb[ρ % Tb.length] F := (ptrsAt_of_vecAt htv).mono hfF
  have hef := he.1
  have hTf := hT.1
  have f1 : Fits w (pE + 2 + ρ / Tb.length) := hfit.of_le (by omega)
  have f2 : Fits w (pE + 2) := hfit.of_le (by omega)
  have f3 : Fits w (pT + 2 + ρ % Tb.length) := hfit.of_le (by omega)
  have f4 : Fits w (pT + 2) := hfit.of_le (by omega)
  have f5 : Fits w (ρ / Tb.length) := hfit.of_le (by omega)
  have f6 : Fits w (ρ % Tb.length) := hfit.of_le (by omega)
  have hrb : ∀ j, ratBits (eqs[ρ / Tb.length] j) ≤ β := heb _ (List.getElem_mem ha)
  have htb : ∀ j, ratBits (Tb[ρ % Tb.length] j) ≤ β := hTb _ (List.getElem_mem hj)
  unfold outerBranch
  wram_exec [hrho, hnt, hpe, htwo, hPR, hptb, hPT, hdd, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 136, 107 ≤ q.val → q ≠ aa → q ≠ jj → q ≠ tm → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ oPr := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ oPt := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ oDd := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ oBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ oHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ oFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (OuterRowW.exec hw (x₁.comap (natBank (k := 91) (n := 136) (by norm_num)))
    (d := d) (r := eqs[ρ / Tb.length]) (t := Tb[ρ % Tb.length]) (f := F) (β := β) (ℓ := β)
    (by show x₁.regs oBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs oHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs oFr = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs oDd = d; subst hx₁; wram_simp [hdd])
    (by show PtrsAt w x₁.mem (x₁.regs oPr) _ F; rw [em₁]; subst hx₁; wram_simp; exact hpr)
    (by show PtrsAt w x₁.mem (x₁.regs oPt) _ F; rw [em₁]; subst hx₁; wram_simp; exact hpt)
    hrb (fun j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hrb j))
    htb (fun j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (htb j)) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs oRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs oFr = F' := ⟨_, rfl⟩
  have hV₁' : VecAbove w y₁.mem F (outerRow eqs[ρ / Tb.length] Tb[ρ % Tb.length]) F F₁ :=
    hF₁ ▸ hV₁
  have hlo₁' : F + d * d + 1 ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + OuterRowW.alloc d β β := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 136, 107 ≤ q.val → q ≠ aa → q ≠ jj → q ≠ tm → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ => by rw [hout₁ q (natBank_ne _ (by omega)), g₁ q hq h₁ h₂ h₃]
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hV₁', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; exact hm₁ c hc, fun q hq h₁ h₂ h₃ h₄ h₅ => ?_⟩
  wram_simp
  exact k₁ q hq h₁ h₂ h₃

set_option maxHeartbeats 8000000 in
/-- **A row `[X, n] = 0`**: the commutator row of `mats[B]`, `Tb[J]` and `I` at the frontier, for
`ρ - |eqs| |Tb| = B (|Tb| d) + J d + I`. -/
theorem comm_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 136) {d : ℕ} {eqs Tb : List (Vec d)}
    {mats : List (Mat d)} {f F F0 F1 β pM pT ρ NTP Z B J I : ℕ}
    (hM : IsoMat.MatListAt w y.mem pM mats f) (hT : VecListAt w y.mem pT Tb.get f)
    (hfF : f ≤ F) (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hres : ∀ k (hk : k < mats.length),
      VecAbove w y.mem (y.mem (NTP + k)) (resVec Tb mats[k]) F0 F1) (hF1 : F1 ≤ F)
    (hZ : RatAt w y.mem Z 0 F)
    (hRF : eqs.length * Tb.length + mats.length * (Tb.length * d) ≤ F)
    (hNTP : NTP + mats.length ≤ F)
    (hrho : y.regs rho = ρ) (hr1 : y.regs r1 = eqs.length * Tb.length)
    (hntd : y.regs ntd = Tb.length * d) (hpm : y.regs pm = pM) (hptb : y.regs ptb = pT)
    (hntp : y.regs ntp = NTP) (hz : y.regs z = Z) (hdd : y.regs dd = d)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (htwo : y.regs two = 2)
    (hF : y.regs frontier = F)
    (hB : (ρ - eqs.length * Tb.length) / (Tb.length * d) = B)
    (hJ : (ρ - eqs.length * Tb.length) % (Tb.length * d) / d = J)
    (hI : (ρ - eqs.length * Tb.length) % (Tb.length * d) % d = I)
    (hBl : B < mats.length) (hJl : J < Tb.length) (hIl : I < d)
    (hfit : Fits w (F + CommRowW.alloc d β β (vB d β) (vL d β))) :
    ∃ y', ExecWithin w commBranch y y' (CommRowW.time d β β (vB d β) (vL d β) + 40) ∧
      y'.regs s = F ∧
      VecAbove w y'.mem F (commRow (fun A => mats[B] ⟨I, hIl⟩ A) Tb[J] (mats[B] *ᵥ Tb[J]) I) F
        (y'.regs frontier) ∧
      F + d * d + 1 ≤ y'.regs frontier ∧
      y'.regs frontier ≤ F + CommRowW.alloc d β β (vB d β) (vL d β) ∧
      (∀ c < F, y'.mem c = y.mem c) ∧
      ∀ r : Fin 136, 107 ≤ r.val → r ≠ q → r ≠ b → r ≠ jj → r ≠ ii → r ≠ tm → r ≠ s →
        r ≠ frontier → y'.regs r = y.regs r := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hIl
  have hnt0 : 0 < Tb.length := lt_of_le_of_lt (Nat.zero_le _) hJl
  have hntd0 : 0 < Tb.length * d := Nat.mul_pos hnt0 hd0
  -- the row `I` of `mats[B]`
  have hMv := matListAt_entry hM hBl
  obtain ⟨PX, hPX⟩ : ∃ p, y.mem (pM + 2 + B) = p := ⟨_, rfl⟩
  rw [hPX] at hMv
  have hMf := hMv.1
  have hrow : PtrsAt w y.mem (PX + I * d) (fun A => mats[B] ⟨I, hIl⟩ A) F :=
    (ptrsAt_flat_row hMv ⟨I, hIl⟩).mono hfF
  -- the vector `Tb[J]`
  have htv := hT.2.2.2 ⟨_, hJl⟩
  simp only [List.get_eq_getElem] at htv
  obtain ⟨PT, hPT⟩ : ∃ p, y.mem (pT + 2 + J) = p := ⟨_, rfl⟩
  rw [hPT] at htv
  have hpt : PtrsAt w y.mem PT Tb[J] F := (ptrsAt_of_vecAt htv).mono hfF
  -- the values `mats[B] Tb[J]`
  have hRV := hres B hBl
  obtain ⟨NV, hNV⟩ : ∃ p, y.mem (NTP + B) = p := ⟨_, rfl⟩
  rw [hNV] at hRV
  have hRVv := hRV.2.1
  have hNVf := hRVv.1
  have hpv : PtrsAt w y.mem (NV + J * d) (mats[B] *ᵥ Tb[J]) F := by
    rw [← resVec_block Tb mats[B] hJl]
    exact (ptrsAt_block hRVv hJl).mono hF1
  -- heights
  have hab : ∀ j, ratBits (mats[B] ⟨I, hIl⟩ j) ≤ β := fun j => hMb _ (List.getElem_mem hBl) _ j
  have had : ∀ j, ratDigits w (mats[B] ⟨I, hIl⟩ j) ≤ β := fun j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (hab j)
  have htb : ∀ j, ratBits (Tb[J] j) ≤ β := hTb _ (List.getElem_mem hJl)
  have htd : ∀ j, ratDigits w (Tb[J] j) ≤ β := fun j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (htb j)
  have hXb : ∀ i j, ratBits (mats[B] i j) ≤ β := hMb _ (List.getElem_mem hBl)
  have hXd : ∀ i j, ratDigits w (mats[B] i j) ≤ β := fun i j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (hXb i j)
  have hvb : ∀ j, ratBits ((mats[B] *ᵥ Tb[J]) j) ≤ vB d β := fun j =>
    (sizes_mulVec hw hXb hXd htb htd j).1
  have hvd : ∀ j, ratDigits w ((mats[B] *ᵥ Tb[J]) j) ≤ vL d β := fun j =>
    (sizes_mulVec hw hXb hXd htb htd j).2
  -- word sizes
  have hTf := hT.1
  have hMlf := (matListAt_length hM).2
  have hId : I * d + d ≤ d * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hIl)
    rwa [Nat.succ_mul] at this
  have hJd : J * d + d ≤ Tb.length * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hJl)
    rwa [Nat.succ_mul] at this
  have hZf := hZ.1
  have hqlt : ρ - eqs.length * Tb.length < mats.length * (Tb.length * d) + 0 := by
    have h₁ := Nat.div_add_mod (ρ - eqs.length * Tb.length) (Tb.length * d)
    rw [hB] at h₁
    have h₂ : (ρ - eqs.length * Tb.length) % (Tb.length * d) < Tb.length * d :=
      Nat.mod_lt _ hntd0
    have h₃ : (Tb.length * d) * B + (Tb.length * d) ≤ (Tb.length * d) * mats.length := by
      have := Nat.mul_le_mul_left (Tb.length * d) (Nat.succ_le_of_lt hBl)
      rwa [Nat.mul_succ] at this
    rw [Nat.mul_comm mats.length]
    omega
  have hmod := Nat.mod_lt (ρ - eqs.length * Tb.length) hntd0
  have f1 : Fits w (ρ - eqs.length * Tb.length) := hfit.of_le (by omega)
  have f2 : Fits w B := hfit.of_le (by omega)
  have f3 : Fits w ((ρ - eqs.length * Tb.length) % (Tb.length * d)) := hfit.of_le (by omega)
  have f4 : Fits w J := hfit.of_le (by omega)
  have f5 : Fits w I := hfit.of_le (by omega)
  have f6 : Fits w (pM + 2) := hfit.of_le (by omega)
  have f7 : Fits w (pM + 2 + B) := hfit.of_le (by omega)
  have f8 : Fits w (I * d) := hfit.of_le (by omega)
  have f9 : Fits w (PX + I * d) := hfit.of_le (by omega)
  have f10 : Fits w (pT + 2) := hfit.of_le (by omega)
  have f11 : Fits w (pT + 2 + J) := hfit.of_le (by omega)
  have f12 : Fits w (NTP + B) := hfit.of_le (by omega)
  have f13 : Fits w (J * d) := hfit.of_le (by omega)
  have f14 : Fits w (NV + J * d) := hfit.of_le (by omega)
  unfold commBranch
  wram_exec [hrho, hr1, hntd, hB, hdd, hJ, hI, hpm, htwo, hPX, hptb, hPT, hntp, hNV, hz, hbeta,
    hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 136, 107 ≤ r.val → r ≠ q → r ≠ b → r ≠ jj → r ≠ ii → r ≠ tm → r ≠ s →
      x₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : r ≠ cPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ cPt := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ cPv := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ cPz := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ cIi := fin_ne_of_lt hr (by decide)
    have n₆ : r ≠ cDd := fin_ne_of_lt hr (by decide)
    have n₇ : r ≠ cBeta := fin_ne_of_lt hr (by decide)
    have n₈ : r ≠ cHalf := fin_ne_of_lt hr (by decide)
    have n₉ : r ≠ cFr := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (CommRowW.exec hw (x₁.comap (natBank (k := 95) (n := 136) (by norm_num)))
    (d := d) (a := fun A => mats[B] ⟨I, hIl⟩ A) (t := Tb[J]) (v := mats[B] *ᵥ Tb[J]) (i := I)
    (f := F) (β := β) (ℓ := β) (VB := vB d β) (VL := vL d β)
    (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs cFr = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs cDd = d; subst hx₁; wram_simp [hdd])
    (by show x₁.regs cIi = I; subst hx₁; wram_simp)
    (by show PtrsAt w x₁.mem (x₁.regs cPa) _ F; rw [em₁]; subst hx₁; wram_simp; exact hrow)
    (by show PtrsAt w x₁.mem (x₁.regs cPt) _ F; rw [em₁]; subst hx₁; wram_simp; exact hpt)
    (by show PtrsAt w x₁.mem (x₁.regs cPv) _ F; rw [em₁]; subst hx₁; wram_simp; exact hpv)
    (by show RatAt w x₁.mem (x₁.regs cPz) 0 F; rw [em₁]; subst hx₁; wram_simp; exact hZ)
    hab had htb htd hvb hvd hfit)
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs cFr = F' := ⟨_, rfl⟩
  have hV₁' : VecAbove w y₁.mem F
      (commRow (fun A => mats[B] ⟨I, hIl⟩ A) Tb[J] (mats[B] *ᵥ Tb[J]) I) F F₁ := hF₁ ▸ hV₁
  have hlo₁' : F + d * d + 1 ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + CommRowW.alloc d β β (vB d β) (vL d β) := hF₁ ▸ hhi₁
  have k₁ : ∀ r : Fin 136, 107 ≤ r.val → r ≠ q → r ≠ b → r ≠ jj → r ≠ ii → r ≠ tm → r ≠ s →
      y₁.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr h₁ h₂ h₃ h₄ h₅ h₆]
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hV₁', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; exact hm₁ c hc, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  wram_simp
  exact k₁ r hr h₁ h₂ h₃ h₄ h₅ h₆


set_option maxHeartbeats 4000000 in
/-- **The new row into the list.** From the data `y₀` of the invariant after `ρ` rows (frontier
`F`) and the data `y` after the row `v = rows[ρ]` was written at `F`, the pointer cell `ρ`. -/
theorem tail_exec {w : ℕ} {d : ℕ} {eqs Tb : List (Vec d)} {mats : List (Mat d)}
    {f F0 F1 E ρ F : ℕ} {M : ℕ → ℕ} {x₁ y₀ : Data 136} (y : Data 136) {v : Vec (d * d)}
    (hy₀ : Inv2 w eqs Tb mats f F0 F1 E M x₁ ρ y₀) (hF : y₀.regs frontier = F)
    (hlt : ρ < nRows d eqs.length Tb.length mats.length)
    (hv : ((centEqs eqs Tb mats).map coefRow)[ρ]? = some v)
    (hlp : x₁.regs lp = f + 2) (hone : x₁.regs one = 1)
    (hF0 : f + 8 + nRows d eqs.length Tb.length mats.length + mats.length ≤ F0)
    (hF01 : F0 ≤ F1) (hs : y.regs s = F) (hV : VecAbove w y.mem F v F (y.regs frontier))
    (hlo : F ≤ y.regs frontier) (hhi : y.regs frontier ≤ F + E)
    (hm : ∀ c < F, y.mem c = y₀.mem c)
    (hk : ∀ r : Fin 136, 107 ≤ r.val → r ∉ loop2Regs → y.regs r = y₀.regs r)
    (hrho : y.regs rho = ρ) (hfit : Fits w (F + 1)) :
    ∃ y', ExecWithin w rowTail y y' 3 ∧ Inv2 w eqs Tb mats f F0 F1 E M x₁ (ρ + 1) y' ∧
      y'.regs rho = ρ + 1 := by
  obtain ⟨hfz, hF1y, hFy, hmem, hm0, hm1, hzc, hres, hrows⟩ := hy₀
  rw [hF] at hF1y hFy hrows
  set R := nRows d eqs.length Tb.length mats.length with hR
  have y_lp : y.regs lp = f + 2 := by
    rw [hk lp (by decide) (by decide), hfz lp (by decide) (by decide), hlp]
  have y_one : y.regs one = 1 := by
    rw [hk one (by decide) (by decide), hfz one (by decide) (by decide), hone]
  have hlen := length_centRows eqs Tb mats
  have hρr : ρ < ((centEqs eqs Tb mats).map coefRow).length := by rw [hlen]; exact hlt
  have hvρ : ((centEqs eqs Tb mats).map coefRow)[ρ] = v := by
    rw [List.getElem?_eq_getElem hρr] at hv; exact Option.some_injective _ hv
  have f1 : Fits w (f + 2 + ρ) := hfit.of_le (by omega)
  have f2 : Fits w (ρ + 1) := hfit.of_le (by omega)
  have hsE : (ρ + 1) * E = ρ * E + E := Nat.succ_mul _ _
  unfold rowTail
  wram_exec [y_lp, hrho, hs, y_one]
  refine ⟨⟨fun r hr hS => ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, ?_, ?_,
    ?_, fun k hk' => ?_, fun r' hr hr' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loop2Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS'
    wram_simp
    rw [hk r hr hS, hfz r hr hS]
  · have hne : c ≠ f + 2 + ρ := by omega
    wram_simp [hne]
    rw [hm c (by omega), hmem c hc]
  · have hne : f ≠ f + 2 + ρ := by omega
    wram_simp [hne]
    rw [hm f (by omega), hm0]
  · have hne : f + 1 ≠ f + 2 + ρ := by omega
    wram_simp [hne]
    rw [hm (f + 1) (by omega), hm1]
  · wram_simp
    refine hzc.frame fun c h₁ h₂ => ?_
    rw [Function.update_of_ne (by omega), hm c (by omega)]
  · have hne : f + 8 + R + k ≠ f + 2 + ρ := by omega
    wram_simp [hne]
    have hrk := (hres k hk').2.1.1
    rw [hm _ (by omega)]
    exact ((hres k hk').mono_mem fun c hc => hm c (by omega)).update_of_lt (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with hr'' | rfl
    · have hne : f + 2 + r' ≠ f + 2 + ρ := by omega
      wram_simp [hne]
      rw [hm _ (by omega)]
      exact ((((hrows r' hr hr'').mono_mem fun c hc => hm c hc).update_of_lt
        (by omega)).mono hlo)
    · wram_simp
      rw [hvρ]
      exact (hV.anti (by omega)).update_of_lt (by omega)


set_option maxHeartbeats 8000000 in
/-- **One row** of the loop over the rows. -/
theorem row_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {eqs Tb : List (Vec d)} {mats : List (Mat d)}
    {f F0 F1 β pE pT pM : ℕ} {M : ℕ → ℕ} {x₁ : Data 136}
    (he : VecListAt w M pE eqs.get f) (hT : VecListAt w M pT Tb.get f)
    (hM : IsoMat.MatListAt w M pM mats f)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hpe : x₁.regs pe = pE) (hptb : x₁.regs ptb = pT) (hpm : x₁.regs pm = pM)
    (hdd : x₁.regs dd = d) (hbeta : x₁.regs beta = radix w) (hhalf : x₁.regs half = w / 2)
    (hone : x₁.regs one = 1) (htwo : x₁.regs two = 2) (hnt : x₁.regs nt = Tb.length)
    (hr1 : x₁.regs r1 = eqs.length * Tb.length) (hntd : x₁.regs ntd = Tb.length * d)
    (hlp : x₁.regs lp = f + 2)
    (hz : x₁.regs z = f + 2 + nRows d eqs.length Tb.length mats.length)
    (hntp : x₁.regs ntp = f + 8 + nRows d eqs.length Tb.length mats.length)
    (hF0 : f + 8 + nRows d eqs.length Tb.length mats.length + mats.length ≤ F0)
    (hF01 : F0 ≤ F1)
    (hfit : Fits w (F1 + nRows d eqs.length Tb.length mats.length * rowAlloc d β))
    (y : Data 136) (hy : Inv2 w eqs Tb mats f F0 F1 (rowAlloc d β) M x₁ (y.regs rho) y)
    (hlt : y.regs rho < nRows d eqs.length Tb.length mats.length) :
    ∃ y', ExecWithin w rowBody y y' (rowTime d β) ∧
      Inv2 w eqs Tb mats f F0 F1 (rowAlloc d β) M x₁ (y.regs rho + 1) y' ∧
      y'.regs rho = y.regs rho + 1 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, y.regs rho = ρ := ⟨_, rfl⟩
  rw [hρ] at hy hlt ⊢
  have hy' := hy
  obtain ⟨hfz, hF1y, hFy, hmem, -, -, hzc, hres, -⟩ := hy'
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF1y hFy
  have rr : ∀ r : Fin 136, 107 ≤ r.val → r ∉ loop2Regs → y.regs r = x₁.regs r := hfz
  have y_pe : y.regs pe = pE := by rw [rr pe (by decide) (by decide), hpe]
  have y_ptb : y.regs ptb = pT := by rw [rr ptb (by decide) (by decide), hptb]
  have y_pm : y.regs pm = pM := by rw [rr pm (by decide) (by decide), hpm]
  have y_dd : y.regs dd = d := by rw [rr dd (by decide) (by decide), hdd]
  have y_beta : y.regs beta = radix w := by rw [rr beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [rr half (by decide) (by decide), hhalf]
  have y_two : y.regs two = 2 := by rw [rr two (by decide) (by decide), htwo]
  have y_nt : y.regs nt = Tb.length := by rw [rr nt (by decide) (by decide), hnt]
  have y_r1 : y.regs r1 = eqs.length * Tb.length := by rw [rr r1 (by decide) (by decide), hr1]
  have y_ntd : y.regs ntd = Tb.length * d := by rw [rr ntd (by decide) (by decide), hntd]
  have y_z : y.regs z = f + 2 + nRows d eqs.length Tb.length mats.length := by
    rw [rr z (by decide) (by decide), hz]
  have y_ntp : y.regs ntp = f + 8 + nRows d eqs.length Tb.length mats.length := by
    rw [rr ntp (by decide) (by decide), hntp]
  have he' : VecListAt w y.mem pE eqs.get f := VecListAt.mono_mem he hmem
  have hT' : VecListAt w y.mem pT Tb.get f := VecListAt.mono_mem hT hmem
  have hM' : IsoMat.MatListAt w y.mem pM mats f := VecListAt.mono_mem hM hmem
  have hZ : RatAt w y.mem (f + 2 + nRows d eqs.length Tb.length mats.length) 0 F :=
    hzc.ratAt hw (by omega)
  have hRA : (ρ + 1) * rowAlloc d β ≤ nRows d eqs.length Tb.length mats.length * rowAlloc d β :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (ρ + 1) * rowAlloc d β = ρ * rowAlloc d β + rowAlloc d β := Nat.succ_mul _ _
  have hra : rowAlloc d β = OuterRowW.alloc d β β + CommRowW.alloc d β β (vB d β) (vL d β) :=
    rfl
  rw [show rowTime d β = OuterRowW.time d β β + CommRowW.time d β β (vB d β) (vL d β) + 60
    from rfl]
  unfold rowBody
  by_cases hρ1 : ρ < eqs.length * Tb.length
  · have hnt0 : 0 < Tb.length := by
      rcases Nat.eq_zero_or_pos Tb.length with h | h
      · rw [h, Nat.mul_zero] at hρ1; omega
      · exact h
    have ha : ρ / Tb.length < eqs.length := (Nat.div_lt_iff_lt_mul hnt0).2 hρ1
    have hj : ρ % Tb.length < Tb.length := Nat.mod_lt _ hnt0
    have hv := getElem?_centRows_outer eqs Tb mats hρ1 ha hj
    wram_exec [hρ, y_r1, hρ1]
    refine WP.name fun y₀ hy₀ => ?_
    subst hy₀
    wram_call (outer_exec hw y₀ (eqs := eqs) (Tb := Tb) (f := f) (F := F) (β := β) (ρ := ρ)
      he' hT' (by omega) heb hTb hρ y_nt y_pe y_ptb y_dd y_beta y_half y_two hF ha hj
      (hfit.of_le (by omega))) with y₁ ⟨hs₁, hV₁, hlo₁, hhi₁, hm₁, hk₁⟩
    have hk₁' : ∀ r : Fin 136, 107 ≤ r.val → r ∉ loop2Regs → y₁.regs r = y₀.regs r := by
      intro r hr hS
      simp only [loop2Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS
      exact hk₁ r hr b₃ b₄ b₉ b₈ b₁
    have y₁rho : y₁.regs rho = ρ := by
      rw [hk₁ rho (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hρ]
    wram_call (tail_exec y₁ hy hF hlt hv hlp hone hF0 hF01 hs₁ hV₁ (by omega) (by omega)
      (fun c hc => hm₁ c hc) hk₁' y₁rho (hfit.of_le (by omega))) with y₂ ⟨hI₂, hrho₂⟩
    exact ⟨by omega, hI₂, hrho₂⟩
  · have hρ1' : eqs.length * Tb.length ≤ ρ := by omega
    have hρ'lt : ρ - eqs.length * Tb.length < mats.length * (Tb.length * d) := by
      unfold nRows at hlt; omega
    have hntd0 : 0 < Tb.length * d := by
      rcases Nat.eq_zero_or_pos (Tb.length * d) with h | h
      · rw [h, Nat.mul_zero] at hρ'lt; omega
      · exact h
    have hd0 : 0 < d := Nat.pos_of_mul_pos_left hntd0
    have hBl : (ρ - eqs.length * Tb.length) / (Tb.length * d) < mats.length :=
      (Nat.div_lt_iff_lt_mul hntd0).2 hρ'lt
    have hq : (ρ - eqs.length * Tb.length) % (Tb.length * d) < Tb.length * d :=
      Nat.mod_lt _ hntd0
    have hJl : (ρ - eqs.length * Tb.length) % (Tb.length * d) / d < Tb.length :=
      (Nat.div_lt_iff_lt_mul hd0).2 hq
    have hIl : (ρ - eqs.length * Tb.length) % (Tb.length * d) % d < d := Nat.mod_lt _ hd0
    have hv := getElem?_centRows_comm eqs Tb mats hBl hJl hIl
    rw [Nat.add_sub_cancel' hρ1'] at hv
    wram_exec [hρ, y_r1, hρ1]
    refine WP.name fun y₀ hy₀ => ?_
    subst hy₀
    wram_call (comm_exec hw y₀ (eqs := eqs) (Tb := Tb) (mats := mats) (f := f) (F := F)
      (F0 := F0) (F1 := F1) (β := β) (pM := pM) (pT := pT) (ρ := ρ)
      (NTP := f + 8 + nRows d eqs.length Tb.length mats.length)
      (Z := f + 2 + nRows d eqs.length Tb.length mats.length)
      hM' hT' (by omega) hMb hTb hres (by omega) hZ (by unfold nRows at hF0; omega)
      (by omega) hρ y_r1 y_ntd y_pm y_ptb y_ntp y_z y_dd y_beta y_half y_two hF rfl rfl rfl
      hBl hJl hIl (hfit.of_le (by omega))) with y₁ ⟨hs₁, hV₁, hlo₁, hhi₁, hm₁, hk₁⟩
    have hk₁' : ∀ r : Fin 136, 107 ≤ r.val → r ∉ loop2Regs → y₁.regs r = y₀.regs r := by
      intro r hr hS
      simp only [loop2Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS
      exact hk₁ r hr b₆ b₇ b₄ b₅ b₉ b₈ b₁
    have y₁rho : y₁.regs rho = ρ := by
      rw [hk₁ rho (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hρ]
    wram_call (tail_exec y₁ hy hF hlt hv hlp hone hF0 hF01 hs₁ hV₁ (by omega) (by omega)
      (fun c hc => hm₁ c hc) hk₁' y₁rho (hfit.of_le (by omega))) with y₂ ⟨hI₂, hrho₂⟩
    exact ⟨by omega, hI₂, hrho₂⟩


set_option maxHeartbeats 16000000 in
/-- **The coefficient rows of `centEqs eqs Tb mats` on the word RAM** (exactly
`(centEqs eqs Tb mats).map coefRow`, in the Level-F order). For `w ≥ 2`, lists `eqs`, `Tb` of
vectors of length `d` at `pe`, `ptb` (`VecListAt`) and a list `mats` of `d × d` matrices at `pm`
(`IsoMat.MatListAt`) below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`,
entries of at most `β` bits, and `f + alloc d |eqs| |Tb| |mats| β` fitting a word, the program
writes the list of rows at `f` (`VecListAt`; fresh rows, each above its address), leaves `f` in
`res`, within `time d |eqs| |Tb| |mats| β` instructions. Memory below `f` and the input registers
are unchanged. No oracle is called. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {d : ℕ} {eqs Tb : List (Vec d)}
    {mats : List (Mat d)} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f) (hT : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hM : IsoMat.MatListAt w x.mem (x.regs pm) mats f)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hfit : Fits w (f + alloc d eqs.length Tb.length mats.length β)) :
    ∃ y, ExecWithin w program x y (time d eqs.length Tb.length mats.length β) ∧
      y.regs res = f ∧
      VecListAt w y.mem f ((centEqs eqs Tb mats).map coefRow).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d eqs.length Tb.length mats.length β ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pe = x.regs pe ∧ y.regs ptb = x.regs ptb ∧ y.regs pm = x.regs pm ∧
      y.regs dd = d := by
  obtain ⟨pE, hpE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpE] at he ⊢
  rw [hpT] at hT ⊢
  rw [hpM] at hM ⊢
  obtain ⟨R, hR⟩ : ∃ R, nRows d eqs.length Tb.length mats.length = R := ⟨_, rfl⟩
  have hRdef : R = eqs.length * Tb.length + mats.length * (Tb.length * d) := by
    rw [← hR]
  have hen : x.mem pE = eqs.length := he.2.1
  have hTn : x.mem pT = Tb.length := hT.2.1
  obtain ⟨hMn, hMf⟩ := matListAt_length hM
  have hef := he.1
  have hTf := hT.1
  have hal : alloc d eqs.length Tb.length mats.length β =
      d * d + Tb.length * d + 8 + R + mats.length + mats.length * (ResVecW.alloc Tb.length d β β) + R * (rowAlloc d β) := by
    rw [← hR]; rfl
  have hti : time d eqs.length Tb.length mats.length β =
      mats.length * (ResVecW.time Tb.length d β β + 18) + R * (rowTime d β + 2) + 60 := by
    rw [← hR]; rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hR1 : eqs.length * Tb.length ≤ R := by omega
  have hR2 : mats.length * (Tb.length * d) ≤ R := by omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have f₁ : Fits w (d * d) := hfit.of_le (by omega)
  have f₂ : Fits w (eqs.length * Tb.length) := hfit.of_le (by omega)
  have f₃ : Fits w (Tb.length * d) := hfit.of_le (by omega)
  have f₄ : Fits w (mats.length * (Tb.length * d)) := hfit.of_le (by omega)
  have f₅ : Fits w (eqs.length * Tb.length + mats.length * (Tb.length * d)) :=
    hfit.of_le (by omega)
  have f₆ : Fits w (f + 2 + R + 6 + mats.length) := hfit.of_le (by omega)
  unfold program setup
  wram_exec [hpE, hen, hpT, hTn, hpM, hMn, hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  -- the data after the setup
  have x₀b : x₀.regs b = 0 := by subst hx₀; wram_simp
  have x₀pm : x₀.regs pm = pM := by subst hx₀; wram_simp [hpM]
  have x₀ptb : x₀.regs ptb = pT := by subst hx₀; wram_simp [hpT]
  have x₀pe : x₀.regs pe = pE := by subst hx₀; wram_simp [hpE]
  have x₀dd : x₀.regs dd = d := by subst hx₀; wram_simp [hdd]
  have x₀beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have x₀half : x₀.regs half = w / 2 := by subst hx₀; wram_simp [hhalf]
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have x₀nm : x₀.regs nm = mats.length := by subst hx₀; wram_simp [hpM, hMn]
  have x₀nt : x₀.regs nt = Tb.length := by subst hx₀; wram_simp [hpT, hTn]
  have x₀r1 : x₀.regs r1 = eqs.length * Tb.length := by subst hx₀; wram_simp [hpE, hen, hpT, hTn]
  have x₀ntd : x₀.regs ntd = Tb.length * d := by subst hx₀; wram_simp [hpT, hTn, hdd]
  have x₀nr : x₀.regs nr = R := by
    subst hx₀; wram_simp [hpE, hen, hpT, hTn, hpM, hMn, hdd]; omega
  have x₀res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have x₀lp : x₀.regs lp = f + 2 := by subst hx₀; wram_simp [hf]
  have x₀z : x₀.regs z = f + 2 + R := by
    subst hx₀; wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd]; omega
  have x₀ntp : x₀.regs ntp = f + 8 + R := by
    subst hx₀; wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd]; omega
  have x₀fr : x₀.regs frontier = f + 8 + R + mats.length := by
    subst hx₀; wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd]; omega
  have x₀mem : ∀ c, c < f ∨ (f + 1 < c ∧ c < f + 2 + R) ∨ f + 8 + R ≤ c →
      x₀.mem c = x.mem c := by
    intro c hc
    have n₁ : c ≠ f := by omega
    have n₂ : c ≠ f + 1 := by omega
    have n₃ : c ≠ f + 2 + R := by omega
    have n₄ : c ≠ f + 2 + R + 1 := by omega
    have n₅ : c ≠ f + 2 + R + 1 + 1 := by omega
    have n₆ : c ≠ f + 2 + R + 1 + 1 + 1 := by omega
    have n₇ : c ≠ f + 2 + R + 1 + 1 + 1 + 1 := by omega
    have n₈ : c ≠ f + 2 + R + 1 + 1 + 1 + 1 + 1 := by omega
    subst hx₀; wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd]
  have x₀f : x₀.mem f = R := by
    subst hx₀; wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd]; omega
  have x₀f1 : x₀.mem (f + 1) = d * d := by
    have n₁ : f + 1 ≠ f := by omega
    subst hx₀; wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd]
  have x₀Z : ZeroCells x₀.mem (f + 2 + R) := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (wram_simp [hf, hpE, hen, hpT, hTn, hpM, hMn, hdd, ← hRdef])
  have hI₀ : Inv1 w Tb mats f R (f + 8 + R + mats.length) (ResVecW.alloc Tb.length d β β) x.mem x₀ (x₀.regs b) x₀ := by
    rw [x₀b]
    refine ⟨fun _ _ _ => rfl, by rw [x₀fr], by rw [x₀fr]; omega, fun c hc => x₀mem c (Or.inl hc),
      x₀f, x₀f1, x₀Z, fun k hk hk0 => absurd hk0 (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := b) (limit := nm) (N := mats.length)
    (body := resBody) (T := ResVecW.time Tb.length d β β + 16)
    (Inv1 w Tb mats f R (f + 8 + R + mats.length) (ResVecW.alloc Tb.length d β β) x.mem x₀)
    (fun y hy => by rw [hy.1 nm (by decide) (by decide), x₀nm])
    (fun y hy hlt => res_step hw hM hT hMb hTb x₀pm x₀ptb x₀dd x₀beta x₀half x₀one x₀two x₀ntp
      rfl (hfit.of_le (by omega)) y hy hlt)
    (by rw [x₀b]; exact Nat.zero_le _) hI₀
  rw [x₀b, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hfz₁, hF0₁, hF₁, hmem₁, hm0₁, hm1₁, hzc₁, hres₁⟩ := hI₁
  obtain ⟨F1, hF1⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF1] at hF0₁ hF₁ hres₁
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have x₁rho : x₁.regs rho = 0 := by subst hx₁; wram_simp
  have x₁r : ∀ q : Fin 136, q ≠ rho → x₁.regs q = y₁.regs q := by
    intro q hq; subst hx₁; wram_simp [hq]
  have em₁ : x₁.mem = y₁.mem := by subst hx₁; rfl
  have k₁ : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → q ≠ rho → x₁.regs q = x₀.regs q :=
    fun q hq h₁ h₂ => by rw [x₁r q h₂, hfz₁ q hq h₁]
  have x₁pe : x₁.regs pe = pE := by rw [k₁ pe (by decide) (by decide) (by decide), x₀pe]
  have x₁ptb : x₁.regs ptb = pT := by rw [k₁ ptb (by decide) (by decide) (by decide), x₀ptb]
  have x₁pm : x₁.regs pm = pM := by rw [k₁ pm (by decide) (by decide) (by decide), x₀pm]
  have x₁dd : x₁.regs dd = d := by rw [k₁ dd (by decide) (by decide) (by decide), x₀dd]
  have x₁beta : x₁.regs beta = radix w := by
    rw [k₁ beta (by decide) (by decide) (by decide), x₀beta]
  have x₁half : x₁.regs half = w / 2 := by
    rw [k₁ half (by decide) (by decide) (by decide), x₀half]
  have x₁one : x₁.regs one = 1 := by rw [k₁ one (by decide) (by decide) (by decide), x₀one]
  have x₁two : x₁.regs two = 2 := by rw [k₁ two (by decide) (by decide) (by decide), x₀two]
  have x₁nt : x₁.regs nt = Tb.length := by rw [k₁ nt (by decide) (by decide) (by decide), x₀nt]
  have x₁r1 : x₁.regs r1 = eqs.length * Tb.length := by
    rw [k₁ r1 (by decide) (by decide) (by decide), x₀r1]
  have x₁ntd : x₁.regs ntd = Tb.length * d := by
    rw [k₁ ntd (by decide) (by decide) (by decide), x₀ntd]
  have x₁nr : x₁.regs nr = R := by rw [k₁ nr (by decide) (by decide) (by decide), x₀nr]
  have x₁res : x₁.regs res = f := by rw [k₁ res (by decide) (by decide) (by decide), x₀res]
  have x₁lp : x₁.regs lp = f + 2 := by rw [k₁ lp (by decide) (by decide) (by decide), x₀lp]
  have x₁z : x₁.regs z = f + 2 + R := by rw [k₁ z (by decide) (by decide) (by decide), x₀z]
  have x₁ntp : x₁.regs ntp = f + 8 + R := by
    rw [k₁ ntp (by decide) (by decide) (by decide), x₀ntp]
  have hI₂₀ : Inv2 w eqs Tb mats f (f + 8 + R + mats.length) F1 (rowAlloc d β) x.mem x₁ (x₁.regs rho) x₁ := by
    rw [x₁rho]
    refine ⟨fun _ _ _ => rfl, by rw [x₁r frontier (by decide), hF1],
      by rw [x₁r frontier (by decide), hF1]; omega, fun c hc => by rw [em₁]; exact hmem₁ c hc,
      by rw [em₁, hR]; exact hm0₁, by rw [em₁]; exact hm1₁, by rw [em₁, hR]; exact hzc₁,
      fun k hk => by rw [em₁, hR]; exact hres₁ k hk hk,
      fun r' hr hr' => absurd hr' (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := rho) (limit := nr) (N := R)
    (body := rowBody) (T := rowTime d β)
    (Inv2 w eqs Tb mats f (f + 8 + R + mats.length) F1 (rowAlloc d β) x.mem x₁)
    (fun y hy => by rw [hy.1 nr (by decide) (by decide), x₁nr])
    (fun y hy hlt => row_step hw he hT hM heb hTb hMb x₁pe x₁ptb x₁pm x₁dd x₁beta x₁half x₁one
      x₁two x₁nt x₁r1 x₁ntd x₁lp (by rw [hR]; exact x₁z) (by rw [hR]; exact x₁ntp)
      (by rw [hR]) hF0₁ (by rw [hR]; exact hfit.of_le (by omega)) y hy (by rw [hR]; exact hlt))
    (by rw [x₁rho]; exact Nat.zero_le _) hI₂₀
  rw [x₁rho, Nat.sub_zero] at hy₂
  obtain ⟨hfz₂, hF1₂, hF₂, hmem₂, hm0₂, hm1₂, -, -, hrows₂⟩ := hI₂
  have hlen := length_centRows eqs Tb mats
  have k₂ : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop2Regs → y₂.regs q = x₁.regs q := hfz₂
  have e₁ : mats.length * (ResVecW.time Tb.length d β β + 16 + 2) =
      mats.length * (ResVecW.time Tb.length d β β + 18) := by ring
  refine WP.of_execWithin hy₂ ⟨by omega, ?_, ⟨by rw [hlen]; omega, by rw [hm0₂, hlen, hR, hRdef],
    hm1₂, fun j => ?_⟩, by omega, by omega, hmem₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k₂ res (by decide) (by decide), x₁res]
  · have := (hrows₂ j j.2 (by have := j.2; omega)).2.1
    rw [List.get_eq_getElem]
    exact this
  · rw [k₂ beta (by decide) (by decide), x₁beta]
  · rw [k₂ half (by decide) (by decide), x₁half]
  · rw [k₂ pe (by decide) (by decide), x₁pe]
  · rw [k₂ ptb (by decide) (by decide), x₁ptb]
  · rw [k₂ pm (by decide) (by decide), x₁pm]
  · rw [k₂ dd (by decide) (by decide), x₁dd]


/-- **The coefficient rows of `centEqs` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 136 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d : ℕ} {eqs Tb : List (Vec d)} {mats : List (Mat d)} {f β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (hT : VecListAt w x.mem (x.regs (g ptb)) Tb.get f)
    (hM : IsoMat.MatListAt w x.mem (x.regs (g pm)) mats f)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hfit : Fits w (f + alloc d eqs.length Tb.length mats.length β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d eqs.length Tb.length mats.length β) ∧
      y.regs (g res) = f ∧
      VecListAt w y.mem f ((centEqs eqs Tb mats).map coefRow).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d eqs.length Tb.length mats.length β ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g ptb) = x.regs (g ptb) ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd he hT hM heb hTb hMb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end CentRowsW

/-- **Heights of the coefficient rows of `centEqs`**: entries of `eqs`, `Tb`, `mats` of at most `β`
bits give rows with entries of at most `centBits d β` bits. -/
theorem ratBits_centRows {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {eqs Tb : List (Vec d)}
    {mats : List (Mat d)} {β : ℕ}
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β) :
    ∀ v ∈ (centEqs eqs Tb mats).map coefRow, ∀ k, ratBits (v k) ≤ centBits d β := by
  rw [map_coefRow_centEqs]
  intro v hv k
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨r, hr, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    exact ratBits_outerRow hw (heb r hr) (hTb t ht) k
  · obtain ⟨n, hn, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨t, ht, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    have hnd : ∀ i j, ratDigits w (n i j) ≤ β := fun i j =>
      (GramRealizeW.ratDigits_le_ratBits hw _).trans (hMb n hn i j)
    have htd : ∀ j, ratDigits w (t j) ≤ β := fun j =>
      (GramRealizeW.ratDigits_le_ratBits hw _).trans (hTb t ht j)
    exact ratBits_commRow hw (fun A => hMb n hn i A) (hTb t ht)
      (fun j => (sizes_mulVec hw (hMb n hn) hnd (hTb t ht) htd j).1) i k

/-! ### `centBasis` on the word RAM -/

namespace CentBasisW

/-- `CentRowsW.pe` in the bank. -/
abbrev cPe : Fin 145 := 107
/-- `CentRowsW.ptb` in the bank. -/
abbrev cPtb : Fin 145 := 108
/-- `CentRowsW.pm` in the bank. -/
abbrev cPm : Fin 145 := 109
/-- `CentRowsW.dd` in the bank. -/
abbrev cDd : Fin 145 := 110
/-- `CentRowsW.beta` in the bank. -/
abbrev cBeta : Fin 145 := 111
/-- `CentRowsW.half` in the bank. -/
abbrev cHalf : Fin 145 := 112
/-- `CentRowsW.frontier` in the bank. -/
abbrev cFr : Fin 145 := 113
/-- `CentRowsW.res` in the bank. -/
abbrev cRes : Fin 145 := 114
/-- `EqsBasisW.pe` in the bank. -/
abbrev ePe : Fin 145 := 126
/-- `EqsBasisW.beta` in the bank. -/
abbrev eBeta : Fin 145 := 127
/-- `EqsBasisW.half` in the bank. -/
abbrev eHalf : Fin 145 := 128
/-- `EqsBasisW.frontier` in the bank. -/
abbrev eFr : Fin 145 := 129
/-- `EqsBasisW.res` in the bank. -/
abbrev eRes : Fin 145 := 130
/-- Input: the equations `eqs` of `T` (`VecListAt`; preserved). -/
abbrev pe : Fin 145 := 136
/-- Input: the basis `Tb` of `T` (`VecListAt`; preserved). -/
abbrev ptb : Fin 145 := 137
/-- Input: the matrices `mats` (`IsoMat.MatListAt`; preserved). -/
abbrev pm : Fin 145 := 138
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 145 := 139
/-- The radix (preserved). -/
abbrev beta : Fin 145 := 140
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 145 := 141
/-- The frontier. -/
abbrev frontier : Fin 145 := 142
/-- Output: the address of `centBasis eqs Tb mats` (`IsoMat.MatListAt`). -/
abbrev res : Fin 145 := 143
/-- The address of the coefficient rows. -/
abbrev prow : Fin 145 := 144

/-- **`centBasis eqs Tb mats`** ("compute `B = End_A(T)` by linear equations"): the coefficient
rows of `centEqs` (`CentRowsW`), then their kernel basis (`EqsBasisW`: `IsoRowTabW`, `IsoKerW`),
read as matrices (`map_flat_centBasis`). -/
def program : Code .standard 145 := ram[
  cPe ← pe; cPtb ← ptb; cPm ← pm; cDd ← dd; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪CentRowsW.program.rename (natBank (by norm_num))⟫;
  prow ← cRes; frontier ← cFr;
  ePe ← prow; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪EqsBasisW.program.rename (natBank (by norm_num))⟫;
  res ← eRes; frontier ← eFr ]

/-- The instruction bound. -/
def time (d ne nt nm β : ℕ) : ℕ :=
  CentRowsW.time d ne nt nm β + EqsBasisW.time (CentRowsW.nRows d ne nt nm) (d * d) (centBits d β) +
    30

/-- The cells allocated. -/
def alloc (d ne nt nm β : ℕ) : ℕ :=
  CentRowsW.alloc d ne nt nm β + EqsBasisW.alloc (CentRowsW.nRows d ne nt nm) (d * d) (centBits d β)

set_option maxHeartbeats 4000000 in
/-- **`centBasis eqs Tb mats` on the word RAM** (exactly the Level-F list, in its order). For
`w ≥ 2`, lists `eqs`, `Tb` of vectors of length `d` at `pe`, `ptb` (`VecListAt`) and a list `mats`
of `d × d` matrices at `pm` (`IsoMat.MatListAt`) below the frontier `f`, `d` in `dd`, the radix in
`beta`, `w / 2` in `half`, entries of at most `β` bits, and `f + alloc d |eqs| |Tb| |mats| β`
fitting a word, the program writes `centBasis eqs Tb mats` (`IsoMat.MatListAt`) at the address in
`res`, at or above `f`, within `time d |eqs| |Tb| |mats| β` instructions; the kernel computation
sees entries of at most `centBits d β` bits (`ratBits_centRows`). Memory below `f` and the input
registers are unchanged. No oracle is called. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 145) {d : ℕ} {eqs Tb : List (Vec d)}
    {mats : List (Mat d)} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f) (hT : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hM : IsoMat.MatListAt w x.mem (x.regs pm) mats f)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hfit : Fits w (f + alloc d eqs.length Tb.length mats.length β)) :
    ∃ y, ExecWithin w program x y (time d eqs.length Tb.length mats.length β) ∧
      f ≤ y.regs res ∧
      IsoMat.MatListAt w y.mem (y.regs res) (centBasis eqs Tb mats) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d eqs.length Tb.length mats.length β ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pe = x.regs pe ∧ y.regs ptb = x.regs ptb ∧ y.regs pm = x.regs pm ∧
      y.regs dd = d := by
  have hlen := length_centRows eqs Tb mats
  have hal : alloc d eqs.length Tb.length mats.length β =
      CentRowsW.alloc d eqs.length Tb.length mats.length β +
        EqsBasisW.alloc (CentRowsW.nRows d eqs.length Tb.length mats.length) (d * d)
          (centBits d β) := rfl
  have hti : time d eqs.length Tb.length mats.length β =
      CentRowsW.time d eqs.length Tb.length mats.length β +
        EqsBasisW.time (CentRowsW.nRows d eqs.length Tb.length mats.length) (d * d)
          (centBits d β) + 30 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hb := ratBits_centRows hw heb hTb hMb
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (CentRowsW.exec hw (x₁.comap (natBank (k := 136) (n := 145) (by norm_num)))
    (eqs := eqs) (Tb := Tb) (mats := mats) (f := f) (β := β)
    (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs cFr = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs cDd = d; subst hx₁; wram_simp [hdd])
    (by show VecListAt w x₁.mem (x₁.regs cPe) _ f; rw [em₁]; subst hx₁; wram_simp; exact he)
    (by show VecListAt w x₁.mem (x₁.regs cPtb) _ f; rw [em₁]; subst hx₁; wram_simp; exact hT)
    (by show IsoMat.MatListAt w x₁.mem (x₁.regs cPm) _ f; rw [em₁]; subst hx₁; wram_simp
        exact hM)
    heb hTb hMb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs cFr = F := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem f ((centEqs eqs Tb mats).map coefRow).get F₁ := hF₁ ▸ hV₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + CentRowsW.alloc d eqs.length Tb.length mats.length β := hF₁ ▸ hhi₁
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have k₁ : ∀ q : Fin 145, 136 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have hbb : ∀ v ∈ (centEqs eqs Tb mats).map coefRow, ∀ k,
      (v k).num.natAbs ≤ 2 ^ centBits d β ∧ (v k).den ≤ 2 ^ centBits d β := fun v hv k =>
    num_den_le_of_ratBits (hb v hv k)
  have hTE : EqsBasisW.time ((centEqs eqs Tb mats).map coefRow).length (d * d) (centBits d β) =
      EqsBasisW.time (CentRowsW.nRows d eqs.length Tb.length mats.length) (d * d)
        (centBits d β) := by rw [hlen]
  have hAE : EqsBasisW.alloc ((centEqs eqs Tb mats).map coefRow).length (d * d) (centBits d β) =
      EqsBasisW.alloc (CentRowsW.nRows d eqs.length Tb.length mats.length) (d * d)
        (centBits d β) := by rw [hlen]
  wram_exec [hres₁', hF₁, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (EqsBasisW.exec hw (x₂.comap (natBank (k := 132) (n := 145) (by norm_num)))
    (eqs := (centEqs eqs Tb mats).map coefRow) (b := centBits d β) (f := F₁)
    (by show x₂.regs eBeta = radix w; subst hx₂; wram_simp [y₁beta])
    (by show x₂.regs eHalf = w / 2; subst hx₂; wram_simp [y₁half])
    (by show x₂.regs eFr = F₁; subst hx₂; wram_simp [hF₁])
    (by show VecListAt w x₂.mem (x₂.regs ePe) _ F₁; rw [em₂]; subst hx₂; wram_simp [hres₁']
        exact hV₁')
    hbb (by rw [hAE]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hlo₂R, hK₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ r, y₂.regs eRes = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs eFr = F := ⟨_, rfl⟩
  have hK₂' : VecListAt w y₂.mem R₂ (eqsBasis ((centEqs eqs Tb mats).map coefRow)).get F₂ :=
    hR₂ ▸ hF₂ ▸ hK₂
  have hlo₂R' : F₁ ≤ R₂ := hR₂ ▸ hlo₂R
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + EqsBasisW.alloc ((centEqs eqs Tb mats).map coefRow).length (d * d)
      (centBits d β) := hF₂ ▸ hhi₂
  rw [hAE] at hhi₂'
  have hm₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have k₂ : ∀ q : Fin 145, 132 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  wram_exec [hR₂, hF₂]
  refine ⟨by wram_simp; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    show VecListAt w _ R₂ ((centBasis eqs Tb mats).map (flatEquiv d)).get F₂
    rw [map_flat_centBasis]
    exact hK₂'
  · wram_simp; rw [hm₂ c (by omega), hm₁ c hc]
  · wram_simp; rw [k₂ beta (by decide)]; subst hx₂; wram_simp [y₁beta]
  · wram_simp; rw [k₂ half (by decide)]; subst hx₂; wram_simp [y₁half]
  · wram_simp; rw [k₂ pe (by decide)]; subst hx₂; wram_simp
    rw [k₁ pe (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ ptb (by decide)]; subst hx₂; wram_simp
    rw [k₁ ptb (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ pm (by decide)]; subst hx₂; wram_simp
    rw [k₁ pm (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ dd (by decide)]; subst hx₂; wram_simp
    rw [k₁ dd (by decide)]; subst hx₁; wram_simp [hdd]

/-- **`centBasis eqs Tb mats` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 145 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d : ℕ} {eqs Tb : List (Vec d)} {mats : List (Mat d)} {f β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (hT : VecListAt w x.mem (x.regs (g ptb)) Tb.get f)
    (hM : IsoMat.MatListAt w x.mem (x.regs (g pm)) mats f)
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β)
    (hfit : Fits w (f + alloc d eqs.length Tb.length mats.length β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d eqs.length Tb.length mats.length β) ∧
      f ≤ y.regs (g res) ∧
      IsoMat.MatListAt w y.mem (y.regs (g res)) (centBasis eqs Tb mats) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d eqs.length Tb.length mats.length β ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g ptb) = x.regs (g ptb) ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd he hT hM heb hTb hMb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end CentBasisW

/-! ### The product of the selected summand equations -/

/-- **Heights of `IsoSum.sumMat`** (from those of the factors `fᵢ(z)`, `IsoSumBasisW.word_bounds`). -/
theorem sumMat_bounds {d : ℕ} {z : Mat d} {L : List (List ℤ)} (I : Finset (Fin L.length))
    {DE NE : ℕ} (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE) (r s : Fin d) :
    ((IsoSum.sumMat L z I) r s).num.natAbs ≤ 2 ^ IsoAlg.wordBits d DE NE L.length ∧
      ((IsoSum.sumMat L z I) r s).den ≤ 2 ^ IsoAlg.wordBits d DE NE L.length := by
  rw [← IsoSum.partProd_length]
  exact IsoSumBasisW.word_bounds hDE hE (IsoSum.isWord_partProd L z I L.length) le_rfl r s

namespace IsoSumMatW

/-- `IsoIdW.dd` in the bank (as in `IsoSumBasisW`). -/
abbrev idDd : Fin 149 := 0
/-- `IsoIdW.frontier` in the bank. -/
abbrev idFrontier : Fin 149 := 1
/-- `IsoIdW.res` in the bank. -/
abbrev idRes : Fin 149 := 2
/-- The address of the factor list (`IntListListAt`; preserved). -/
abbrev pL : Fin 149 := 134
/-- The address of the flattened matrix `z` (preserved). -/
abbrev pz : Fin 149 := 135
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 149 := 136
/-- The radix (preserved). -/
abbrev beta : Fin 149 := 137
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 149 := 138
/-- The frontier. -/
abbrev frontier : Fin 149 := 139
/-- The result: the address of the product. -/
abbrev res : Fin 149 := 140
/-- The address of the flags of the selection (`WordsAt`; preserved). -/
abbrev pI : Fin 149 := 141
/-- The number of factors. -/
abbrev nf : Fin 149 := 142
/-- The index of the factor. -/
abbrev kk : Fin 149 := 143
/-- The address of the partial product. -/
abbrev pP : Fin 149 := 144
/-- Constant one. -/
abbrev one : Fin 149 := 146

/-- **The product `Π_{i ∈ I} fᵢ(z)`** (`IsoSum.sumMat`; the part of `IsoSumBasisW` before its kernel
call, with the same register file and loop body). -/
def program : Code .standard 149 := ram[
  one ← #1; nf ← *pL; idDd ← dd; idFrontier ← frontier;
  ⟪IsoIdW.program.rename (natBank (by norm_num))⟫;
  pP ← idRes; frontier ← idFrontier; kk ← #0;
  while kk < nf do [ ⟪IsoSumBasisW.body⟫ ];
  res ← pP ]

/-- The instruction bound, for `m` factors (as `IsoSumBasisW.time` without the kernel). -/
def time (d m n b bP : ℕ) : ℕ := IsoIdW.time d + m * (IsoSumBasisW.mulTime d n b bP + 8) + 20

/-- The cells allocated at the frontier. -/
def alloc (d m n b bP : ℕ) : ℕ := IsoIdW.alloc d + m * IsoSumBasisW.mulAlloc d n b bP

set_option maxHeartbeats 4000000 in
/-- **The product of the selected factors on the word RAM** (`IsoSum.sumMat L z I`, for
`L = minpolyFactors F z` the matrix of `summandSumBasisAt`, and `BalancedSplitF.sumMat` through
`sumMat_eq_isoSum`). Hypotheses as for `IsoSumBasisW.exec`; the product is written (flattened,
`VecAt`) at the address in `res`, at or above `f`, within `time d |L| n b bP` instructions
(`bP = wordBits d DE NE |L|`). Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 149) {d : ℕ} {z : Mat d} {L : List (List ℤ)}
    {I : Finset (Fin L.length)} {n b DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs pL) L f)
    (hI : WordsAt x.mem (x.regs pI) (IsoSum.flagList L I) f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hfit : Fits w (f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length))) :
    ∃ y, ExecWithin w program x y (time d L.length n b (IsoAlg.wordBits d DE NE L.length)) ∧
      VecAt w y.mem (y.regs res) (flatEquiv d (IsoSum.sumMat L z I)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pL = x.regs pL ∧ y.regs pz = x.regs pz ∧ y.regs pI = x.regs pI ∧
      y.regs dd = d := by
  obtain ⟨pL₀, hpL₀⟩ : ∃ p, x.regs pL = p := ⟨_, rfl⟩
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  obtain ⟨pI₀, hpI₀⟩ : ∃ p, x.regs pI = p := ⟨_, rfl⟩
  rw [hpL₀] at hL ⊢
  rw [hpZ] at hz ⊢
  rw [hpI₀] at hI ⊢
  obtain ⟨bP, hbP⟩ : ∃ v, IsoAlg.wordBits d DE NE L.length = v := ⟨_, rfl⟩
  rw [hbP] at hfit ⊢
  have hal : alloc d L.length n b bP =
      IsoIdW.alloc d + L.length * IsoSumBasisW.mulAlloc d n b bP := rfl
  have hti : time d L.length n b bP =
      IsoIdW.time d + L.length * (IsoSumBasisW.mulTime d n b bP + 8) + 20 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hlen₀ : x.mem pL₀ = L.length := hL.2.1
  have h1 : Fits w 1 := hfit.of_le (by unfold IsoIdW.alloc; omega)
  unfold program
  wram_exec [hpL₀, hlen₀, hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoIdW.exec hw (x₁.comap (natBank (k := 14) (n := 149) (by norm_num))) (d := d)
    (F := f) (by show x₁.regs idDd = d; subst hx₁; wram_simp [hdd])
    (by show x₁.regs idFrontier = f; subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs idRes = f + 11 := hres₁
  have hF₁ : y₁.regs idFrontier = f + IsoIdW.alloc d := hfr₁
  have hV₁' : VecAt w y₁.mem (f + 11) (flatEquiv d (1 : Mat d)) (f + IsoIdW.alloc d) :=
    (hF₁ ▸ hV₁).2.1
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 149, 134 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ one → q ≠ nf → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨c₁, c₂, -⟩ := IsoSumBasisW.bank_ne hq
      rw [g₁ q hq]; subst hx₁; wram_simp
  have k₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp
  have k₁nf : y₁.regs nf = L.length := by rw [g₁ nf (by decide)]; subst hx₁; wram_simp
  set F₀ := f + IsoIdW.alloc d with hF₀def
  wram_exec [hr₁, hF₁]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = y₁.mem := by subst hx₀; rfl
  have x₀kk : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have x₀r : ∀ q : Fin 149, 134 ≤ q.val → q ≠ pP → q ≠ frontier → q ≠ kk →
      x₀.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃; subst hx₀; wram_simp
  have x₀fr : x₀.regs frontier = F₀ := by subst hx₀; wram_simp
  have x₀pP : x₀.regs pP = f + 11 := by subst hx₀; wram_simp
  have hx₀ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ pP → q ≠ frontier → q ≠ kk → q ≠ one →
      q ≠ nf → x₀.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [x₀r q hq h₁ h₂ h₃, k₁ q hq h₄ h₅]
  have hM₀ : ∀ a < F₀, x₀.mem a = y₁.mem a := fun a _ => by rw [em₀]
  have hI₀ : IsoSumBasisW.Inv w z L I F₀ (IsoSumBasisW.mulAlloc d n b bP) y₁.mem x₀
      (x₀.regs kk) x₀ := by
    rw [x₀kk]
    refine ⟨fun _ _ _ => rfl, by rw [x₀fr], by rw [x₀fr]; omega, hM₀, ?_⟩
    rw [x₀pP, x₀fr, IsoSum.partProd_zero, em₀]
    exact hV₁'
  have hz₀ : VecAt w y₁.mem pZ (flatEquiv d z) F₀ := (hz.mono_mem fun a ha => hm₁ a ha).mono
    (by omega)
  have hL₀ : IntListListAt w y₁.mem pL₀ L F₀ :=
    IsoSum.intListListAt_mono (hL.mono_mem fun a ha => hm₁ a ha) (by omega)
  have hW₀ : WordsAt y₁.mem pI₀ (IsoSum.flagList L I) F₀ :=
    ⟨by have := hI.1; omega, fun a ha => by rw [hm₁ _ (by have := hI.1; omega)]; exact hI.2 a ha⟩
  obtain ⟨y, hy, hIy, hkky⟩ := ExecWithin.loop_count (index := kk) (limit := nf) (N := L.length)
    (body := ram[ ⟪IsoSumBasisW.body⟫ ])
    (IsoSumBasisW.Inv w z L I F₀ (IsoSumBasisW.mulAlloc d n b bP) y₁.mem x₀)
    (fun y hy => by
      rw [hy.1 nf (by decide) (by decide), x₀r nf (by decide) (by decide) (by decide)
        (by decide), k₁nf])
    (IsoSumBasisW.body_step hw (pL₀ := pL₀) (pZ := pZ) (pI₀ := pI₀) (M₀ := y₁.mem) (x₀ := x₀)
      hbP hz₀ hL₀ hW₀ hlen hbits hcoef hDE hE
      (by rw [hx₀ pL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpL₀])
      (by rw [hx₀ pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpZ])
      (by rw [hx₀ pI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpI₀])
      (by rw [hx₀ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hdd])
      (by rw [hx₀ beta (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hbeta])
      (by rw [hx₀ half (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hhalf])
      (by rw [x₀r one (by decide) (by decide) (by decide) (by decide), k₁one])
      (hfit.of_le (by omega)))
    (by rw [x₀kk]; exact Nat.zero_le _) hI₀
  rw [x₀kk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hFy₀, hFy, hMy, hPy⟩ := hIy
  obtain ⟨R, hR⟩ : ∃ R, y.regs frontier = R := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y.regs pP = p := ⟨_, rfl⟩
  rw [hR] at hFy₀ hFy hPy
  rw [hPP, IsoSum.partProd_length] at hPy
  have ry : ∀ q : Fin 149, 134 ≤ q.val → q ∉ IsoSumBasisW.loopRegs → q ≠ one → q ≠ nf →
      y.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    have h₁' := h₁
    simp only [IsoSumBasisW.loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h₁'
    obtain ⟨b₁, b₂, b₃, -⟩ := h₁'
    rw [hfz q hq h₁, hx₀ q hq b₃ b₁ b₂ h₂ h₃]
  have hT8 : L.length * (IsoSumBasisW.mulTime d n b bP + 6 + 2) =
      L.length * (IsoSumBasisW.mulTime d n b bP + 8) := by ring
  wram_exec [hPP]
  refine ⟨by wram_simp; rw [hR]; exact hPy, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hMy a (by omega), hm₁ a ha]
  · wram_simp; rw [ry beta (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [ry half (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [ry pL (by decide) (by decide) (by decide) (by decide), hpL₀]
  · wram_simp; rw [ry pz (by decide) (by decide) (by decide) (by decide), hpZ]
  · wram_simp; rw [ry pI (by decide) (by decide) (by decide) (by decide), hpI₀]
  · wram_simp; rw [ry dd (by decide) (by decide) (by decide) (by decide), hdd]

/-- **The product of the selected factors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 149 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {z : Mat d} {L : List (List ℤ)} {I : Finset (Fin L.length)}
    {n b DE NE f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs (g pL)) L f)
    (hI : WordsAt x.mem (x.regs (g pI)) (IsoSum.flagList L I) f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hfit : Fits w (f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time d L.length n b (IsoAlg.wordBits d DE NE L.length)) ∧
      VecAt w y.mem (y.regs (g res)) (flatEquiv d (IsoSum.sumMat L z I)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pL) = x.regs (g pL) ∧ y.regs (g pz) = x.regs (g pz) ∧
      y.regs (g pI) = x.regs (g pI) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hz hL hI hlen hbits hcoef hDE hE hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoSumMatW

/-! ### Appending the rows of a matrix to a list of equations -/

/-- The number of rows of a matrix. -/
theorem length_rowsOf {d : ℕ} (A : Mat d) : (rowsOf A).length = d := List.length_ofFn

/-- The entries `j < |eqs|` of `eqs ++ rowsOf A`. -/
theorem get_append_rowsOf_left {d : ℕ} (eqs : List (Vec d)) (A : Mat d)
    (j : Fin (eqs ++ rowsOf A).length) (hj : (j : ℕ) < eqs.length) :
    (eqs ++ rowsOf A).get j = eqs[(j : ℕ)] := by
  rw [List.get_eq_getElem, List.getElem_append_left hj]

/-- The entries `j ≥ |eqs|` of `eqs ++ rowsOf A`: the rows of `A`. -/
theorem get_append_rowsOf_right {d : ℕ} (eqs : List (Vec d)) (A : Mat d)
    (j : Fin (eqs ++ rowsOf A).length) (hj : eqs.length ≤ j) (hi : (j : ℕ) - eqs.length < d) :
    (eqs ++ rowsOf A).get j = A ⟨j - eqs.length, hi⟩ := by
  rw [List.get_eq_getElem, List.getElem_append_right hj]
  simp [rowsOf]

namespace AppendRowsW

open ArrayCopy

/-- `ArrayCopy.src` in the bank. -/
abbrev aSrc : Fin 22 := 0
/-- `ArrayCopy.dst` in the bank. -/
abbrev aDst : Fin 22 := 1
/-- `ArrayCopy.len` in the bank. -/
abbrev aLen : Fin 22 := 2
/-- Input: the equations `eqs` (`VecListAt`; preserved). -/
abbrev pe : Fin 22 := 7
/-- Input: the flattened matrix `A` (`VecAt`; preserved). -/
abbrev pa : Fin 22 := 8
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 22 := 9
/-- The frontier. -/
abbrev frontier : Fin 22 := 10
/-- The result: the address of `eqs ++ rowsOf A`, the initial frontier. -/
abbrev res : Fin 22 := 11
/-- Constant one. -/
abbrev one : Fin 22 := 12
/-- Constant two. -/
abbrev two : Fin 22 := 13
/-- `|eqs|`. -/
abbrev ne : Fin 22 := 14
/-- The pointer cells of the rows in the list. -/
abbrev lst : Fin 22 := 15
/-- The first row. -/
abbrev base : Fin 22 := 16
/-- `d + 1`. -/
abbrev d1 : Fin 22 := 17
/-- The row index. -/
abbrev i : Fin 22 := 18
/-- The address of the row. -/
abbrev q : Fin 22 := 19
/-- Scratch. -/
abbrev s : Fin 22 := 20
/-- Scratch. -/
abbrev t : Fin 22 := 21

/-- Row `i`: its length cell, a copy of the `d` pointers of the row `i` of `A` (`ArrayCopy`),
and its address in the list. -/
def rowBody : Code .standard 22 := ram[
  t ← i * d1; q ← base + t;
  s ← lst + i; *s ← q;
  *q ← dd;
  t ← i * dd; t ← pa + t; aSrc ← t + one; aDst ← q + one; aLen ← dd;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  i ← i + one ]

/-- **The list `eqs ++ rowsOf A`** at the frontier: the header `|eqs| + d, d`, a copy of the
pointers of `eqs` (`ArrayCopy`), the pointers of the rows, then the rows (each a length cell and a
copy of the pointers of a row of `A`). The entries are shared with `eqs` and `A`. -/
def program : Code .standard 22 := ram[
  one ← #1; two ← #2; ne ← *pe; t ← ne + dd; res ← frontier; *res ← t; s ← res + one;
  *s ← dd;
  aSrc ← pe + two; aDst ← res + two; aLen ← ne;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  lst ← res + two; lst ← lst + ne; base ← lst + dd; d1 ← dd + one; i ← #0;
  while i < dd do [ ⟪rowBody⟫ ];
  t ← dd * d1; t ← base + t; frontier ← t ]

/-- The instruction bound. -/
def time (ne d : ℕ) : ℕ := 7 * ne + d * (7 * d + 19) + 40

/-- The cells allocated. -/
def alloc (ne d : ℕ) : ℕ := 2 + ne + d + d * (d + 1)

/-- The invariant of the loop after `i₀` rows. -/
def Inv (x : Data 22) (f n d : ℕ) (i₀ : ℕ) (y : Data 22) : Prop :=
  y.regs pe = x.regs pe ∧ y.regs pa = x.regs pa ∧ y.regs dd = d ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs lst = f + 2 + n ∧ y.regs base = f + 2 + n + d ∧
    y.regs d1 = d + 1 ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = n + d ∧ y.mem (f + 1) = d ∧
    (∀ j < n, y.mem (f + 2 + j) = x.mem (x.regs pe + 2 + j)) ∧
    (∀ c, f + 2 + n + d + i₀ * (d + 1) ≤ c → y.mem c = x.mem c) ∧
    ∀ k < i₀, y.mem (f + 2 + n + k) = f + 2 + n + d + k * (d + 1) ∧
      y.mem (f + 2 + n + d + k * (d + 1)) = d ∧
      ∀ e < d, y.mem (f + 2 + n + d + k * (d + 1) + 1 + e) = x.mem (x.regs pa + 1 + (k * d + e))

set_option maxHeartbeats 2000000 in
/-- **One row.** -/
theorem row_step {w : ℕ} (x : Data 22) {f n d : ℕ} (hpa : x.regs pa + d * d < f)
    (hfit : Fits w (f + alloc n d)) (y : Data 22) (hy : Inv x f n d (y.regs i) y)
    (hlt : y.regs i < d) :
    ∃ z, ExecWithin w rowBody y z (7 * d + 17) ∧ Inv x f n d (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pe, g_pa, g_dd, g_res, g_one, g_lst, g_base, g_d1, hmem, hm0, hm1, hcp, hhigh,
    hrows⟩ := hy
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hpa g_pa hrows
  have hal : alloc n d = 2 + n + d + d * (d + 1) := rfl
  have hid1 : (i₀ + 1) * (d + 1) ≤ d * (d + 1) := Nat.mul_le_mul_right _ hlt
  have hsd : (i₀ + 1) * (d + 1) = i₀ * (d + 1) + (d + 1) := Nat.succ_mul _ _
  have hid : (i₀ + 1) * d ≤ d * d := Nat.mul_le_mul_right _ hlt
  have hsd' : (i₀ + 1) * d = i₀ * d + d := Nat.succ_mul _ _
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (i₀ * (d + 1)) := hfit.of_le (by omega)
  have f3 : Fits w (f + 2 + n + d + i₀ * (d + 1)) := hfit.of_le (by omega)
  have f4 : Fits w (f + 2 + n + i₀) := hfit.of_le (by omega)
  have f5 : Fits w (i₀ * d) := hfit.of_le (by omega)
  have f6 : Fits w (PA + i₀ * d) := hfit.of_le (by omega)
  have f7 : Fits w (PA + i₀ * d + 1) := hfit.of_le (by omega)
  have f8 : Fits w ((f + 2 + n + d + i₀ * (d + 1)) + 1) := hfit.of_le (by omega)
  have f9 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hi, g_d1, g_base, g_lst, g_dd, g_pa, g_one]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁s : x₁.regs aSrc = PA + i₀ * d + 1 := by subst hx₁; wram_simp
  have x₁d : x₁.regs aDst = (f + 2 + n + d + i₀ * (d + 1)) + 1 := by subst hx₁; wram_simp
  have x₁l : x₁.regs aLen = d := by subst hx₁; wram_simp [g_dd]
  have x₁m : ∀ c, c ≠ f + 2 + n + i₀ → c ≠ (f + 2 + n + d + i₀ * (d + 1)) → x₁.mem c = y.mem c := by
    intro c h₁ h₂; subst hx₁; wram_simp [h₁, h₂]
  have x₁L : x₁.mem (f + 2 + n + i₀) = (f + 2 + n + d + i₀ * (d + 1)) := by
    have hne : f + 2 + n + i₀ ≠ (f + 2 + n + d + i₀ * (d + 1)) := by omega
    subst hx₁; wram_simp [hne]
  have x₁Q : x₁.mem (f + 2 + n + d + i₀ * (d + 1)) = d := by subst hx₁; wram_simp [g_dd]
  wram_call (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 22) (by norm_num))) f1
    (by show Fits w (x₁.regs aSrc + x₁.regs aLen); rw [x₁s, x₁l]; exact hfit.of_le (by omega))
    (by show Fits w (x₁.regs aDst + x₁.regs aLen); rw [x₁d, x₁l]; exact hfit.of_le (by omega))
    (by show x₁.regs aSrc + x₁.regs aLen ≤ x₁.regs aDst; rw [x₁s, x₁l, x₁d]; omega))
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, -, -, -⟩, hout₁⟩
  have hm₁' : y₁.mem = copyPrefix x₁.mem (PA + i₀ * d + 1) ((f + 2 + n + d + i₀ * (d + 1)) + 1) d := by
    rw [hm₁]; show copyPrefix x₁.mem (x₁.regs aSrc) (x₁.regs aDst) (x₁.regs aLen) = _
    rw [x₁s, x₁d, x₁l]
  have k₁ : ∀ r : Fin 22, 7 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have hout : ∀ c, ¬ ((f + 2 + n + d + i₀ * (d + 1)) + 1 ≤ c ∧ c < (f + 2 + n + d + i₀ * (d + 1)) + 1 + d) → y₁.mem c = x₁.mem c := fun c hc => by
    rw [hm₁', copyPrefix_outside hc]
  have y₁i : y₁.regs i = i₀ := by rw [k₁ i (by decide)]; subst hx₁; wram_simp [hi]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [g_one]
  have x₁l' : x₁.regs (natBank (k := 7) (n := 22) (by norm_num) ArrayCopy.len) = d := x₁l
  wram_exec [y₁i, y₁one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, fun j hj => ?_,
    fun c hc => ?_, fun k hk => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₁ pe (by decide)]; subst hx₁; wram_simp [g_pe]
  · wram_simp; rw [k₁ pa (by decide)]; subst hx₁; wram_simp [g_pa, hPA]
  · wram_simp; rw [k₁ dd (by decide)]; subst hx₁; wram_simp [g_dd]
  · wram_simp; rw [k₁ res (by decide)]; subst hx₁; wram_simp [g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₁ lst (by decide)]; subst hx₁; wram_simp [g_lst]
  · wram_simp; rw [k₁ base (by decide)]; subst hx₁; wram_simp [g_base]
  · wram_simp; rw [k₁ d1 (by decide)]; subst hx₁; wram_simp [g_d1]
  · wram_simp
    rw [hout c (by omega), x₁m c (by omega) (by omega), hmem c hc]
  · wram_simp
    rw [hout f (by omega), x₁m f (by omega) (by omega), hm0]
  · wram_simp
    rw [hout (f + 1) (by omega), x₁m (f + 1) (by omega) (by omega), hm1]
  · wram_simp
    rw [hout _ (by omega), x₁m _ (by omega) (by omega), hcp j hj]
  · wram_simp
    rw [hout c (by omega), x₁m c (by omega) (by omega), hhigh c (by omega)]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · obtain ⟨h₁, h₂, h₃⟩ := hrows k hk'
      have hkd : (k + 1) * (d + 1) ≤ i₀ * (d + 1) := Nat.mul_le_mul_right _ hk'
      have hskd : (k + 1) * (d + 1) = k * (d + 1) + (d + 1) := Nat.succ_mul _ _
      refine ⟨?_, ?_, fun e he => ?_⟩
      · wram_simp
        rw [hout _ (by omega), x₁m _ (by omega) (by omega), h₁]
      · wram_simp
        rw [hout _ (by omega), x₁m _ (by omega) (by omega), h₂]
      · wram_simp
        rw [hout _ (by omega), x₁m _ (by omega) (by omega), h₃ e he, hPA]
    · refine ⟨?_, ?_, fun e he => ?_⟩
      · wram_simp
        rw [hout _ (by omega), x₁L]
      · wram_simp
        rw [hout _ (by omega), x₁Q]
      · wram_simp
        rw [hm₁', copyPrefix_read he, x₁m _ (by omega) (by omega), hmem _ (by omega), hPA]
        congr 1
        omega


set_option maxHeartbeats 4000000 in
/-- **The list `eqs ++ rowsOf A` on the word RAM.** For a list `eqs` of vectors of length `d` at
`pe` (`VecListAt`) and a `d × d` matrix `A` flattened at `pa` (`VecAt`), below the frontier `f`,
`d` in `dd`, and `f + alloc |eqs| d` fitting a word, the program writes `eqs ++ rowsOf A` at `f`
(`VecListAt`; the vectors of `eqs` and the entries of `A` are shared), leaves `f` in `res` and
sets the frontier to `f + alloc |eqs| d`, within `time |eqs| d` instructions. Memory below `f` and
the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 22) {d : ℕ} {eqs : List (Vec d)} {A : Mat d} {f : ℕ}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (hA : VecAt w x.mem (x.regs pa) (flatEquiv d A) f)
    (hfit : Fits w (f + alloc eqs.length d)) :
    ∃ y, ExecWithin w program x y (time eqs.length d) ∧ y.regs res = f ∧
      VecListAt w y.mem f (eqs ++ rowsOf A).get (y.regs frontier) ∧
      y.regs frontier = f + alloc eqs.length d ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pe = x.regs pe ∧ y.regs pa = x.regs pa ∧ y.regs dd = d := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPA] at hA
  have he' := he
  obtain ⟨hef, hen, hek, heV⟩ := he'
  have hAf := hA.1
  have hal : alloc eqs.length d = 2 + eqs.length + d + d * (d + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have f₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have f₃ : Fits w (PE + 2) := hfit.of_le (by omega)
  have f₄ : Fits w (eqs.length + d) := hfit.of_le (by omega)
  have f₅ : Fits w (f + 2 + eqs.length) := hfit.of_le (by omega)
  have f₆ : Fits w (f + 2 + eqs.length + d) := hfit.of_le (by omega)
  have f₇ : Fits w (d + 1) := hfit.of_le (by omega)
  have f₈ : Fits w (d * (d + 1)) := hfit.of_le (by omega)
  have f₉ : Fits w (f + 2 + eqs.length + d + d * (d + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPE, hen, hdd]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨m₁f, m₁f1, m₁lo, x₁s, x₁d, x₁l⟩ : x₁.mem f = eqs.length + d ∧ x₁.mem (f + 1) = d ∧
      (∀ c, c ≠ f → c ≠ f + 1 → x₁.mem c = x.mem c) ∧ x₁.regs aSrc = PE + 2 ∧
      x₁.regs aDst = f + 2 ∧ x₁.regs aLen = eqs.length := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, fun c h₁ h₂ => by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  wram_call (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 22) (by norm_num))) h1
    (by show Fits w (x₁.regs aSrc + x₁.regs aLen); rw [x₁s, x₁l]; exact hfit.of_le (by omega))
    (by show Fits w (x₁.regs aDst + x₁.regs aLen); rw [x₁d, x₁l]; exact f₅)
    (by show x₁.regs aSrc + x₁.regs aLen ≤ x₁.regs aDst; rw [x₁s, x₁l, x₁d]; omega))
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, -, -, -⟩, hout₁⟩
  have hm₁' : y₁.mem = copyPrefix x₁.mem (PE + 2) (f + 2) eqs.length := by
    rw [hm₁]; show copyPrefix x₁.mem (x₁.regs aSrc) (x₁.regs aDst) (x₁.regs aLen) = _
    rw [x₁s, x₁d, x₁l]
  have x₁l' : x₁.regs (natBank (k := 7) (n := 22) (by norm_num) ArrayCopy.len) = eqs.length :=
    x₁l
  have k₁ : ∀ r : Fin 22, 7 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide)]; subst hx₁; wram_simp
  have y₁ne : y₁.regs ne = eqs.length := by rw [k₁ ne (by decide)]; subst hx₁; wram_simp [hPE, hen]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide)]; subst hx₁; wram_simp [hdd]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp
  wram_exec [y₁res, y₁two, y₁ne, y₁dd, y₁one]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y₁.mem := by subst hy₀; rfl
  have y₀i : y₀.regs i = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x f eqs.length d (y₀.regs i) y₀ := by
    rw [y₀i]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, fun j hj => ?_,
      fun c hc => ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · subst hy₀; wram_simp; rw [k₁ pe (by decide)]; subst hx₁; wram_simp
    · subst hy₀; wram_simp; rw [k₁ pa (by decide)]; subst hx₁; wram_simp
    · subst hy₀; wram_simp [y₁dd]
    · subst hy₀; wram_simp [y₁res]
    · subst hy₀; wram_simp [y₁one]
    · subst hy₀; wram_simp
    · subst hy₀; wram_simp
    · subst hy₀; wram_simp
    · rw [em₀, hm₁', copyPrefix_outside (by omega), m₁lo c (by omega) (by omega)]
    · rw [em₀, hm₁', copyPrefix_outside (by omega), m₁f]
    · rw [em₀, hm₁', copyPrefix_outside (by omega), m₁f1]
    · rw [em₀, hm₁', copyPrefix_read hj, m₁lo _ (by omega) (by omega), hPE]
    · rw [em₀, hm₁', copyPrefix_outside (by omega), m₁lo c (by omega) (by omega)]
  have hpa' : x.regs pa + d * d < f := by rw [hPA]; exact hAf
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := i) (limit := dd) (N := d)
    (body := rowBody) (T := 7 * d + 17) (Inv x f eqs.length d) (fun y hy => hy.2.2.1)
    (fun y hy hlt => row_step x hpa' hfit y hy hlt) (by rw [y₀i]; exact Nat.zero_le _) hI₀
  rw [y₀i, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨g_pe, g_pa, g_dd, g_res, -, -, g_base, g_d1, hmem, hm0, hm1, hcp, -, hrows⟩ := hI₂
  have hlen : (eqs ++ rowsOf A).length = eqs.length + d := by
    rw [List.length_append, length_rowsOf]
  wram_exec [g_dd, g_d1, g_base]
  refine ⟨by unfold time; nlinarith, by wram_simp [g_res], ⟨?_, ?_, ?_, fun j => ?_⟩,
    by wram_simp; omega, fun c hc => by wram_simp; exact hmem c hc, by wram_simp [g_pe],
    by wram_simp [g_pa], by wram_simp [g_dd]⟩
  · wram_simp; rw [hlen]; omega
  · wram_simp; rw [hm0, hlen]
  · wram_simp; exact hm1
  · wram_simp
    by_cases hj : (j : ℕ) < eqs.length
    · rw [get_append_rowsOf_left eqs A j hj, hcp j hj, hPE]
      have := heV ⟨j, hj⟩
      simp only [List.get_eq_getElem] at this
      exact (this.mono_mem fun c hc => hmem c hc).mono (by omega)
    · have hj' : eqs.length ≤ j := by omega
      have hjd : (j : ℕ) - eqs.length < d := by have := j.2; omega
      rw [get_append_rowsOf_right eqs A j hj' hjd]
      obtain ⟨h₁, h₂, h₃⟩ := hrows _ hjd
      have e₀ : f + 2 + (j : ℕ) = f + 2 + eqs.length + (j - eqs.length) := by omega
      rw [e₀, h₁]
      have hkd : ((j : ℕ) - eqs.length + 1) * (d + 1) ≤ d * (d + 1) :=
        Nat.mul_le_mul_right _ hjd
      have hskd : ((j : ℕ) - eqs.length + 1) * (d + 1) =
          ((j : ℕ) - eqs.length) * (d + 1) + (d + 1) := Nat.succ_mul _ _
      refine ⟨by omega, h₂, fun k => ?_⟩
      rw [h₃ k k.2, hPA]
      have hrow := (ptrsAt_flat_row hA ⟨(j : ℕ) - eqs.length, hjd⟩).2 k
      have e₁ : PA + ((j : ℕ) - eqs.length) * d + 1 + k = PA + 1 + (((j : ℕ) - eqs.length) * d + k) :=
        by omega
      rw [e₁] at hrow
      exact (hrow.mono_mem fun c hc => hmem c hc).mono (by omega)

/-- **The list `eqs ++ rowsOf A` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 22 → Fin r) (hg : g.Injective) (x : Data r) {d : ℕ}
    {eqs : List (Vec d)} {A : Mat d} {f : ℕ}
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (hA : VecAt w x.mem (x.regs (g pa)) (flatEquiv d A) f)
    (hfit : Fits w (f + alloc eqs.length d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time eqs.length d) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (eqs ++ rowsOf A).get (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc eqs.length d ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hdd he hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end AppendRowsW

/-! ### The equations of a sum of summands in the original coordinates -/

namespace SumEqsBasisW

/-- `IsoSumMatW.pL` in the bank. -/
abbrev sL : Fin 160 := 134
/-- `IsoSumMatW.pz` in the bank. -/
abbrev sZ : Fin 160 := 135
/-- `IsoSumMatW.dd` in the bank. -/
abbrev sDd : Fin 160 := 136
/-- `IsoSumMatW.beta` in the bank. -/
abbrev sBeta : Fin 160 := 137
/-- `IsoSumMatW.half` in the bank. -/
abbrev sHalf : Fin 160 := 138
/-- `IsoSumMatW.frontier` in the bank. -/
abbrev sFr : Fin 160 := 139
/-- `IsoSumMatW.res` in the bank. -/
abbrev sRes : Fin 160 := 140
/-- `IsoSumMatW.pI` in the bank. -/
abbrev sI : Fin 160 := 141
/-- `AppendRowsW.pe` in the bank. -/
abbrev aPe : Fin 160 := 7
/-- `AppendRowsW.pa` in the bank. -/
abbrev aPa : Fin 160 := 8
/-- `AppendRowsW.dd` in the bank. -/
abbrev aDd : Fin 160 := 9
/-- `AppendRowsW.frontier` in the bank. -/
abbrev aFr : Fin 160 := 10
/-- `AppendRowsW.res` in the bank. -/
abbrev aRes : Fin 160 := 11
/-- `EqsBasisW.pe` in the bank. -/
abbrev ePe : Fin 160 := 126
/-- `EqsBasisW.beta` in the bank. -/
abbrev eBeta : Fin 160 := 127
/-- `EqsBasisW.half` in the bank. -/
abbrev eHalf : Fin 160 := 128
/-- `EqsBasisW.frontier` in the bank. -/
abbrev eFr : Fin 160 := 129
/-- `EqsBasisW.res` in the bank. -/
abbrev eRes : Fin 160 := 130
/-- Input: the equations `eqs` of `T` (`VecListAt`; preserved). -/
abbrev pe : Fin 160 := 149
/-- Input: the factor list (`IntListListAt`; preserved). -/
abbrev pL : Fin 160 := 150
/-- Input: the flattened matrix `z` (preserved). -/
abbrev pz : Fin 160 := 151
/-- Input: the flags of the selection (`WordsAt`; preserved). -/
abbrev pI : Fin 160 := 152
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 160 := 153
/-- The radix (preserved). -/
abbrev beta : Fin 160 := 154
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 160 := 155
/-- The frontier. -/
abbrev frontier : Fin 160 := 156
/-- Output: the address of the basis (`VecListAt`). -/
abbrev res : Fin 160 := 157
/-- The address of the product. -/
abbrev pP : Fin 160 := 158
/-- The address of the list of equations. -/
abbrev pl : Fin 160 := 159

/-- **`eqsBasis (eqs ++ rowsOf (Π_{i ∈ I} fᵢ(z)))`**: the product (`IsoSumMatW`), the equations
with its rows appended (`AppendRowsW`), their kernel basis (`EqsBasisW`). -/
def program : Code .standard 160 := ram[
  sL ← pL; sZ ← pz; sI ← pI; sDd ← dd; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪IsoSumMatW.program.rename (natBank (by norm_num))⟫;
  pP ← sRes; frontier ← sFr;
  aPe ← pe; aPa ← pP; aDd ← dd; aFr ← frontier;
  ⟪AppendRowsW.program.rename (natBank (by norm_num))⟫;
  pl ← aRes; frontier ← aFr;
  ePe ← pl; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪EqsBasisW.program.rename (natBank (by norm_num))⟫;
  res ← eRes; frontier ← eFr ]

/-- The instruction bound (`ne` equations with entries at most `2 ^ be`, `m` factors, partial
products at most `2 ^ bP`). -/
def time (d ne m n b be bP : ℕ) : ℕ :=
  IsoSumMatW.time d m n b bP + AppendRowsW.time ne d + EqsBasisW.time (ne + d) d (max be bP) + 40

/-- The cells allocated. -/
def alloc (d ne m n b be bP : ℕ) : ℕ :=
  IsoSumMatW.alloc d m n b bP + AppendRowsW.alloc ne d + EqsBasisW.alloc (ne + d) d (max be bP)

set_option maxHeartbeats 8000000 in
/-- **The basis of `T ∩ ⨆_{i ∈ I} E_i` in the original coordinates on the word RAM**
(`eqsBasis (eqs ++ rowsOf (IsoSum.sumMat L z I))`; for `L = minpolyFactors F z` with
`z = centerGen mats`, this is `eqsBasis (eqs ++ rowsOf (BalancedSplitF.sumMat F mats I))`,
`exec_sumMat`). Hypotheses on `L`, `z` and the selection as for `IsoSumBasisW.exec`; the equations
`eqs` (`VecListAt` at `pe`) have numerators and denominators at most `2 ^ be`. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {d : ℕ} {eqs : List (Vec d)} {z : Mat d}
    {L : List (List ℤ)} {I : Finset (Fin L.length)} {n b be DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs pL) L f)
    (hI : WordsAt x.mem (x.regs pI) (IsoSum.flagList L I) f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hfit : Fits w (f + alloc d eqs.length L.length n b be
      (IsoAlg.wordBits d DE NE L.length))) :
    ∃ y, ExecWithin w program x y
        (time d eqs.length L.length n b be (IsoAlg.wordBits d DE NE L.length)) ∧
      f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (eqsBasis (eqs ++ rowsOf (IsoSum.sumMat L z I))).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d eqs.length L.length n b be
        (IsoAlg.wordBits d DE NE L.length) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pe = x.regs pe ∧ y.regs pL = x.regs pL ∧ y.regs pz = x.regs pz ∧
      y.regs pI = x.regs pI ∧ y.regs dd = d := by
  obtain ⟨bP, hbP⟩ : ∃ v, IsoAlg.wordBits d DE NE L.length = v := ⟨_, rfl⟩
  rw [hbP] at hfit ⊢
  have hal : alloc d eqs.length L.length n b be bP = IsoSumMatW.alloc d L.length n b bP +
      AppendRowsW.alloc eqs.length d + EqsBasisW.alloc (eqs.length + d) d (max be bP) := rfl
  have hti : time d eqs.length L.length n b be bP = IsoSumMatW.time d L.length n b bP +
      AppendRowsW.time eqs.length d + EqsBasisW.time (eqs.length + d) d (max be bP) + 40 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hlenR : (eqs ++ rowsOf (IsoSum.sumMat L z I)).length = eqs.length + d := by
    rw [List.length_append, length_rowsOf]
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoSumMatW.exec hw (x₁.comap (natBank (k := 149) (n := 160) (by norm_num)))
    (z := z) (L := L) (I := I) (n := n) (b := b) (DE := DE) (NE := NE) (f := f)
    (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs sFr = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs sDd = d; subst hx₁; wram_simp [hdd])
    (by show VecAt w x₁.mem (x₁.regs sZ) _ f; rw [em₁]; subst hx₁; wram_simp; exact hz)
    (by show IntListListAt w x₁.mem (x₁.regs sL) L f; rw [em₁]; subst hx₁; wram_simp; exact hL)
    (by show WordsAt x₁.mem (x₁.regs sI) _ f; rw [em₁]; subst hx₁; wram_simp; exact hI)
    hlen hbits hcoef hDE hE (by rw [hbP]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  rw [hbP] at hhi₁
  obtain ⟨P, hP⟩ : ∃ p, y₁.regs sRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs sFr = F := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem P (flatEquiv d (IsoSum.sumMat L z I)) F₁ := hP ▸ hF₁ ▸ hV₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoSumMatW.alloc d L.length n b bP := hF₁ ▸ hhi₁
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have k₁ : ∀ q : Fin 160, 149 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have y₁pe : y₁.regs pe = x.regs pe := by rw [k₁ pe (by decide)]; subst hx₁; wram_simp
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide)]; subst hx₁; wram_simp [hdd]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  wram_exec [hP, hF₁, y₁pe, y₁dd]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (AppendRowsW.exec (x₂.comap (natBank (k := 22) (n := 160) (by norm_num)))
    (eqs := eqs) (A := IsoSum.sumMat L z I) (f := F₁)
    (by show x₂.regs aFr = F₁; subst hx₂; wram_simp)
    (by show x₂.regs aDd = d; subst hx₂; wram_simp)
    (by show VecListAt w x₂.mem (x₂.regs aPe) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact VecListAt.mono_cosets (VecListAt.mono_mem he hm₁) hlo₁')
    (by show VecAt w x₂.mem (x₂.regs aPa) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hV₁')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs aRes = F₁ := hres₂
  have hfr₂' : y₂.regs aFr = F₁ + AppendRowsW.alloc eqs.length d := hfr₂
  have hV₂' : VecListAt w y₂.mem F₁ (eqs ++ rowsOf (IsoSum.sumMat L z I)).get
      (F₁ + AppendRowsW.alloc eqs.length d) := hfr₂' ▸ hV₂
  have hm₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have k₂ : ∀ q : Fin 160, 22 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide)]; subst hx₂; wram_simp [y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide)]; subst hx₂; wram_simp [y₁half]
  -- heights of the equations
  have hrb : ∀ v ∈ eqs ++ rowsOf (IsoSum.sumMat L z I), ∀ j,
      (v j).num.natAbs ≤ 2 ^ max be bP ∧ (v j).den ≤ 2 ^ max be bP := by
    intro v hv j
    have hle₁ : 2 ^ be ≤ 2 ^ max be bP := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hle₂ : 2 ^ bP ≤ 2 ^ max be bP := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨h₁, h₂⟩ := heb v hv j
      exact ⟨h₁.trans hle₁, h₂.trans hle₁⟩
    · simp only [rowsOf, List.mem_ofFn] at hv
      obtain ⟨r, rfl⟩ := hv
      obtain ⟨h₁, h₂⟩ := sumMat_bounds I hDE hE r j
      rw [hbP] at h₁ h₂
      exact ⟨h₁.trans hle₂, h₂.trans hle₂⟩
  have hTE : EqsBasisW.time (eqs ++ rowsOf (IsoSum.sumMat L z I)).length d (max be bP) =
      EqsBasisW.time (eqs.length + d) d (max be bP) := by rw [hlenR]
  have hAE : EqsBasisW.alloc (eqs ++ rowsOf (IsoSum.sumMat L z I)).length d (max be bP) =
      EqsBasisW.alloc (eqs.length + d) d (max be bP) := by rw [hlenR]
  wram_exec [hres₂', hfr₂', y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (EqsBasisW.exec hw (x₃.comap (natBank (k := 132) (n := 160) (by norm_num)))
    (eqs := eqs ++ rowsOf (IsoSum.sumMat L z I)) (b := max be bP)
    (f := F₁ + AppendRowsW.alloc eqs.length d)
    (by show x₃.regs eBeta = radix w; subst hx₃; wram_simp [y₂beta])
    (by show x₃.regs eHalf = w / 2; subst hx₃; wram_simp [y₂half])
    (by show x₃.regs eFr = F₁ + AppendRowsW.alloc eqs.length d; subst hx₃; wram_simp)
    (by show VecListAt w x₃.mem (x₃.regs ePe) _ _; rw [em₃]; subst hx₃; wram_simp; exact hV₂')
    hrb (by rw [hAE]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hlo₃R, hK₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  obtain ⟨R₃, hR₃⟩ : ∃ r, y₃.regs eRes = r := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs eFr = F := ⟨_, rfl⟩
  have hK₃' : VecListAt w y₃.mem R₃
      (eqsBasis (eqs ++ rowsOf (IsoSum.sumMat L z I))).get F₃ := hR₃ ▸ hF₃ ▸ hK₃
  have hlo₃R' : F₁ + AppendRowsW.alloc eqs.length d ≤ R₃ := hR₃ ▸ hlo₃R
  have hlo₃' : F₁ + AppendRowsW.alloc eqs.length d ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₁ + AppendRowsW.alloc eqs.length d +
      EqsBasisW.alloc (eqs ++ rowsOf (IsoSum.sumMat L z I)).length d (max be bP) := hF₃ ▸ hhi₃
  rw [hAE] at hhi₃'
  have hm₃ : ∀ c < F₁ + AppendRowsW.alloc eqs.length d, y₃.mem c = y₂.mem c := fun c hc => by
    rw [hmem₃ c hc, em₃]
  have k₃ : ∀ q : Fin 160, 132 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have hTS : IsoSumMatW.time d L.length n b (IsoAlg.wordBits d DE NE L.length) =
      IsoSumMatW.time d L.length n b bP := by rw [hbP]
  wram_exec [hR₃, hF₃]
  refine ⟨by wram_simp; omega, by wram_simp; exact hK₃', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ c (by omega), hm₂ c (by omega), hm₁ c hc]
  · wram_simp; rw [k₃ beta (by decide)]; subst hx₃; wram_simp [y₂beta]
  · wram_simp; rw [k₃ half (by decide)]; subst hx₃; wram_simp [y₂half]
  · wram_simp; rw [k₃ pe (by decide)]; subst hx₃; wram_simp
    rw [k₂ pe (by decide)]; subst hx₂; wram_simp [y₁pe]
  · wram_simp; rw [k₃ pL (by decide)]; subst hx₃; wram_simp
    rw [k₂ pL (by decide)]; subst hx₂; wram_simp
    rw [k₁ pL (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ pz (by decide)]; subst hx₃; wram_simp
    rw [k₂ pz (by decide)]; subst hx₂; wram_simp
    rw [k₁ pz (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ pI (by decide)]; subst hx₃; wram_simp
    rw [k₂ pI (by decide)]; subst hx₂; wram_simp
    rw [k₁ pI (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₃ dd (by decide)]; subst hx₃; wram_simp
    rw [k₂ dd (by decide)]; subst hx₂; wram_simp [y₁dd]


/-- **The basis of a sum of summands in the original coordinates on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 160 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {eqs : List (Vec d)} {z : Mat d}
    {L : List (List ℤ)} {I : Finset (Fin L.length)} {n b be DE NE f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs (g pL)) L f)
    (hI : WordsAt x.mem (x.regs (g pI)) (IsoSum.flagList L I) f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hfit : Fits w (f + alloc d eqs.length L.length n b be
      (IsoAlg.wordBits d DE NE L.length))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time d eqs.length L.length n b be (IsoAlg.wordBits d DE NE L.length)) ∧
      f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (eqsBasis (eqs ++ rowsOf (IsoSum.sumMat L z I))).get
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d eqs.length L.length n b be
        (IsoAlg.wordBits d DE NE L.length) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g pL) = x.regs (g pL) ∧
      y.regs (g pz) = x.regs (g pz) ∧ y.regs (g pI) = x.regs (g pI) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd he heb hz hL hI hlen hbits hcoef hDE hE hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end SumEqsBasisW

/-- **The equations of the summands of `halvingStepF`/`homStepF` through `IsoSum.sumMat`**
(`sumMat_eq_isoSum`): the selection `I` becomes the index set `{j | j ∈ I}`. -/
theorem eqsBasis_append_sumMat (FO : FactorOracle) {d : ℕ} (eqs : List (Vec d))
    (mats : List (Mat d)) (I : List ℕ) :
    eqsBasis (eqs ++ rowsOf (Algorithm.BalancedSplitF.sumMat FO mats I)) =
      eqsBasis (eqs ++ rowsOf (IsoSum.sumMat (minpolyFactors FO (centerGen mats))
        (centerGen mats) (Finset.univ.filter fun j => j.val ∈ I))) := by
  rw [sumMat_eq_isoSum]

namespace SumEqsBasisW

/-- **`eqsBasis (eqs ++ rowsOf (sumMat FO mats I))` on the word RAM** (the summands in the original
coordinates of `halvingStepF` and `homStepF`, `Algorithm/BalancedSplitF.lean`): `exec` for the
factors `minpolyFactors FO (centerGen mats)` of the minimal polynomial of the generator
`centerGen mats` of the center and the flags of `{j | j ∈ I}`, through `eqsBasis_append_sumMat`. -/
theorem exec_sumMat (FO : FactorOracle) {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {d : ℕ}
    {eqs : List (Vec d)} {mats : List (Mat d)} {I : List ℕ} {n b be DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x.mem (x.regs pz) (flatEquiv d (centerGen mats)) f)
    (hL : IntListListAt w x.mem (x.regs pL) (minpolyFactors FO (centerGen mats)) f)
    (hI : WordsAt x.mem (x.regs pI) (IsoSum.flagList (minpolyFactors FO (centerGen mats))
      (Finset.univ.filter fun j => j.val ∈ I)) f)
    (hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((centerGen mats ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (hfit : Fits w (f + alloc d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
      (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length))) :
    ∃ y, ExecWithin w program x y
        (time d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
          (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length)) ∧
      f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res)
        (eqsBasis (eqs ++ rowsOf (Algorithm.BalancedSplitF.sumMat FO mats I))).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
        (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pe = x.regs pe ∧ y.regs pL = x.regs pL ∧ y.regs pz = x.regs pz ∧
      y.regs pI = x.regs pI ∧ y.regs dd = d := by
  rw [eqsBasis_append_sumMat]
  exact exec hw x hbeta hhalf hf hdd he heb hz hL hI hlen hbits hcoef hDE hE hfit

end SumEqsBasisW

end SingleExponentialLIP.WordRAM.HalvingToolsW
