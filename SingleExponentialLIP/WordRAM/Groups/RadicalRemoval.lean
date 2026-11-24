import SingleExponentialLIP.Algorithm.RadicalRemoval
import SingleExponentialLIP.WordRAM.Groups.Order
import SingleExponentialLIP.WordRAM.Groups.SocleFiltration
import SingleExponentialLIP.WordRAM.Groups.Cosets

/-!
# Removing the solvable radical on the word RAM, part 1: Level-F glue and the actions

Lemma 9 of the paper (*Removing the solvable radical*) is implemented at Level F in
`Algorithm/RadicalRemoval.lean` (`radicalGens`, `permOf2`, `gradedPerm`, `combPerm`, `stabTest`,
`radicalPoint?`, `removeRadical`). This file and its continuations `RadicalRemoval2.lean`,
`RadicalRemoval3.lean` are the word-RAM (Level W) counterpart. This part contains:

* the Level-F facts used by the programs (`RadicalF`): the actions in coordinates
  (`permOf2_val_eq`, `mod3Mat_val_eq_perm`, `gradedPerm_val`, `combPerm_val`), the product test
  over `𝔽₃` (`mul_eq_one_iff_cells`), the stabilizer test through the generator lists of the chain
  (`chainPerms`, `stabTest_eq_chainPerms`), the search by indices (`searchAt`,
  `searchSpace_eq_map`, `radicalPoint?_eq`), and the images of the radical generators
  (`map_permOf3_radicalGens_eq`, `map_permOf2_radicalGens_eq`);
* the footprint lemma `permAt_congr_sent` (cells of a permutation below a fitting frontier never
  hold the sentinel `2^w - 1`);
* the programs on single elements: `MatVecBW` (a matrix with entries below a base `b` times the
  vector with base-`b` digits of a number, re-encoded), `ResPermW` (that map on all `b^d` numbers,
  shifted by an offset: the action on `M/2M` for `b = 2`, the graded action for `b = 3`),
  `OffsetCopyW`, `IdFillW`, `Mat3OfPermW` (the matrix `mod3Mat g` read off the permutation
  `permOf3 g`: column `j` is the vector with number `permOf3 g (3^j)`), `Mat3MulOneW` (the test
  `A B = 1` over `𝔽₃`), and `PermOf2W` (`permOf2 g` from the integer table of `g`).

All declarations live in the namespace `SingleExponentialLIP.WordRAM.RadicalRemovalW` (so that
generic routine names such as `CombListW`, `SearchW` of other modules do not clash). This file
proves no numbered result of the paper; the mathematics is Level F.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RadicalRemovalW

/-! ### Level-F facts -/

namespace RadicalF

open Algorithm Algorithm.RadicalRemoval Matrix

variable {d : ℕ}

/-- The value of a sum of products in `ZMod n`. -/
theorem zmod_val_sum_mul {n : ℕ} [NeZero n] (x y : Fin d → ZMod n) :
    (∑ j, x j * y j).val = (∑ j, (x j).val * (y j).val) % n := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]

/-- The value of the residue modulo `2` of an integer. -/
theorem zmod2_val_intCast (a : ℤ) : ((a : ZMod 2)).val = a.natAbs % 2 := by
  have h := ZMod.val_intCast (n := 2) a
  omega

/-- The number of a residue vector modulo `2` is the value of its binary digits. -/
theorem res2_apply_val (v : Fin d → ZMod 2) : (res2 d v : ℕ) = ∑ i, (v i).val * 2 ^ (i : ℕ) :=
  rfl

/-- The binary digits of a number. -/
theorem res2_symm_apply_val (k : Fin (2 ^ d)) (i : Fin d) :
    ((res2 d).symm k i).val = k / 2 ^ (i : ℕ) % 2 :=
  rfl

/-- **The action on `M/2M` in coordinates.** For an integer table `T` whose `d × d` block is the
matrix of `g`, the number of the image of the residue vector with number `k` under `permOf2 g` is
`Σᵢ uᵢ 2^i` with `uᵢ = (Σⱼ (|Tᵢⱼ| mod 2) (bit j of k)) mod 2`. -/
theorem permOf2_val_eq (g : GL (Fin d) ℤ) {T : Cslib.LinearAlgebra.IntTable}
    (hg : ∀ i j : Fin d, T.entry i j = g.1 i j) (k : ℕ) (hk : k < 2 ^ d) :
    ((permOf2 g ⟨k, hk⟩ : Fin (2 ^ d)) : ℕ) =
      ∑ i ∈ Finset.range d,
        ((∑ j ∈ Finset.range d, (T.entry i j).natAbs % 2 * (k / 2 ^ j % 2)) % 2) * 2 ^ i := by
  have e : permOf2 g ⟨k, hk⟩ =
      res2 d (g.1.map (Int.castRingHom (ZMod 2)) *ᵥ (res2 d).symm ⟨k, hk⟩) := rfl
  rw [e, res2_apply_val, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_range]
  simp only [Matrix.mulVec, dotProduct]
  rw [zmod_val_sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, eq_intCast, zmod2_val_intCast, ← hg i j, res2_symm_apply_val]

/-- `3^j < 3^d` for `j < d`. -/
theorem three_pow_lt (j : Fin d) : 3 ^ (j : ℕ) < 3 ^ d :=
  Nat.pow_lt_pow_right (by norm_num) j.2

/-- **The reduction modulo 3 from the permutation.** The entry `(i, j)` of `mod3Mat g` is the digit
`i` of the number `permOf3 g (3^j)` (column `j` is the image of the unit vector `e_j`, whose
number is `3^j`). -/
theorem mod3Mat_val_eq_perm (g : GL (Fin d) ℤ) (i j : Fin d) :
    (mod3Mat g.1 i j).val =
      ((permOf3 g ⟨3 ^ (j : ℕ), three_pow_lt j⟩ : Fin (3 ^ d)) : ℕ) / 3 ^ (i : ℕ) % 3 := by
  have e : (⟨3 ^ (j : ℕ), three_pow_lt j⟩ : Fin (3 ^ d)) =
      res3Equiv d (Pi.single j (1 : ZMod 3)) := Fin.ext (SocleF.vecNum_single j).symm
  rw [e, permOf3_apply_res3Equiv]
  have h := SocleF.val_apply_eq_digit (mod3Mat g.1 *ᵥ Pi.single j (1 : ZMod 3)) i
  rw [SocleF.vecNum] at h
  rw [← h]
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The graded action in coordinates**: `gradedPerm Rg g` sends the number `k` to the number of
`gradedOf Rg g *ᵥ v` (`v` the vector with number `k`) when the graded matrices of `g` and `g⁻¹`
are inverse to each other, and fixes it otherwise. -/
theorem gradedPerm_val (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) (k : ℕ) (hk : k < 3 ^ d) :
    ((gradedPerm Rg g ⟨k, hk⟩ : Fin (3 ^ d)) : ℕ) =
      if gradedOf Rg g * gradedOf Rg g⁻¹ = 1 ∧ gradedOf Rg g⁻¹ * gradedOf Rg g = 1 then
        SocleF.vecNum (gradedOf Rg g *ᵥ SocleF.vecOf k hk)
      else k := by
  rw [gradedPerm, Equiv.permCongr_apply]
  by_cases h : gradedOf Rg g * gradedOf Rg g⁻¹ = 1 ∧ gradedOf Rg g⁻¹ * gradedOf Rg g = 1
  · rw [ite_eq_left h, gradedVecPerm, dite_eq_left h]
    rfl
  · rw [ite_eq_right h, gradedVecPerm, dite_eq_right h, Equiv.Perm.one_apply,
      Equiv.apply_symm_apply]

/-- **The combined action in coordinates**: on `Fin (3^d + (3^d + 2^d))`, `combPerm Rg g` acts by
`permOf3 g` on the first block, by `gradedPerm Rg g` shifted by `3^d` on the second, and by
`permOf2 g` shifted by `2 · 3^d` on the third. -/
theorem combPerm_val (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) (x : ℕ)
    (hx : x < 3 ^ d + (3 ^ d + 2 ^ d)) :
    ((combPerm Rg g ⟨x, hx⟩ : Fin (3 ^ d + (3 ^ d + 2 ^ d))) : ℕ) =
      if h₁ : x < 3 ^ d then ((permOf3 g ⟨x, h₁⟩ : Fin (3 ^ d)) : ℕ)
      else if h₂ : x - 3 ^ d < 3 ^ d then 3 ^ d + ((gradedPerm Rg g ⟨x - 3 ^ d, h₂⟩ : Fin (3 ^ d)) : ℕ)
      else 3 ^ d + 3 ^ d + ((permOf2 g ⟨x - 3 ^ d - 3 ^ d, by omega⟩ : Fin (2 ^ d)) : ℕ) := by
  by_cases h₁ : x < 3 ^ d
  · rw [dite_eq_left h₁]
    have e : (⟨x, hx⟩ : Fin (3 ^ d + (3 ^ d + 2 ^ d))) = Fin.castAdd (3 ^ d + 2 ^ d) ⟨x, h₁⟩ :=
      Fin.ext rfl
    rw [e, combPerm, combinedPermFun, sumPerm_castAdd]
    rfl
  · rw [dite_eq_right h₁]
    by_cases h₂ : x - 3 ^ d < 3 ^ d
    · rw [dite_eq_left h₂]
      have e : (⟨x, hx⟩ : Fin (3 ^ d + (3 ^ d + 2 ^ d))) =
          Fin.natAdd (3 ^ d) (Fin.castAdd (2 ^ d) ⟨x - 3 ^ d, h₂⟩) := Fin.ext (by simp; omega)
      rw [e, combPerm, combinedPermFun, sumPerm_natAdd, auxPerm, sumPerm_castAdd]
      simp
    · rw [dite_eq_right h₂]
      have e : (⟨x, hx⟩ : Fin (3 ^ d + (3 ^ d + 2 ^ d))) =
          Fin.natAdd (3 ^ d) (Fin.natAdd (3 ^ d) ⟨x - 3 ^ d - 3 ^ d, by omega⟩) :=
        Fin.ext (by simp; omega)
      rw [e, combPerm, combinedPermFun, sumPerm_natAdd, auxPerm, sumPerm_natAdd]
      simp
      omega

/-- **The product test over `𝔽₃` on cells.** For matrices `A`, `B` over `𝔽₃` stored row-major at
`pA`, `pB`, `A B = 1` exactly when every entry `(Σₖ a_{ik} b_{kj}) mod 3` is `1` on the diagonal
and `0` off it. -/
theorem mul_eq_one_iff_cells {m : ℕ → ℕ} {pA pB : ℕ} {A B : Matrix (Fin d) (Fin d) (ZMod 3)}
    (hA : ∀ i j : Fin d, m (pA + i * d + j) = (A i j).val)
    (hB : ∀ i j : Fin d, m (pB + i * d + j) = (B i j).val) :
    A * B = 1 ↔ ∀ i < d, ∀ j < d,
      (∑ k ∈ Finset.range d, m (pA + i * d + k) * m (pB + k * d + j)) % 3 =
        if i = j then 1 else 0 := by
  have key : ∀ i j : Fin d, ((A * B) i j).val =
      (∑ k ∈ Finset.range d, m (pA + i * d + k) * m (pB + k * d + j)) % 3 := by
    intro i j
    rw [Matrix.mul_apply, zmod_val_sum_mul, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA i k, hB k j]
  have hone : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) (ZMod 3)) i j).val =
      if (i : ℕ) = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, ite_eq_left rfl]
      rfl
    · rw [Matrix.one_apply_ne h, ite_eq_right (fun h' => h (Fin.ext h'))]
      rfl
  constructor
  · intro h i hi j hj
    rw [← key ⟨i, hi⟩ ⟨j, hj⟩, h, hone]
  · intro h
    ext i j
    refine ZMod.val_injective _ ?_
    rw [key, hone, h i i.2 j j.2]

/-! #### The stabilizer test through the generator lists of the chain -/

section Chain

open PermGroup

variable {N : ℕ}

/-- The generators after the chain through the points `βs`: `prune O S`, then
`prune O ((schreier ps β).map Prod.fst)` for each point (`perms_pstabStep_eq_prune`). -/
def chainPerms (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (βs : List (Fin N)) :
    List (Equiv.Perm (Fin N)) :=
  βs.foldl (fun ps β => prune O ((schreier ps β).map Prod.fst)) (prune O S)

/-- The generator lists of the chain evolve by `chainPerms`. -/
theorem perms_foldl_pstabStep (O : MembershipOracle) (βs : List (Fin N)) (st : ChainState N) :
    (βs.foldl (pstabStep O) st).perms =
      βs.foldl (fun ps β => prune O ((schreier ps β).map Prod.fst)) st.perms := by
  induction βs generalizing st with
  | nil => rfl
  | cons β βs ih =>
    simp only [List.foldl_cons]
    rw [ih, perms_pstabStep_eq_prune]

/-- The generators of the chain are `chainPerms`. -/
theorem perms_pstabChain (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) : (pstabChain O S βs).perms = chainPerms O S βs := by
  rw [pstabChain, perms_foldl_pstabStep, perms_pstabInit_eq_prune]
  rfl

/-- `pstab` is empty exactly when the last generator list of the chain is. -/
theorem pstab_isEmpty_eq (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) : (pstab O S βs).isEmpty = (chainPerms O S βs).isEmpty := by
  rw [← perms_pstabChain, pstab, ChainState.perms]
  simp only [List.isEmpty_map]

end Chain

/-- **The stabilizer test through the chain**: `stabTest` is the emptiness of the last generator
list of the chain on the combined images of the radical generators. -/
theorem stabTest_eq_chainPerms (O : MembershipOracle) (Rg : List (GL (Fin d) ℤ))
    (pts : List (Fin (3 ^ d + (3 ^ d + 2 ^ d)))) :
    stabTest O Rg pts = (chainPerms O (Rg.map (combPerm Rg)) pts).isEmpty :=
  pstab_isEmpty_eq O _ pts

/-! #### The search by indices -/

/-- The entry of a `flatMap` whose pieces have a common length `c`. -/
theorem getElem_flatMap_const {α β : Type*} {f : α → List β} {c : ℕ} :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = c) → ∀ (i : ℕ) (hi : i < (l.flatMap f).length),
      ∃ (h₁ : i / c < l.length) (h₂ : i % c < (f l[i / c]).length),
        (l.flatMap f)[i] = (f l[i / c])[i % c]
  | [], _, i, hi => by simp at hi
  | a :: l, h, i, hi => by
    have ha := h a List.mem_cons_self
    have hl : ∀ b ∈ l, (f b).length = c := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hlen : (l.flatMap f).length = l.length * c := length_flatMap_const hl
    rw [List.flatMap_cons, List.length_append, ha, hlen] at hi
    by_cases hic : i < c
    · have e₁ : i / c = 0 := Nat.div_eq_of_lt hic
      have e₂ : i % c = i := Nat.mod_eq_of_lt hic
      refine ⟨by simp [e₁], by simp [e₁, e₂, ha, hic], ?_⟩
      simp only [List.flatMap_cons]
      rw [List.getElem_append_left (by rw [ha]; exact hic)]
      simp [e₁, e₂]
    · have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc; simp at hi
        · exact hc
      have hi' : i - c < (l.flatMap f).length := by rw [hlen]; omega
      obtain ⟨h₁, h₂, e⟩ := getElem_flatMap_const l hl (i - c) hi'
      have e₁ : i / c = (i - c) / c + 1 := by
        rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hic)]
        rw [Nat.add_div_right _ hc, Nat.sub_add_cancel (Nat.le_of_not_lt hic)]
      have e₂ : i % c = (i - c) % c := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hic)]
        exact Nat.add_mod_right _ _
      refine ⟨by simp [e₁]; omega, by simp only [e₁, List.getElem_cons_succ, e₂]; exact h₂, ?_⟩
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by rw [ha]; omega)]
      simp only [ha, e₁, List.getElem_cons_succ, e₂]
      exact e

/-- The triple with number `i < n³` (most significant first). -/
def tripleAt (n i : ℕ) (hi : i < n ^ 3) : Fin 3 → Fin n :=
  ![⟨i / (n * n), by
      have : n ^ 3 = n * n * n := by ring
      exact Nat.div_lt_of_lt_mul (by rw [← this]; exact hi)⟩,
    ⟨i / n % n, Nat.mod_lt _ (by rcases Nat.eq_zero_or_pos n with h | h <;> simp_all)⟩,
    ⟨i % n, Nat.mod_lt _ (by rcases Nat.eq_zero_or_pos n with h | h <;> simp_all)⟩]

/-- The entries of `triples n`. -/
theorem getElem_triples {n i : ℕ} (hi : i < (triples n).length) :
    (triples n)[i] = tripleAt n i (by rwa [length_triples] at hi) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [triples] at hi
    · exact h
  have hl1 : ∀ a ∈ List.finRange n, ((List.finRange n).flatMap fun b =>
      (List.finRange n).map fun c => ![a, b, c]).length = n * n := fun a _ => by
    rw [length_flatMap_const (c := n) fun b _ => by rw [List.length_map, List.length_finRange],
      List.length_finRange]
  obtain ⟨h₁, h₂, e⟩ := getElem_flatMap_const _ hl1 i hi
  have e0 : (triples n)[i] = _ := e
  rw [e0]
  have hl2 : ∀ b ∈ List.finRange n, ((List.finRange n).map fun c =>
      ![(List.finRange n)[i / (n * n)], b, c]).length = n := fun b _ => by
    rw [List.length_map, List.length_finRange]
  obtain ⟨h₃, h₄, e'⟩ := getElem_flatMap_const _ hl2 (i % (n * n)) h₂
  rw [e']
  simp only [List.getElem_map, List.getElem_finRange]
  funext t
  fin_cases t
  · rfl
  · simp only [tripleAt]
    refine Fin.ext ?_
    simp [Nat.mod_mul_right_div_self]
  · simp only [tripleAt]
    refine Fin.ext ?_
    simp

/-- The element of the search space with index `t < (3^d)³ (2^d)³`. -/
def searchAt (d t : ℕ) (ht : t < (3 ^ d) ^ 3 * (2 ^ d) ^ 3) :
    (Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d)) :=
  (tripleAt (3 ^ d) (t / (2 ^ d) ^ 3) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)),
    tripleAt (2 ^ d) (t % (2 ^ d) ^ 3) (Nat.mod_lt _ (by positivity)))

/-- The length of the search space, as a product of cubes. -/
theorem length_searchSpace' (d : ℕ) : (searchSpace d).length = (3 ^ d) ^ 3 * (2 ^ d) ^ 3 := by
  rw [length_searchSpace, ← pow_mul, ← pow_mul, Nat.mul_comm 3 d]

/-- **The search space by indices**: its entry with index `t` is `searchAt d t`. -/
theorem getElem_searchSpace {t : ℕ} (ht : t < (searchSpace d).length) :
    (searchSpace d)[t] = searchAt d t (by rwa [length_searchSpace'] at ht) := by
  have hl : ∀ x ∈ triples (3 ^ d), ((triples (2 ^ d)).map fun y => (x, y)).length =
      (2 ^ d) ^ 3 := fun x _ => by rw [List.length_map, length_triples]
  obtain ⟨h₁, h₂, e⟩ := getElem_flatMap_const _ hl t ht
  have e0 : (searchSpace d)[t] = _ := e
  rw [e0, List.getElem_map]
  exact Prod.ext (getElem_triples _) (getElem_triples _)

/-- **The search by indices**: `radicalPoint?` returns the entry with the least index `t` passing
the stabilizer test. -/
theorem radicalPoint?_eq_some_iff (O : MembershipOracle) (Rg : List (GL (Fin d) ℤ)) {t : ℕ}
    (ht : t < (3 ^ d) ^ 3 * (2 ^ d) ^ 3)
    (hpass : stabTest O Rg (zPoints (searchAt d t ht)) = true)
    (hprev : ∀ (j : ℕ) (hj : j < t),
      stabTest O Rg (zPoints (searchAt d j (by omega))) = false) :
    radicalPoint? O Rg = some (searchAt d t ht) := by
  rw [radicalPoint?, List.find?_eq_some_iff_getElem]
  refine ⟨hpass, t, by rw [length_searchSpace']; exact ht, by rw [getElem_searchSpace], ?_⟩
  intro j hj
  rw [getElem_searchSpace, hprev j hj]
  rfl

/-- **No passing index**: `radicalPoint?` returns `none` when no index passes. -/
theorem radicalPoint?_eq_none_iff (O : MembershipOracle) (Rg : List (GL (Fin d) ℤ))
    (hnone : ∀ (j : ℕ) (hj : j < (3 ^ d) ^ 3 * (2 ^ d) ^ 3),
      stabTest O Rg (zPoints (searchAt d j hj)) = false) :
    radicalPoint? O Rg = none := by
  rw [radicalPoint?, List.find?_eq_none]
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  rw [getElem_searchSpace, hnone]
  simp

/-- The six points of `searchAt d t` as numbers. -/
theorem zPoints_searchAt_val (t : ℕ) (ht : t < (3 ^ d) ^ 3 * (2 ^ d) ^ 3) :
    (zPoints (searchAt d t ht)).map (fun p => (p : ℕ)) =
      [3 ^ d + t / (2 ^ d) ^ 3 / (3 ^ d * 3 ^ d), 3 ^ d + t / (2 ^ d) ^ 3 / 3 ^ d % 3 ^ d,
        3 ^ d + t / (2 ^ d) ^ 3 % 3 ^ d, 3 ^ d + 3 ^ d + t % (2 ^ d) ^ 3 / (2 ^ d * 2 ^ d),
        3 ^ d + 3 ^ d + t % (2 ^ d) ^ 3 / 2 ^ d % 2 ^ d, 3 ^ d + 3 ^ d + t % (2 ^ d) ^ 3 % 2 ^ d] := by
  simp [zPoints, searchAt, tripleAt, dPt, mPt]
  omega

/-! #### The images of the radical generators -/

/-- **The permutations of `M/3M` of the radical generators** are the oracle's permutations kept by
the membership test (by `SLP.eval_map` and the oracle's `eval_run`). -/
theorem map_permOf3_radicalGens_eq (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) :
    (radicalGens O P16 S).map permOf3 =
      (radicalPerms P16 S).filterMap fun π => (O.run (S.map permOf3) π).map fun _ => π := by
  rw [radicalGens, List.map_filterMap]
  refine List.filterMap_congr fun π _ => ?_
  cases h : O.run (S.map permOf3) π with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [← SLP.eval_map, O.eval_run _ _ p h]

/-- **The permutations of `M/2M` of the radical generators** are the values of the membership
programs on `S.map permOf2`. -/
theorem map_permOf2_radicalGens_eq (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) :
    (radicalGens O P16 S).map permOf2 =
      (radicalPerms P16 S).filterMap fun π =>
        (O.run (S.map permOf3) π).map (SLP.eval (S.map permOf2)) := by
  rw [radicalGens, List.map_filterMap]
  refine List.filterMap_congr fun π _ => ?_
  cases h : O.run (S.map permOf3) π with
  | none => rfl
  | some p =>
    simp only [Option.map_some]
    rw [← SLP.eval_map]

end RadicalF

/-! ### Footprints of permutations: the sentinel -/

section PermSentinel

variable {w : ℕ} {m m' : ℕ → ℕ} {F : ℕ}

/-- **Footprint.** Every cell of a permutation below a frontier `F` that fits a word holds a value
below the sentinel `2^w - 1` (the degree, or an entry, both below `F`), so changing only cells
holding at least the sentinel keeps the permutation. -/
theorem permAt_congr_sent (hF : Fits w F) {p N : ℕ} {σ : Equiv.Perm (Fin N)}
    (h : PermAt w m p σ F) (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : PermAt w m' p σ F := by
  obtain ⟨hpF, hN, hσ⟩ := h
  have hF' : F < 2 ^ w := hF
  refine ⟨hpF, ?_, fun i => ?_⟩
  · rw [hm p (by rw [hN]; omega), hN]
  · have hi := (σ i).2
    rw [hm _ (by rw [hσ i]; omega), hσ i]

/-- **Footprint** of a list of permutations: its cells (the length, pointers below `F`) and the
cells of its permutations hold values below the sentinel. -/
theorem permListAt_congr_sent (hF : Fits w F) {q N : ℕ} {l : List (Equiv.Perm (Fin N))}
    (h : PermListAt w m q l F) (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) :
    PermListAt w m' q l F := by
  obtain ⟨hqF, hlen, hp⟩ := h
  have hF' : F < 2 ^ w := hF
  refine ⟨hqF, by rw [hm q (by rw [hlen]; omega), hlen], fun k hk => ?_⟩
  have hP := hp k hk
  have hlt := hP.lt
  rw [hm (q + 1 + k) (by omega)]
  exact permAt_congr_sent hF hP hm

end PermSentinel

/-! ### `MatVecBW`: a matrix times the digit vector of a number, in base `b` -/

namespace MatVecBW

/-- The address of the matrix (row-major, entries below the base; preserved). -/
abbrev pg : Fin 14 := 0
/-- The number `V` whose base-`b` digits form the vector (preserved). -/
abbrev v : Fin 14 := 1
/-- The dimension (preserved). -/
abbrev dd : Fin 14 := 2
/-- The base `b` (preserved). -/
abbrev bb : Fin 14 := 3
/-- The result. -/
abbrev res : Fin 14 := 4
/-- Row index. -/
abbrev i : Fin 14 := 5
/-- Column index. -/
abbrev j : Fin 14 := 6
/-- The coordinate being computed. -/
abbrev acc : Fin 14 := 7
/-- `b^i`. -/
abbrev pwi : Fin 14 := 8
/-- `b^j`. -/
abbrev pwj : Fin 14 := 9
/-- The address of the current row. -/
abbrev rowp : Fin 14 := 10
/-- Scratch. -/
abbrev a : Fin 14 := 11
/-- Scratch. -/
abbrev c : Fin 14 := 12
/-- Constant one. -/
abbrev one : Fin 14 := 13

/-- Add `a_{ij} · (digit j of V)` to the coordinate, modulo `b`. -/
def jBody : Code .standard 14 := ram[
  a ← rowp + j; a ← *a; c ← v / pwj; c ← c % bb; a ← a * c; acc ← acc + a;
  acc ← acc % bb; pwj ← pwj * bb; j ← j + one ]

/-- Coordinate `i`. -/
def jLoop : Code .standard 14 := .loop (.lt j dd) jBody

/-- Add coordinate `i` times `b^i` to the result. -/
def iBody : Code .standard 14 := ram[
  acc ← #0; pwj ← #1; j ← #0; ⟪jLoop⟫; acc ← acc * pwi; res ← res + acc; pwi ← pwi * bb;
  rowp ← rowp + dd; i ← i + one ]

/-- All rows. -/
def iLoop : Code .standard 14 := .loop (.lt i dd) iBody

/-- `res ← Σᵢ ((Σⱼ a_{ij} (digit j of V)) mod b) b^i`. -/
def program : Code .standard 14 := ram[
  one ← #1; res ← #0; pwi ← #1; rowp ← pg; i ← #0; ⟪iLoop⟫ ]

/-- The instruction bound: `D (11 D + 12) + 8`. -/
def time (D : ℕ) : ℕ := D * (11 * D + 12) + 8

/-- The value computed: `Σᵢ ((Σⱼ m(PG + i D + j) (digit j of V)) mod B) B^i`. -/
def value (m : ℕ → ℕ) (PG D B V : ℕ) : ℕ :=
  ∑ e ∈ Finset.range D, ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / B ^ f % B)) % B) * B ^ e

/-- A number with base-`B` digits `u e < B` below position `n` is below `B^n`. -/
theorem sum_digits_lt {B : ℕ} (u : ℕ → ℕ) (hu : ∀ e, u e < B) (n : ℕ) :
    ∑ e ∈ Finset.range n, u e * B ^ e < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hu n
    have h3 : u n * B ^ n ≤ (B - 1) * B ^ n := Nat.mul_le_mul_right _ (by omega)
    have h4 : (B - 1) * B ^ n + B ^ n = B ^ n * B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · omega
      · rw [Nat.sub_one_mul, Nat.mul_comm]; have : B ^ n ≤ B ^ n * B := Nat.le_mul_of_pos_right _ h
        omega
    omega

/-- The value is below `B^D`. -/
theorem value_lt (m : ℕ → ℕ) (PG D B V : ℕ) (hB : 0 < B) : value m PG D B V < B ^ D :=
  sum_digits_lt _ (fun _ => Nat.mod_lt _ hB) D

/-- The invariant of `jLoop`. -/
private def JInv (m : ℕ → ℕ) (V D B ROWP : ℕ) (k : ℕ) (y : Data 14) : Prop :=
  y.regs rowp = ROWP ∧ y.regs v = V ∧ y.regs dd = D ∧ y.regs bb = B ∧ y.regs one = 1 ∧
    y.mem = m ∧ y.regs pwj = B ^ k ∧
    y.regs acc = (∑ e ∈ Finset.range k, m (ROWP + e) * (V / B ^ e % B)) % B

private theorem j_step {w : ℕ} {m : ℕ → ℕ} {V D B ROWP F : ℕ} (hB : 2 ≤ B) (hV : V < B ^ D)
    (hfit : Fits w (F + B ^ D + B * B)) (hR : ROWP + D ≤ F) (hA : ∀ e < D, m (ROWP + e) < B)
    (y : Data 14) (hy : JInv m V D B ROWP (y.regs j) y) (hlt : y.regs j < D) :
    ∃ z, ExecWithin w jBody y z 9 ∧ JInv m V D B ROWP (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hr, hv, hd, hb, h1, hm, hpwj, hacc⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hpwj hacc hlt ⊢
  set S := ∑ e ∈ Finset.range k, m (ROWP + e) * (V / B ^ e % B) with hS
  have ha := hA k hlt
  have hdig : V / B ^ k % B < B := Nat.mod_lt _ (by omega)
  have hab : m (ROWP + k) * (V / B ^ k % B) ≤ (B - 1) * (B - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hBB : (B - 1) * (B - 1) + B ≤ B * B := by
    have : (B - 1) * (B - 1) + B = B * B - B + 1 := by
      cases B with
      | zero => omega
      | succ B => simp [Nat.succ_mul, Nat.mul_succ]; omega
    omega
  have hS3 : S % B < B := Nat.mod_lt _ (by omega)
  have hpow : B ^ k * B ≤ B ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hDB : D < B ^ D := Nat.lt_pow_self (by omega)
  have f₁ : Fits w (ROWP + k) := hfit.of_le (by omega)
  have f₂ : Fits w (V / B ^ k) := hfit.of_le (by have := Nat.div_le_self V (B ^ k); omega)
  have f₃ : Fits w (B ^ k * B) := hfit.of_le (by omega)
  have f₄ : Fits w (k + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (m (ROWP + k) * (V / B ^ k % B)) := hfit.of_le (by nlinarith)
  have f₆ : Fits w (S % B + m (ROWP + k) * (V / B ^ k % B)) := hfit.of_le (by nlinarith)
  have f₇ : Fits w (V / B ^ k % B) := hfit.of_le (by nlinarith)
  have f₈ : Fits w ((S % B + m (ROWP + k) * (V / B ^ k % B)) % B) := f₆.of_le (Nat.mod_le _ _)
  unfold jBody
  wram_exec [hr, hk, hm, hv, hpwj, hb, hacc, h1]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hr], by wram_simp [hv], by wram_simp [hd], by wram_simp [hb],
    by wram_simp [h1], by wram_simp [hm], by wram_simp; rw [pow_succ], ?_⟩
  wram_simp
  rw [Finset.sum_range_succ, ← hS, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- The invariant of `iLoop`. -/
private def IInv (m : ℕ → ℕ) (V D B PG : ℕ) (k : ℕ) (y : Data 14) : Prop :=
  y.regs v = V ∧ y.regs dd = D ∧ y.regs bb = B ∧ y.regs one = 1 ∧ y.mem = m ∧
    y.regs rowp = PG + k * D ∧ y.regs pwi = B ^ k ∧
    y.regs res = ∑ e ∈ Finset.range k,
      ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / B ^ f % B)) % B) * B ^ e

private theorem i_step {w : ℕ} {m : ℕ → ℕ} {V D B PG F : ℕ} (hB : 2 ≤ B) (hV : V < B ^ D)
    (hfit : Fits w (F + B ^ D + B * B)) (hPG : PG + D * D ≤ F) (hA : ∀ e < D * D, m (PG + e) < B)
    (y : Data 14) (hy : IInv m V D B PG (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w iBody y z (11 * D + 10) ∧ IInv m V D B PG (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hv, hd, hb, h1, hm, hr, hpwi, hres⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hr hpwi hres hlt ⊢
  have hkD : (k + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
  have hkD' : (k + 1) * D = k * D + D := Nat.succ_mul _ _
  have hrow : ∀ e < D, m (PG + k * D + e) < B := fun e he => by
    rw [Nat.add_assoc]
    exact hA _ (by omega)
  have f₀ : Fits w 1 := hfit.of_le (by have : 1 ≤ B ^ D := Nat.one_le_pow _ _ (by omega); omega)
  unfold iBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hP : JInv m V D B (PG + k * D) (y₁.regs j) y₁ := by
    rw [hy₁j]
    subst hy₁
    exact ⟨by wram_simp [hr], by wram_simp [hv], by wram_simp [hd], by wram_simp [hb],
      by wram_simp [h1], by wram_simp [hm], by wram_simp; simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨e₁, e₂, e₃, e₄, e₅, e₆, -, e₈⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := dd) (body := jBody) (JInv m V D B (PG + k * D)) (fun y hy => hy.2.2.1)
    (j_step hB hV hfit (by omega) hrow) (by omega) hP
  have g₁ : y₂.regs pwi = B ^ k := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpwi]
  have g₂ : y₂.regs res = ∑ e ∈ Finset.range k,
      ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / B ^ f % B)) % B) * B ^ e := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hres]
  have g₃ : y₂.regs i = k := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hk]
  rw [hy₁j, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  set Q := (∑ f ∈ Finset.range D, m (PG + k * D + f) * (V / B ^ f % B)) % B with hQ
  set R := ∑ e ∈ Finset.range k,
      ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / B ^ f % B)) % B) * B ^ e with hR
  have hQ3 : Q < B := Nat.mod_lt _ (by omega)
  have hRlt : R < B ^ k := sum_digits_lt
    (fun e => (∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / B ^ f % B)) % B)
    (fun e => Nat.mod_lt _ (by omega)) k
  have hpow : B ^ k * B ≤ B ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hQp : Q * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ (by omega)
  have hQp' : (B - 1) * B ^ k + B ^ k = B ^ k * B := by
    rw [Nat.sub_one_mul, Nat.mul_comm]
    have : B ^ k ≤ B ^ k * B := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hDB : D < B ^ D := Nat.lt_pow_self (by omega)
  have f₁ : Fits w (Q * B ^ k) := hfit.of_le (by omega)
  have f₂ : Fits w (R + Q * B ^ k) := hfit.of_le (by omega)
  have f₃ : Fits w (B ^ k * B) := hfit.of_le (by omega)
  have f₄ : Fits w (PG + k * D + D) := hfit.of_le (by omega)
  have f₅ : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [e₈, g₁, g₂, e₃, e₁, e₂, g₃, e₅, e₄]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [e₂], by wram_simp [e₃], by wram_simp [e₄], by wram_simp [e₅],
    by wram_simp [e₆], ?_, by wram_simp [g₁, e₄]; rw [pow_succ], ?_⟩
  · wram_simp [e₁, e₃]
    rw [hkD']
    omega
  · wram_simp [g₂, e₈, g₁]
    rw [Finset.sum_range_succ]

/-- **Matrix times digit vector in base `b`.** With a `D × D` matrix with entries below `B ≥ 2` at
`PG` (row-major) below `F`, a number `V < B^D` in `v`, `D` in `dd`, `B` in `bb`, and
`F + B^D + B²` fitting a word, `program` puts `value m PG D B V` (the matrix times the vector of the
base-`B` digits of `V`, entries reduced modulo `B`, re-encoded in base `B`) in `res` within
`D (11 D + 12) + 8` instructions. Memory and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 14) {D B V PG F : ℕ} (hB : 2 ≤ B) (hpg : x.regs pg = PG)
    (hv : x.regs v = V) (hd : x.regs dd = D) (hb : x.regs bb = B) (hV : V < B ^ D)
    (hA : ∀ e < D * D, x.mem (PG + e) < B) (hPG : PG + D * D ≤ F)
    (hfit : Fits w (F + B ^ D + B * B)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs res = value x.mem PG D B V ∧
      y.mem = x.mem ∧ y.regs pg = PG ∧ y.regs v = V ∧ y.regs dd = D ∧ y.regs bb = B := by
  have fPG : Fits w PG := hfit.of_le (by omega)
  have f₁ : Fits w 1 := hfit.of_le (by have : 1 ≤ B ^ D := Nat.one_le_pow _ _ (by omega); omega)
  unfold program time
  wram_exec [hpg]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : IInv x.mem V D B PG (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hv], by wram_simp [hd], by wram_simp [hb], by wram_simp, by wram_simp,
      by wram_simp [hpg]; simp, by wram_simp; simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨e₁, e₂, e₃, -, e₅, -, -, e₈⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := dd) (body := iBody) (IInv x.mem V D B PG) (fun y hy => hy.2.1)
    (i_step hB hV hfit hPG hA) (by omega) hP
  have g₁ : y₂.regs pg = PG := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpg]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  refine ⟨by nlinarith, e₈, e₅, g₁, e₁, e₂, e₃⟩

/-- `MatVecBW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (x : Data r)
    {D B V PG F : ℕ} (hB : 2 ≤ B) (hpg : x.regs (g pg) = PG) (hv : x.regs (g v) = V)
    (hd : x.regs (g dd) = D) (hb : x.regs (g bb) = B) (hV : V < B ^ D)
    (hA : ∀ e < D * D, x.mem (PG + e) < B) (hPG : PG + D * D ≤ F)
    (hfit : Fits w (F + B ^ D + B * B)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D) ∧
      y.regs (g res) = value x.mem PG D B V ∧ y.mem = x.mem ∧ y.regs (g pg) = PG ∧
      y.regs (g v) = V ∧ y.regs (g dd) = D ∧ y.regs (g bb) = B ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hB hpg hv hd hb hV hA hPG hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end MatVecBW

/-- `MatVecBW.value` depends only on the cells of the matrix. -/
theorem MatVecBW.value_congr {m m' : ℕ → ℕ} {PG D B V : ℕ}
    (h : ∀ e < D * D, m' (PG + e) = m (PG + e)) :
    MatVecBW.value m' PG D B V = MatVecBW.value m PG D B V := by
  unfold MatVecBW.value
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  congr 2
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.mem_range] at hf
  have : e * D + f < D * D := by
    have : (e + 1) * D ≤ D * D := Nat.mul_le_mul_right _ he
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.add_assoc, h _ this]

/-! ### `ResPermW`: the map of `MatVecBW` on all `b^D` numbers, with an offset -/

namespace ResPermW

/-- Bank register `MatVecBW.pg`. -/
abbrev mpg : Fin 24 := 0
/-- Bank register `MatVecBW.v`. -/
abbrev mv : Fin 24 := 1
/-- Bank register `MatVecBW.dd`. -/
abbrev mdd : Fin 24 := 2
/-- Bank register `MatVecBW.bb`. -/
abbrev mbb : Fin 24 := 3
/-- Bank register `MatVecBW.res`. -/
abbrev mres : Fin 24 := 4
/-- The address of the matrix (preserved). -/
abbrev pr : Fin 24 := 14
/-- The dimension `D` (preserved). -/
abbrev nd : Fin 24 := 15
/-- The base `b` (preserved). -/
abbrev base : Fin 24 := 16
/-- The offset added to every value (preserved). -/
abbrev off : Fin 24 := 17
/-- The address of the first output cell (preserved). -/
abbrev dst : Fin 24 := 18
/-- Loop index. -/
abbrev k : Fin 24 := 19
/-- `b^D`. -/
abbrev lim : Fin 24 := 20
/-- Scratch. -/
abbrev t : Fin 24 := 21
/-- Constant one. -/
abbrev one : Fin 24 := 22
/-- Address scratch. -/
abbrev a : Fin 24 := 23

/-- `lim ← b lim`. -/
def powBody : Code .standard 24 := ram[ lim ← lim * base; k ← k + one ]

/-- `b^D`, from `lim = 1`. -/
def powLoop : Code .standard 24 := .loop (.lt k nd) powBody

/-- The value of the number `k`, stored at `dst + k`. -/
def body : Code .standard 24 := ram[
  mpg ← pr; mv ← k; mdd ← nd; mbb ← base; ⟪MatVecBW.program.rename (natBank (by norm_num))⟫;
  t ← mres + off; a ← dst + k; *a ← t; k ← k + one ]

/-- All numbers below `b^D`. -/
def loop : Code .standard 24 := .loop (.lt k lim) body

/-- Compute `b^D`, then store `off + value k` at `dst + k` for every `k < b^D`. -/
def program : Code .standard 24 := ram[ one ← #1; lim ← #1; k ← #0; ⟪powLoop⟫; k ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (D B : ℕ) : ℕ := B ^ D * (MatVecBW.time D + 11) + 4 * D + 10

/-- The invariant of `powLoop`. -/
private def PInv (x : Data 24) (B : ℕ) (c : ℕ) (y : Data 24) : Prop :=
  y.regs lim = B ^ c ∧ y.regs base = x.regs base ∧ y.regs nd = x.regs nd ∧ y.regs one = 1 ∧
    y.mem = x.mem ∧ ∀ r : Fin 24, r ≠ lim → r ≠ k → y.regs r = x.regs r ∨ r = one

/-- The invariant of `loop` after `c` numbers. -/
private def LInv (x : Data 24) (D B PR DST OFF : ℕ) (c : ℕ) (y : Data 24) : Prop :=
  y.regs pr = PR ∧ y.regs nd = D ∧ y.regs base = B ∧ y.regs off = OFF ∧ y.regs dst = DST ∧
    y.regs lim = B ^ D ∧ y.regs one = 1 ∧
    (∀ e, (e < DST ∨ DST + c ≤ e) → y.mem e = x.mem e) ∧
    ∀ c' < c, y.mem (DST + c') = OFF + MatVecBW.value x.mem PR D B c'

/-- **`b^D` values with an offset.** With a `D × D` matrix with entries below `B ≥ 2` at `PR`,
disjoint from the output cells `[DST, DST + B^D)`, all below `F`, the offset `OFF` with
`OFF + B^D ≤ F`, and `F + B^D + B²` fitting a word, `program` stores
`OFF + MatVecBW.value m PR D B k` at `DST + k` for every `k < B^D`, within
`B^D (MatVecBW.time D + 11) + 4 D + 10` instructions. Memory outside the output cells and the
input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {D B PR DST OFF F : ℕ} (hB : 2 ≤ B) (hpr : x.regs pr = PR)
    (hnd : x.regs nd = D) (hbase : x.regs base = B) (hoff : x.regs off = OFF)
    (hdst : x.regs dst = DST) (hA : ∀ e < D * D, x.mem (PR + e) < B) (hPR : PR + D * D ≤ F)
    (hdisj : DST + B ^ D ≤ PR ∨ PR + D * D ≤ DST) (hDST : DST + B ^ D ≤ F)
    (hoffF : OFF + B ^ D ≤ F) (hfit : Fits w (F + B ^ D + B * B)) :
    ∃ y, ExecWithin w program x y (time D B) ∧
      (∀ c < B ^ D, y.mem (DST + c) = OFF + MatVecBW.value x.mem PR D B c) ∧
      (∀ e, (e < DST ∨ DST + B ^ D ≤ e) → y.mem e = x.mem e) ∧
      y.regs pr = PR ∧ y.regs nd = D ∧ y.regs base = B ∧ y.regs off = OFF ∧
      y.regs dst = DST := by
  have hpos : 0 < B ^ D := Nat.pow_pos (by omega)
  have hDB : D < B ^ D := Nat.lt_pow_self (by omega)
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hP₀ : PInv x B (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp; simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun r h₁ h₂ => ?_⟩
    by_cases h₃ : r = one
    · exact Or.inr h₃
    · left; wram_simp
  obtain ⟨y₂, hy₂, ⟨hlim₂, hbase₂, hnd₂, hone₂, hmem₂, hregs₂⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := nd) (body := powBody) (N := D) (T := 2)
      (PInv x B) (fun y hy => hy.2.2.1.trans hnd)
      (fun y hy hlt => by
        obtain ⟨hl, hb, hn, h1, hm, hr⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hl hlt ⊢
        have hpow : B ^ c * B ≤ B ^ D := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have fa : Fits w (B ^ c * B) := hfit.of_le (by omega)
        have fb : Fits w (c + 1) := hfit.of_le (by omega)
        unfold powBody
        wram_exec [hl, hb, hbase, hc, h1]
        refine ⟨⟨by wram_simp; rw [pow_succ], by wram_simp [hb], by wram_simp [hn],
          by wram_simp [h1], by wram_simp [hm], fun r h₁ h₂ => ?_⟩, by wram_simp⟩
        wram_simp
        exact hr r h₁ h₂)
      (by rw [hy₁k]; exact Nat.zero_le _) hP₀
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have r₂ : ∀ r : Fin 24, r ≠ lim → r ≠ k → r ≠ one → y₂.regs r = x.regs r := fun r h₁ h₂ h₃ =>
    (hregs₂ r h₁ h₂).resolve_right h₃
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃k : y₃.regs k = 0 := by subst hy₃; wram_simp
  have hL₀ : LInv x D B PR DST OFF (y₃.regs k) y₃ := by
    rw [hy₃k]
    subst hy₃
    refine ⟨by wram_simp [r₂ pr (by decide) (by decide) (by decide), hpr],
      by wram_simp [hnd₂, hnd], by wram_simp [hbase₂, hbase],
      by wram_simp [r₂ off (by decide) (by decide) (by decide), hoff],
      by wram_simp [r₂ dst (by decide) (by decide) (by decide), hdst],
      by wram_simp [hlim₂, hnd], by wram_simp [hone₂], fun e _ => by wram_simp [hmem₂],
      fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
  have hval : ∀ (m : ℕ → ℕ), (∀ e < D * D, m (PR + e) = x.mem (PR + e)) → ∀ c,
      MatVecBW.value m PR D B c = MatVecBW.value x.mem PR D B c :=
    fun m hm c => MatVecBW.value_congr hm
  obtain ⟨y₄, hy₄, ⟨g₁, g₂, g₃, g₄, g₅, -, -, gmem, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := lim) (body := body) (N := B ^ D)
      (T := MatVecBW.time D + 9) (LInv x D B PR DST OFF) (fun y hy => hy.2.2.2.2.2.1)
      (fun y hy hlt => by
        obtain ⟨hpr', hnd', hbase', hoff', hdst', hlim', hone', hmem', hout'⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hmem' hout' hlt ⊢
        have hAy : ∀ e < D * D, y.mem (PR + e) = x.mem (PR + e) := fun e he =>
          hmem' _ (by rcases hdisj with h | h <;> omega)
        unfold body
        wram_exec [hpr', hc, hnd', hbase']
        refine WP.name fun z₁ hz₁ => ?_
        have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
        wram_call (MatVecBW.exec (z₁.comap (natBank (k := 14) (n := 24) (by norm_num)))
            (D := D) (B := B) (V := c) (PG := PR) (F := F) hB
            (by show z₁.regs mpg = PR; subst hz₁; wram_simp [hpr'])
            (by show z₁.regs mv = c; subst hz₁; wram_simp [hc])
            (by show z₁.regs mdd = D; subst hz₁; wram_simp [hnd'])
            (by show z₁.regs mbb = B; subst hz₁; wram_simp [hbase'])
            (by omega)
            (fun e he => by show z₁.mem (PR + e) < B; rw [em₁, hAy e he]; exact hA e he)
            hPR hfit)
          renamed (natBank_injective _) with z₂ ⟨⟨hres₂, hm₂, -, -, -, -⟩, hout₂⟩
        have k₂ : ∀ r : Fin 24, 14 ≤ r.val → z₂.regs r = z₁.regs r :=
          fun r hr => hout₂ r (natBank_ne _ hr)
        have hres₂' : z₂.regs mres = MatVecBW.value x.mem PR D B c := by
          have h' : z₂.regs mres = MatVecBW.value z₁.mem PR D B c := hres₂
          rw [h', em₁]
          exact hval y.mem hAy c
        have hm₂' : z₂.mem = y.mem := by rw [← em₁]; exact hm₂
        have z₂off : z₂.regs off = OFF := by
          rw [k₂ off (by decide)]; subst hz₁; wram_simp [hoff']
        have z₂dst : z₂.regs dst = DST := by
          rw [k₂ dst (by decide)]; subst hz₁; wram_simp [hdst']
        have z₂k : z₂.regs k = c := by rw [k₂ k (by decide)]; subst hz₁; wram_simp [hc]
        have z₂one : z₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hz₁; wram_simp [hone']
        have hvlt := MatVecBW.value_lt x.mem PR D B c (by omega)
        have fa : Fits w (MatVecBW.value x.mem PR D B c + OFF) := hfit.of_le (by omega)
        have fb : Fits w (DST + c) := hfit.of_le (by omega)
        have fc : Fits w (c + 1) := hfit.of_le (by omega)
        wram_exec [hres₂', z₂off, z₂dst, z₂k, z₂one]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e he => ?_, fun c' hc' => ?_⟩,
          by wram_simp [z₂k]⟩
        · wram_simp; rw [k₂ pr (by decide)]; subst hz₁; wram_simp [hpr']
        · wram_simp; rw [k₂ nd (by decide)]; subst hz₁; wram_simp [hnd']
        · wram_simp; rw [k₂ base (by decide)]; subst hz₁; wram_simp [hbase']
        · wram_simp [z₂off]
        · wram_simp [z₂dst]
        · wram_simp; rw [k₂ lim (by decide)]; subst hz₁; wram_simp [hlim']
        · wram_simp [z₂one]
        · wram_simp
          rw [hm₂']
          exact hmem' e (by omega)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
          · wram_simp
            rw [hm₂']
            exact hout' c' hc'
          · wram_simp
            omega)
      (by rw [hy₃k]; exact Nat.zero_le _) hL₀
  rw [hy₃k, Nat.sub_zero] at hy₄
  subst hy₃
  refine WP.of_execWithin hy₄ ⟨by unfold MatVecBW.time at *; nlinarith, gout, gmem, g₁, g₂, g₃, g₄, g₅⟩

/-- `ResPermW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (x : Data r)
    {D B PR DST OFF F : ℕ} (hB : 2 ≤ B) (hpr : x.regs (g pr) = PR) (hnd : x.regs (g nd) = D)
    (hbase : x.regs (g base) = B) (hoff : x.regs (g off) = OFF) (hdst : x.regs (g dst) = DST)
    (hA : ∀ e < D * D, x.mem (PR + e) < B) (hPR : PR + D * D ≤ F)
    (hdisj : DST + B ^ D ≤ PR ∨ PR + D * D ≤ DST) (hDST : DST + B ^ D ≤ F)
    (hoffF : OFF + B ^ D ≤ F) (hfit : Fits w (F + B ^ D + B * B)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D B) ∧
      (∀ c < B ^ D, y.mem (DST + c) = OFF + MatVecBW.value x.mem PR D B c) ∧
      (∀ e, (e < DST ∨ DST + B ^ D ≤ e) → y.mem e = x.mem e) ∧
      y.regs (g pr) = PR ∧ y.regs (g nd) = D ∧ y.regs (g base) = B ∧ y.regs (g off) = OFF ∧
      y.regs (g dst) = DST ∧ ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec (x.comap g) hB hpr hnd hbase hoff hdst hA hPR hdisj hDST hoffF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ResPermW

/-! ### `OffsetCopyW` and `IdFillW`: word arrays with an offset -/

namespace OffsetCopyW

/-- The address of the source array (preserved). -/
abbrev src : Fin 8 := 0
/-- The address of the destination array (preserved). -/
abbrev dst : Fin 8 := 1
/-- The number of words (preserved). -/
abbrev nn : Fin 8 := 2
/-- The offset (preserved). -/
abbrev off : Fin 8 := 3
/-- Loop index. -/
abbrev k : Fin 8 := 4
/-- Scratch. -/
abbrev t : Fin 8 := 5
/-- Address scratch. -/
abbrev a : Fin 8 := 6
/-- Constant one. -/
abbrev one : Fin 8 := 7

/-- Copy word `k` with the offset. -/
def body : Code .standard 8 := ram[ a ← src + k; t ← *a; t ← t + off; a ← dst + k; *a ← t; k ← k + one ]

/-- All words. -/
def loop : Code .standard 8 := .loop (.lt k nn) body

/-- `dst[k] ← off + src[k]` for `k < n`. -/
def program : Code .standard 8 := ram[ one ← #1; k ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 8 * n + 4

/-- **Copy with an offset.** With disjoint arrays `[SRC, SRC + n)` and `[DST, DST + n)` below `F`,
`OFF + src[k] ≤ F` and `F + 1` fitting a word, `program` stores `OFF + src[k]` at `DST + k` for
`k < n` within `8 n + 4` instructions; memory outside the destination and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x : Data 8) {SRC DST n OFF F : ℕ} (hsrc : x.regs src = SRC)
    (hdst : x.regs dst = DST) (hn : x.regs nn = n) (hoff : x.regs off = OFF)
    (hdisj : SRC + n ≤ DST ∨ DST + n ≤ SRC) (hSRC : SRC + n ≤ F) (hDST : DST + n ≤ F)
    (hval : ∀ c < n, OFF + x.mem (SRC + c) ≤ F) (hfit : Fits w (F + 1)) :
    ∃ y, ExecWithin w program x y (time n) ∧ (∀ c < n, y.mem (DST + c) = OFF + x.mem (SRC + c)) ∧
      (∀ e, (e < DST ∨ DST + n ≤ e) → y.mem e = x.mem e) ∧ y.regs src = SRC ∧
      y.regs dst = DST ∧ y.regs nn = n ∧ y.regs off = OFF := by
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, -, gmem, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := nn) (body := body) (N := n) (T := 6)
      (fun c y => y.regs src = SRC ∧ y.regs dst = DST ∧ y.regs nn = n ∧ y.regs off = OFF ∧
        y.regs one = 1 ∧ (∀ e, (e < DST ∨ DST + c ≤ e) → y.mem e = x.mem e) ∧
        ∀ c' < c, y.mem (DST + c') = OFF + x.mem (SRC + c'))
      (fun y hy => hy.2.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, hmem, hout⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hmem hout hlt ⊢
        have hs : y.mem (SRC + c) = x.mem (SRC + c) := hmem _ (by omega)
        have fa : Fits w (SRC + c) := hfit.of_le (by omega)
        have fb : Fits w (x.mem (SRC + c) + OFF) := hfit.of_le (by have := hval c hlt; omega)
        have fc : Fits w (DST + c) := hfit.of_le (by omega)
        have fd : Fits w (c + 1) := hfit.of_le (by omega)
        unfold body
        wram_exec [h₁, hc, hs, h₄, h₂, h₅]
        refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
          by wram_simp [h₅], fun e he => ?_, fun c' hc' => ?_⟩, by wram_simp⟩
        · wram_simp
          exact hmem e (by omega)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
          · wram_simp
            exact hout c' hc'
          · wram_simp
            omega)
      (by rw [hy₁k]; exact Nat.zero_le _)
      (by
        rw [hy₁k]
        subst hy₁
        exact ⟨by wram_simp [hsrc], by wram_simp [hdst], by wram_simp [hn], by wram_simp [hoff],
          by wram_simp, fun e _ => by wram_simp, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩)
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  exact WP.of_execWithin hy₂ ⟨by omega, gout, gmem, g₁, g₂, g₃, g₄⟩

/-- `OffsetCopyW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 8 → Fin r) (hg : g.Injective) (x : Data r)
    {SRC DST n OFF F : ℕ} (hsrc : x.regs (g src) = SRC) (hdst : x.regs (g dst) = DST)
    (hn : x.regs (g nn) = n) (hoff : x.regs (g off) = OFF)
    (hdisj : SRC + n ≤ DST ∨ DST + n ≤ SRC) (hSRC : SRC + n ≤ F) (hDST : DST + n ≤ F)
    (hval : ∀ c < n, OFF + x.mem (SRC + c) ≤ F) (hfit : Fits w (F + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧
      (∀ c < n, y.mem (DST + c) = OFF + x.mem (SRC + c)) ∧
      (∀ e, (e < DST ∨ DST + n ≤ e) → y.mem e = x.mem e) ∧ y.regs (g src) = SRC ∧
      y.regs (g dst) = DST ∧ y.regs (g nn) = n ∧ y.regs (g off) = OFF ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hsrc hdst hn hoff hdisj hSRC hDST hval hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end OffsetCopyW

namespace IdFillW

/-- The address of the destination array (preserved). -/
abbrev dst : Fin 7 := 0
/-- The number of words (preserved). -/
abbrev nn : Fin 7 := 1
/-- The offset (preserved). -/
abbrev off : Fin 7 := 2
/-- Loop index. -/
abbrev k : Fin 7 := 3
/-- Scratch. -/
abbrev t : Fin 7 := 4
/-- Address scratch. -/
abbrev a : Fin 7 := 5
/-- Constant one. -/
abbrev one : Fin 7 := 6

/-- Store `off + k` at `dst + k`. -/
def body : Code .standard 7 := ram[ t ← k + off; a ← dst + k; *a ← t; k ← k + one ]

/-- All words. -/
def loop : Code .standard 7 := .loop (.lt k nn) body

/-- `dst[k] ← off + k` for `k < n`. -/
def program : Code .standard 7 := ram[ one ← #1; k ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 6 * n + 4

/-- **The identity with an offset.** With `[DST, DST + n)` below `F`, `OFF + n ≤ F` and `F + 1`
fitting a word, `program` stores `OFF + k` at `DST + k` for `k < n` within `6 n + 4` instructions; memory
outside the destination and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 7) {DST n OFF F : ℕ} (hdst : x.regs dst = DST) (hn : x.regs nn = n)
    (hoff : x.regs off = OFF) (hDST : DST + n ≤ F) (hval : OFF + n ≤ F) (hfit : Fits w (F + 1)) :
    ∃ y, ExecWithin w program x y (time n) ∧ (∀ c < n, y.mem (DST + c) = OFF + c) ∧
      (∀ e, (e < DST ∨ DST + n ≤ e) → y.mem e = x.mem e) ∧ y.regs dst = DST ∧ y.regs nn = n ∧
      y.regs off = OFF := by
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, -, gmem, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := k) (limit := nn) (body := body) (N := n) (T := 4)
      (fun c y => y.regs dst = DST ∧ y.regs nn = n ∧ y.regs off = OFF ∧ y.regs one = 1 ∧
        (∀ e, (e < DST ∨ DST + c ≤ e) → y.mem e = x.mem e) ∧ ∀ c' < c, y.mem (DST + c') = OFF + c')
      (fun y hy => hy.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, hmem, hout⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
        rw [hc] at hmem hout hlt ⊢
        have fb : Fits w (c + OFF) := hfit.of_le (by omega)
        have fc : Fits w (DST + c) := hfit.of_le (by omega)
        have fd : Fits w (c + 1) := hfit.of_le (by omega)
        unfold body
        wram_exec [hc, h₃, h₁, h₄]
        refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
          fun e he => ?_, fun c' hc' => ?_⟩, by wram_simp⟩
        · wram_simp
          exact hmem e (by omega)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
          · wram_simp
            exact hout c' hc'
          · wram_simp
            omega)
      (by rw [hy₁k]; exact Nat.zero_le _)
      (by
        rw [hy₁k]
        subst hy₁
        exact ⟨by wram_simp [hdst], by wram_simp [hn], by wram_simp [hoff], by wram_simp,
          fun e _ => by wram_simp, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩)
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  exact WP.of_execWithin hy₂ ⟨by omega, gout, gmem, g₁, g₂, g₃⟩

/-- `IdFillW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 7 → Fin r) (hg : g.Injective) (x : Data r)
    {DST n OFF F : ℕ} (hdst : x.regs (g dst) = DST) (hn : x.regs (g nn) = n)
    (hoff : x.regs (g off) = OFF) (hDST : DST + n ≤ F) (hval : OFF + n ≤ F)
    (hfit : Fits w (F + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ (∀ c < n, y.mem (DST + c) = OFF + c) ∧
      (∀ e, (e < DST ∨ DST + n ≤ e) → y.mem e = x.mem e) ∧ y.regs (g dst) = DST ∧
      y.regs (g nn) = n ∧ y.regs (g off) = OFF ∧ ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hdst hn hoff hDST hval hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IdFillW

/-! ### `Mat3OfPermW`: the reduction modulo 3 from the permutation -/

namespace Mat3OfPermW

open Algorithm

/-- The address of the permutation `permOf3 g` (`PermAt`; preserved). -/
abbrev pp : Fin 12 := 0
/-- The dimension (preserved). -/
abbrev dd : Fin 12 := 1
/-- The address of the output matrix (preserved). -/
abbrev dst : Fin 12 := 2
/-- Row index. -/
abbrev i : Fin 12 := 3
/-- Column index. -/
abbrev j : Fin 12 := 4
/-- `3^j`. -/
abbrev pw3j : Fin 12 := 5
/-- The number of column `j`. -/
abbrev v : Fin 12 := 6
/-- `3^i`. -/
abbrev pwi : Fin 12 := 7
/-- Address scratch. -/
abbrev a : Fin 12 := 8
/-- Scratch. -/
abbrev t : Fin 12 := 9
/-- Constant three. -/
abbrev three : Fin 12 := 10
/-- Constant one. -/
abbrev one : Fin 12 := 11

/-- Store digit `i` of `v` at `dst + i d + j`. -/
def iBody : Code .standard 12 := ram[
  t ← v / pwi; t ← t % three; a ← i * dd; a ← a + j; a ← dst + a; *a ← t; pwi ← pwi * three;
  i ← i + one ]

/-- Column `j`. -/
def iLoop : Code .standard 12 := .loop (.lt i dd) iBody

/-- Read the number `permOf3 g (3^j)` of column `j` and store its digits. -/
def jBody : Code .standard 12 := ram[
  a ← pp + one; a ← a + pw3j; v ← *a; pwi ← #1; i ← #0; ⟪iLoop⟫; pw3j ← pw3j * three;
  j ← j + one ]

/-- All columns. -/
def jLoop : Code .standard 12 := .loop (.lt j dd) jBody

/-- `mod3Mat g` at `dst`, from `permOf3 g` at `pp`. -/
def program : Code .standard 12 := ram[ one ← #1; three ← #3; pw3j ← #1; j ← #0; ⟪jLoop⟫ ]

/-- The instruction bound. -/
def time (D : ℕ) : ℕ := D * (10 * D + 11) + 6

/-- The invariant of `iLoop` (column `J` with number `V`), from the memory `m₀`. -/
private def IInv (m₀ : ℕ → ℕ) (D DST J V : ℕ) (c : ℕ) (y : Data 12) : Prop :=
  y.regs dd = D ∧ y.regs dst = DST ∧ y.regs j = J ∧ y.regs v = V ∧ y.regs three = 3 ∧
    y.regs one = 1 ∧ y.regs pwi = 3 ^ c ∧
    (∀ e, (∀ i' < c, e ≠ DST + i' * D + J) → y.mem e = m₀ e) ∧
    ∀ i' < c, y.mem (DST + i' * D + J) = V / 3 ^ i' % 3

private theorem i_step {w : ℕ} {m₀ : ℕ → ℕ} {D DST J V F : ℕ} (hJ : J < D) (hV : V < 3 ^ D)
    (hDST : DST + D * D ≤ F) (hfit : Fits w (F + 3 ^ D + 8)) (y : Data 12)
    (hy : IInv m₀ D DST J V (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w iBody y z 8 ∧ IInv m₀ D DST J V (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hmem, hout⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
  rw [hc] at h₇ hmem hout hlt ⊢
  have hcD : c * D + J < D * D := by
    have : (c + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDD : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (V / 3 ^ c) := hfit.of_le (by have := Nat.div_le_self V (3 ^ c); omega)
  have f₂ : Fits w (V / 3 ^ c % 3) := f₁.of_le (Nat.mod_le _ _)
  have f₃ : Fits w (c * D) := hfit.of_le (by omega)
  have f₄ : Fits w (c * D + J) := hfit.of_le (by omega)
  have f₅ : Fits w (DST + (c * D + J)) := hfit.of_le (by omega)
  have f₆ : Fits w (3 ^ c * 3) := hfit.of_le (by omega)
  have f₇ : Fits w (c + 1) := hfit.of_le (by omega)
  unfold iBody
  wram_exec [h₄, h₇, h₅, hc, h₁, h₃, h₂, h₆]
  refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
    by wram_simp [h₅], by wram_simp [h₆], by wram_simp; rw [pow_succ], fun e he => ?_,
    fun i' hi' => ?_⟩, by wram_simp⟩
  · have hne : e ≠ DST + (c * D + J) := by rw [← Nat.add_assoc]; exact he c (by omega)
    wram_simp
    exact hmem e fun i'' hi'' => he i'' (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
    · have hne : DST + i' * D + J ≠ DST + (c * D + J) := by
        intro h
        have : i' * D = c * D := by omega
        have := Nat.eq_of_mul_eq_mul_right (by omega) this
        omega
      wram_simp
      exact hout i' hi'
    · have he : DST + i' * D + J = DST + (i' * D + J) := by omega
      rw [he]
      wram_simp

/-- The invariant of `jLoop` after `c` columns. -/
private def JInv (x : Data 12) (D PP DST : ℕ) (c : ℕ) (y : Data 12) : Prop :=
  y.regs pp = PP ∧ y.regs dd = D ∧ y.regs dst = DST ∧ y.regs three = 3 ∧ y.regs one = 1 ∧
    y.regs pw3j = 3 ^ c ∧ (∀ e, (e < DST ∨ DST + D * D ≤ e) → y.mem e = x.mem e) ∧
    ∀ j' < c, ∀ i' < D, y.mem (DST + i' * D + j') = x.mem (PP + 1 + 3 ^ j') / 3 ^ i' % 3

/-- **The reduction modulo 3 from the permutation.** With `permOf3 g` at `PP` (`PermAt`) below `F`,
the output cells `[DST, DST + D²)` below `F` and disjoint from it, and `F + 3^D + 8` fitting a
word, `program` writes `mod3Mat g` (row-major, `Mat3At`) at `DST` within `D (10 D + 11) + 6`
instructions: the entry `(i, j)` is the digit `i` of `permOf3 g (3^j)` (`mod3Mat_val_eq_perm`).
Memory outside the output cells and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {D PP DST F : ℕ} {g : GL (Fin D) ℤ} (hpp : x.regs pp = PP)
    (hdd : x.regs dd = D) (hdst : x.regs dst = DST) (hP : PermAt w x.mem PP (permOf3 g) F)
    (hDST : DST + D * D ≤ F) (hdisj : PP + 1 + 3 ^ D ≤ DST ∨ DST + D * D ≤ PP)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w program x y (time D) ∧ Mat3At y.mem DST (mod3Mat g.1) ∧
      (∀ e, (e < DST ∨ DST + D * D ≤ e) → y.mem e = x.mem e) ∧ y.regs pp = PP ∧
      y.regs dd = D ∧ y.regs dst = DST := by
  obtain ⟨hPF, hPN, hPσ⟩ := hP
  have hDD : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₀ : Fits w 3 := hfit.of_le (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, -, -, -, gmem, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := j) (limit := dd) (body := jBody) (N := D)
      (T := 10 * D + 9) (JInv x D PP DST) (fun y hy => hy.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hmem, hout⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs j = c := ⟨_, rfl⟩
        rw [hc] at h₆ hout hlt ⊢
        have hcD : 3 ^ c < 3 ^ D := Nat.pow_lt_pow_right (by norm_num) hlt
        have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hv : y.mem (PP + 1 + 3 ^ c) = x.mem (PP + 1 + 3 ^ c) := hmem _ (by omega)
        have hvlt : x.mem (PP + 1 + 3 ^ c) < 3 ^ D := by
          have e := hPσ ⟨3 ^ c, hcD⟩
          simp only at e
          rw [e]
          exact (permOf3 g _).2
        have f₁ : Fits w (PP + 1) := hfit.of_le (by omega)
        have f₂ : Fits w (PP + 1 + 3 ^ c) := hfit.of_le (by omega)
        unfold jBody
        wram_exec [h₁, h₅, h₆, hv]
        refine WP.name fun y₁ hy₁ => ?_
        have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
        obtain ⟨y₂, hy₂, ⟨e₁, e₂, e₃, -, e₅, e₆, -, emem, eout⟩, -⟩ :=
          ExecWithin.loop_count (w := w) (index := i) (limit := dd) (body := iBody) (N := D)
            (T := 8) (IInv y.mem D DST c (x.mem (PP + 1 + 3 ^ c))) (fun y hy => hy.1)
            (i_step hlt hvlt hDST hfit) (by rw [hy₁i]; exact Nat.zero_le _)
            (by
              rw [hy₁i]
              subst hy₁
              exact ⟨by wram_simp [h₂], by wram_simp [h₃], by wram_simp [hc], by wram_simp,
                by wram_simp [h₄], by wram_simp [h₅], by wram_simp; simp,
                fun e _ => by wram_simp, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩)
        have q₁ : y₂.regs pw3j = 3 ^ c := by
          rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [h₆]
        have q₂ : y₂.regs pp = PP := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [h₁]
        rw [hy₁i, Nat.sub_zero] at hy₂
        subst hy₁
        refine WP.of_execWithin hy₂ ?_
        have f₃ : Fits w (3 ^ c * 3) := hfit.of_le (by omega)
        have f₄ : Fits w (c + 1) := hfit.of_le (by omega)
        wram_exec [q₁, e₅, e₃, e₆]
        refine ⟨⟨by wram_simp [q₂], by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₅],
          by wram_simp [e₆], by wram_simp; rw [pow_succ], fun e he => ?_,
          fun j' hj' i' hi' => ?_⟩, by wram_simp⟩
        · wram_simp
          rw [emem e fun i'' hi'' h => by
            have : i'' * D + c < D * D := by
              have : (i'' + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hi''
              rw [Nat.succ_mul] at this
              omega
            omega]
          exact hmem e he
        · wram_simp
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
          · rw [emem _ fun i'' _ h => by
              have := socle_rowcol_ne (D := D) (k := i') (k' := i'') (show j' < D by omega) hlt
                (by omega)
              omega]
            exact hout j' hj' i' hi'
          · exact eout i' hi')
      (by rw [hy₁j]; exact Nat.zero_le _)
      (by
        rw [hy₁j]
        subst hy₁
        exact ⟨by wram_simp [hpp], by wram_simp [hdd], by wram_simp [hdst], by wram_simp,
          by wram_simp, by wram_simp; simp, fun e _ => by wram_simp,
          fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩)
  rw [hy₁j, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ⟨by nlinarith, fun i' j' => ?_, gmem, g₁, g₂, g₃⟩
  rw [gout j' j'.2 i' i'.2, RadicalF.mod3Mat_val_eq_perm]
  have e := hPσ ⟨3 ^ (j' : ℕ), RadicalF.three_pow_lt j'⟩
  simp only at e
  rw [e]

/-- `Mat3OfPermW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (gr : Fin 12 → Fin r) (hgr : gr.Injective) (x : Data r)
    {D PP DST F : ℕ} {g : GL (Fin D) ℤ} (hpp : x.regs (gr pp) = PP) (hdd : x.regs (gr dd) = D)
    (hdst : x.regs (gr dst) = DST) (hP : PermAt w x.mem PP (permOf3 g) F)
    (hDST : DST + D * D ≤ F) (hdisj : PP + 1 + 3 ^ D ≤ DST ∨ DST + D * D ≤ PP)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time D) ∧ Mat3At y.mem DST (mod3Mat g.1) ∧
      (∀ e, (e < DST ∨ DST + D * D ≤ e) → y.mem e = x.mem e) ∧ y.regs (gr pp) = PP ∧
      y.regs (gr dd) = D ∧ y.regs (gr dst) = DST ∧
      ∀ q, (∀ q', gr q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hpp hdd hdst hP hDST hdisj hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end Mat3OfPermW

/-! ### `Mat3MulOneW`: the test `A B = 1` over `𝔽₃` -/

namespace Mat3MulOneW

/-- The address of `A` (preserved). -/
abbrev pa : Fin 16 := 0
/-- The address of `B` (preserved). -/
abbrev pb : Fin 16 := 1
/-- The dimension (preserved). -/
abbrev dd : Fin 16 := 2
/-- The result: `1` if `A B = 1` and `0` otherwise. -/
abbrev flag : Fin 16 := 3
/-- Row index. -/
abbrev i : Fin 16 := 4
/-- Column index. -/
abbrev j : Fin 16 := 5
/-- Summation index. -/
abbrev k : Fin 16 := 6
/-- The entry being computed. -/
abbrev acc : Fin 16 := 7
/-- Scratch. -/
abbrev a : Fin 16 := 8
/-- Scratch. -/
abbrev b : Fin 16 := 9
/-- The expected entry. -/
abbrev t : Fin 16 := 10
/-- Constant three. -/
abbrev three : Fin 16 := 11
/-- Constant one. -/
abbrev one : Fin 16 := 12
/-- Constant zero. -/
abbrev zero : Fin 16 := 13
/-- The address of row `i` of `A`. -/
abbrev rowa : Fin 16 := 14

/-- Add `a_{ik} b_{kj}` to the entry, modulo 3. -/
def kBody : Code .standard 16 := ram[
  a ← rowa + k; a ← *a; b ← k * dd; b ← b + j; b ← pb + b; b ← *b; a ← a * b; acc ← acc + a;
  acc ← acc % three; k ← k + one ]

/-- The entry `(i, j)` of `A B`. -/
def kLoop : Code .standard 16 := .loop (.lt k dd) kBody

/-- Compare the entry with the entry of the identity; clear the flag on a mismatch. -/
def cmp : Code .standard 16 := ram[
  if i = j then [ t ← one ] else [ t ← zero ]; if acc = t then [ t ← t ] else [ flag ← zero ] ]

/-- One entry. -/
def jBody : Code .standard 16 := ram[ acc ← #0; k ← #0; ⟪kLoop⟫; ⟪cmp⟫; j ← j + one ]

/-- One row. -/
def jLoop : Code .standard 16 := .loop (.lt j dd) jBody

/-- One row, then the next. -/
def iBody : Code .standard 16 := ram[ j ← #0; ⟪jLoop⟫; rowa ← rowa + dd; i ← i + one ]

/-- All rows. -/
def iLoop : Code .standard 16 := .loop (.lt i dd) iBody

/-- `flag ← [A B = 1]`. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; three ← #3; flag ← #1; rowa ← pa; i ← #0; ⟪iLoop⟫ ]

/-- The instruction bound. -/
def time (D : ℕ) : ℕ := D * (D * (12 * D + 13) + 7) + 8

/-- Clearing a flag on a failed test. -/
theorem flag_and (P E : Prop) [Decidable P] [Decidable E] :
    (if E then (if P then 1 else 0) else 0 : ℕ) = @ite _ (P ∧ E) (Classical.propDecidable _) 1 0 := by
  by_cases hE : E <;> by_cases hP : P <;> simp [hE, hP]

/-- The test of entry `(i, j)`. -/
def EntryOK (m : ℕ → ℕ) (PA PB D i j : ℕ) : Prop :=
  (∑ e ∈ Finset.range D, m (PA + i * D + e) * m (PB + e * D + j)) % 3 = if i = j then 1 else 0

/-- The invariant of `kLoop` for the entry `(I, J)`. -/
private def KInv (m : ℕ → ℕ) (PA PB D I J : ℕ) (c : ℕ) (y : Data 16) : Prop :=
  y.regs pb = PB ∧ y.regs dd = D ∧ y.regs i = I ∧ y.regs j = J ∧ y.regs rowa = PA + I * D ∧
    y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧
    y.regs acc = (∑ e ∈ Finset.range c, m (PA + I * D + e) * m (PB + e * D + J)) % 3

private theorem k_step {w : ℕ} {m : ℕ → ℕ} {PA PB D I J F : ℕ} (hI : I < D) (hJ : J < D)
    (hA : ∀ e < D * D, m (PA + e) < 3) (hB : ∀ e < D * D, m (PB + e) < 3)
    (hPA : PA + D * D ≤ F) (hPB : PB + D * D ≤ F) (hfit : Fits w (F + 8)) (y : Data 16)
    (hy : KInv m PA PB D I J (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w kBody y z 10 ∧ KInv m PA PB D I J (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hm, hacc⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hacc hlt ⊢
  set S := ∑ e ∈ Finset.range c, m (PA + I * D + e) * m (PB + e * D + J) with hS
  have hIc : I * D + c < D * D := by
    have : (I + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hI
    rw [Nat.succ_mul] at this
    omega
  have hcJ : c * D + J < D * D := by
    have : (c + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  have ha : m (PA + I * D + c) < 3 := by rw [Nat.add_assoc]; exact hA _ hIc
  have hb : m (PB + (c * D + J)) < 3 := hB _ hcJ
  have hab : m (PA + I * D + c) * m (PB + (c * D + J)) ≤ 4 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
    omega
  have hS3 : S % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have f₁ : Fits w (PA + I * D + c) := hfit.of_le (by omega)
  have f₂ : Fits w (c * D) := hfit.of_le (by omega)
  have f₃ : Fits w (c * D + J) := hfit.of_le (by omega)
  have f₄ : Fits w (PB + (c * D + J)) := hfit.of_le (by omega)
  have f₅ : Fits w (m (PA + I * D + c) * m (PB + (c * D + J))) := hfit.of_le (by omega)
  have f₆ : Fits w (S % 3 + m (PA + I * D + c) * m (PB + (c * D + J))) := hfit.of_le (by omega)
  have f₇ : Fits w ((S % 3 + m (PA + I * D + c) * m (PB + (c * D + J))) % 3) :=
    f₆.of_le (Nat.mod_le _ _)
  have f₈ : Fits w (c + 1) := hfit.of_le (by omega)
  unfold kBody
  wram_exec [h₅, hc, hm, h₂, h₄, h₁, hacc, h₆, h₇]
  refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
    by wram_simp [h₅], by wram_simp [h₆], by wram_simp [h₇], by wram_simp [hm], ?_⟩, by wram_simp⟩
  wram_simp
  rw [Finset.sum_range_succ, ← hS, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc PB]

/-- **The comparison.** -/
private theorem cmp_exec {w : ℕ} (y : Data 16) {I J A0 : ℕ} (hi : y.regs i = I) (hj : y.regs j = J)
    (hacc : y.regs acc = A0) (h1 : y.regs one = 1) (h0 : y.regs zero = 0) :
    ∃ z, ExecWithin w cmp y z 6 ∧
      z.regs flag = (if A0 = (if I = J then 1 else 0) then y.regs flag else 0) ∧ z.mem = y.mem ∧
      ∀ r : Fin 16, r ≠ t → r ≠ flag → z.regs r = y.regs r := by
  unfold cmp
  by_cases hIJ : I = J
  · by_cases hA : A0 = 1
    · wram_exec [hi, hj, hIJ, h1, hacc, hA]
      refine ⟨?_, rfl, fun r h₁ h₂ => by wram_simp⟩
      wram_simp
      simp [hIJ, hA]
    · wram_exec [hi, hj, hIJ, h1, hacc, hA, h0]
      refine ⟨?_, rfl, fun r h₁ h₂ => by wram_simp⟩
      wram_simp
      simp [hIJ, hA]
  · by_cases hA : A0 = 0
    · wram_exec [hi, hj, hIJ, h0, hacc, hA]
      refine ⟨?_, rfl, fun r h₁ h₂ => by wram_simp⟩
      wram_simp
      simp [hIJ, hA]
    · wram_exec [hi, hj, hIJ, h0, hacc, hA]
      refine ⟨?_, rfl, fun r h₁ h₂ => by wram_simp⟩
      wram_simp
      simp [hIJ, hA]

open Classical in
/-- The invariant of `jLoop` for row `I`. -/
private def JInv (m : ℕ → ℕ) (PA PB D I : ℕ) (c : ℕ) (y : Data 16) : Prop :=
  y.regs pb = PB ∧ y.regs dd = D ∧ y.regs i = I ∧ y.regs rowa = PA + I * D ∧
    y.regs three = 3 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.mem = m ∧
    y.regs flag = if (∀ i' < I, ∀ j' < D, EntryOK m PA PB D i' j') ∧
      (∀ j' < c, EntryOK m PA PB D I j') then 1 else 0

open Classical in
/-- The invariant of `iLoop`. -/
private def IInv (m : ℕ → ℕ) (PA PB D : ℕ) (c : ℕ) (y : Data 16) : Prop :=
  y.regs pb = PB ∧ y.regs dd = D ∧ y.regs rowa = PA + c * D ∧
    y.regs three = 3 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.mem = m ∧
    y.regs flag = if (∀ i' < c, ∀ j' < D, EntryOK m PA PB D i' j') then 1 else 0

set_option maxHeartbeats 1000000 in
/-- **The product test over `𝔽₃`.** With `A` at `PA` and `B` at `PB` (`Mat3At`, row-major) below
`F` and `F + 8` fitting a word, `program` sets `flag` to `1` if `A B = 1` and to `0` otherwise,
within `D (D (12 D + 13) + 7) + 8` instructions. Memory and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {D PA PB F : ℕ} {A B : Matrix (Fin D) (Fin D) (ZMod 3)}
    (hpa : x.regs pa = PA) (hpb : x.regs pb = PB) (hdd : x.regs dd = D)
    (hA : Mat3At x.mem PA A) (hB : Mat3At x.mem PB B) (hPA : PA + D * D ≤ F)
    (hPB : PB + D * D ≤ F) (hfit : Fits w (F + 8)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs flag = (if A * B = 1 then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs pa = PA ∧ y.regs pb = PB ∧ y.regs dd = D := by
  have hA3 : ∀ e < D * D, x.mem (PA + e) < 3 := fun e he => by
    have hD : 0 < D := by rcases Nat.eq_zero_or_pos D with h | h <;> simp_all
    have := hA.lt ⟨e / D, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)⟩
      ⟨e % D, Nat.mod_lt _ hD⟩
    simp only at this
    rwa [Nat.add_assoc, Nat.div_add_mod' e D] at this
  have hB3 : ∀ e < D * D, x.mem (PB + e) < 3 := fun e he => by
    have hD : 0 < D := by rcases Nat.eq_zero_or_pos D with h | h <;> simp_all
    have := hB.lt ⟨e / D, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)⟩
      ⟨e % D, Nat.mod_lt _ hD⟩
    simp only at this
    rwa [Nat.add_assoc, Nat.div_add_mod' e D] at this
  have f₀ : Fits w 8 := hfit.of_le (by omega)
  have fPA : Fits w PA := hfit.of_le (by omega)
  unfold program time
  wram_exec [hpa]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, -, -, -, -, gm, gflag⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := i) (limit := dd) (body := iBody) (N := D)
      (T := D * (12 * D + 13) + 5) (IInv x.mem PA PB D) (fun y hy => hy.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hm, hfl⟩ := hy
        obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
        rw [hc] at h₃ hfl hlt ⊢
        unfold iBody
        wram_exec
        refine WP.name fun y₁ hy₁ => ?_
        have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
        obtain ⟨y₂, hy₂, ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, em, eflag⟩, -⟩ :=
          ExecWithin.loop_count (w := w) (index := j) (limit := dd) (body := jBody) (N := D)
            (T := 12 * D + 11) (JInv x.mem PA PB D c) (fun y hy => hy.2.1)
            (fun z hz hlt' => by
              obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, qm, qfl⟩ := hz
              obtain ⟨c', hc'⟩ : ∃ c', z.regs j = c' := ⟨_, rfl⟩
              rw [hc'] at qfl hlt' ⊢
              unfold jBody
              wram_exec
              refine WP.name fun z₁ hz₁ => ?_
              have hz₁k : z₁.regs k = 0 := by subst hz₁; wram_simp
              obtain ⟨z₂, hz₂, ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, rm, racc⟩, -⟩ :=
                ExecWithin.loop_count (w := w) (index := k) (limit := dd) (body := kBody)
                  (N := D) (T := 10) (KInv x.mem PA PB D c c') (fun y hy => hy.2.1)
                  (k_step hlt hlt' hA3 hB3 hPA hPB hfit) (by rw [hz₁k]; exact Nat.zero_le _)
                  (by
                    rw [hz₁k]
                    subst hz₁
                    exact ⟨by wram_simp [q₁], by wram_simp [q₂], by wram_simp [q₃],
                      by wram_simp [hc'], by wram_simp [q₄], by wram_simp [q₅],
                      by wram_simp [q₆], by wram_simp [qm], by wram_simp; simp⟩)
              have s₀ : z₂.regs zero = 0 := by
                rw [hz₂.regs_eq (by decide)]; subst hz₁; wram_simp [q₇]
              have s₁ : z₂.regs flag = z.regs flag := by
                rw [hz₂.regs_eq (by decide)]; subst hz₁; wram_simp
              rw [hz₁k, Nat.sub_zero] at hz₂
              subst hz₁
              refine WP.of_execWithin hz₂ ?_
              obtain ⟨z₃, hz₃, hfl₃, hm₃, hk₃⟩ := cmp_exec (w := w) z₂ r₃ r₄ racc r₇ s₀
              refine WP.seq (WP.of_execWithin hz₃ ?_)
              have hDD : D ≤ D * D := Nat.le_mul_self D
              have f₁ : Fits w (c' + 1) := hfit.of_le (by omega)
              have t₁ : z₃.regs j = c' := by rw [hk₃ j (by decide) (by decide), r₄]
              have t₂ : z₃.regs one = 1 := by rw [hk₃ one (by decide) (by decide), r₇]
              wram_exec [t₁, t₂]
              refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp [t₁]⟩
              · wram_simp; rw [hk₃ pb (by decide) (by decide), r₁]
              · wram_simp; rw [hk₃ dd (by decide) (by decide), r₂]
              · wram_simp; rw [hk₃ i (by decide) (by decide), r₃]
              · wram_simp; rw [hk₃ rowa (by decide) (by decide), r₅]
              · wram_simp; rw [hk₃ three (by decide) (by decide), r₆]
              · wram_simp [t₂]
              · wram_simp; rw [hk₃ zero (by decide) (by decide), s₀]
              · wram_simp [hm₃, rm]
              · wram_simp
                rw [hfl₃, s₁, qfl, flag_and]
                refine socle_ite_one_zero_congr ⟨fun h => ⟨h.1.1, fun j' hj' => ?_⟩,
                  fun h => ⟨⟨h.1, fun j' hj' => h.2 j' (by omega)⟩, h.2 c' (by omega)⟩⟩
                rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
                · exact h.1.2 j' hj'
                · exact h.2)
            (by rw [hy₁j]; exact Nat.zero_le _)
            (by
              rw [hy₁j]
              subst hy₁
              refine ⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [hc], by wram_simp [h₃],
                by wram_simp [h₄], by wram_simp [h₅], by wram_simp [h₆], by wram_simp [hm], ?_⟩
              wram_simp [hfl]
              by_cases hP : ∀ i' < c, ∀ j' < D, EntryOK x.mem PA PB D i' j'
              · rw [ite_eq_left hP, ite_eq_left ⟨hP, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩]
              · rw [ite_eq_right hP, ite_eq_right fun h => hP h.1])
        have s₁ : y₂.regs rowa = PA + c * D := by
          rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [h₃]
        rw [hy₁j, Nat.sub_zero] at hy₂
        subst hy₁
        refine WP.of_execWithin hy₂ ?_
        have hcD : (c + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
        have f₁ : Fits w (PA + c * D + D) := hfit.of_le (by rw [Nat.succ_mul] at hcD; omega)
        have f₂ : Fits w (c + 1) := hfit.of_le (by nlinarith)
        wram_exec [s₁, e₂, e₃, e₆]
        refine ⟨by nlinarith, ⟨by wram_simp [e₁], by wram_simp [e₂], ?_, by wram_simp [e₅],
          by wram_simp [e₆], by wram_simp [e₇], by wram_simp [em], ?_⟩, by wram_simp [e₃]⟩
        · wram_simp [s₁, e₂]; rw [Nat.succ_mul]; omega
        · wram_simp [eflag]
          refine socle_ite_one_zero_congr ⟨fun h i' hi' => ?_, fun h => ⟨fun i' hi' =>
            h i' (by omega), h c (by omega)⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
          · exact h.1 i' hi'
          · exact h.2)
      (by rw [hy₁i]; exact Nat.zero_le _)
      (by
        rw [hy₁i]
        subst hy₁
        refine ⟨by wram_simp [hpb], by wram_simp [hdd], by wram_simp [hpa]; simp, by wram_simp,
          by wram_simp, by wram_simp, by wram_simp, ?_⟩
        wram_simp
        rw [ite_eq_left fun i' hi' => absurd hi' (Nat.not_lt_zero _)])
  have g₃ : y₂.regs pa = PA := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpa]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ⟨by nlinarith, ?_, gm, g₃, g₁, g₂⟩
  rw [gflag]
  have hiff := RadicalF.mul_eq_one_iff_cells (m := x.mem) hA hB
  by_cases hAB : A * B = 1
  · rw [ite_eq_left hAB, ite_eq_left (show ∀ i' < D, ∀ j' < D, EntryOK x.mem PA PB D i' j' from
      fun i' hi' j' hj' => (hiff.1 hAB) i' hi' j' hj')]
  · rw [ite_eq_right hAB, ite_eq_right (show ¬∀ i' < D, ∀ j' < D, EntryOK x.mem PA PB D i' j' from
      fun h => hAB (hiff.2 fun i' hi' j' hj' => h i' hi' j' hj'))]

/-- `Mat3MulOneW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {D PA PB F : ℕ} {A B : Matrix (Fin D) (Fin D) (ZMod 3)} (hpa : x.regs (g pa) = PA)
    (hpb : x.regs (g pb) = PB) (hdd : x.regs (g dd) = D) (hA : Mat3At x.mem PA A)
    (hB : Mat3At x.mem PB B) (hPA : PA + D * D ≤ F) (hPB : PB + D * D ≤ F)
    (hfit : Fits w (F + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D) ∧
      y.regs (g flag) = (if A * B = 1 then 1 else 0) ∧ y.mem = x.mem ∧ y.regs (g pa) = PA ∧
      y.regs (g pb) = PB ∧ y.regs (g dd) = D ∧ ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpa hpb hdd hA hB hPA hPB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end Mat3MulOneW

/-! ### `PermOf2W`: the action on `M/2M` from the integer table -/

/-- The residue modulo 2 of a number is the residue of its least significant digit (the radix is
even). -/
theorem mod_two_eq_digit_zero {w : ℕ} (hw : 2 ≤ w) {N : ℕ} (hN : 0 < N) :
    (digitsOf w N).getD 0 0 % 2 = N % 2 := by
  have h1 := one_lt_radix hw
  rw [digitsOf, Nat.digits_def' h1 hN]
  simp only [List.getD_cons_zero]
  have h2 : 2 ∣ radix w := by
    unfold radix
    exact dvd_pow_self 2 (by omega)
  exact Nat.mod_mod_of_dvd N h2

namespace PermOf2W

open Algorithm

/-- The bank of `ResPermW`. -/
abbrev rbank : Fin 24 → Fin 41 := natBank (by norm_num)
/-- Bank register `ResPermW.pr`. -/
abbrev rPr : Fin 41 := 14
/-- Bank register `ResPermW.nd`. -/
abbrev rNd : Fin 41 := 15
/-- Bank register `ResPermW.base`. -/
abbrev rBase : Fin 41 := 16
/-- Bank register `ResPermW.off`. -/
abbrev rOff : Fin 41 := 17
/-- Bank register `ResPermW.dst`. -/
abbrev rDst : Fin 41 := 18
/-- The address of the integer table `g` (`IntTableAt`; preserved). -/
abbrev pt : Fin 41 := 24
/-- The frontier. -/
abbrev frontier : Fin 41 := 25
/-- The result: the address of the permutation, the initial frontier. -/
abbrev res : Fin 41 := 26
/-- The dimension `d`. -/
abbrev d : Fin 41 := 27
/-- `d * d`. -/
abbrev dd : Fin 41 := 28
/-- `2^d`. -/
abbrev p2 : Fin 41 := 29
/-- The address of the reduced matrix. -/
abbrev red : Fin 41 := 30
/-- Loop index. -/
abbrev idx : Fin 41 := 31
/-- The address of the current entry. -/
abbrev ptr : Fin 41 := 32
/-- Its digit count. -/
abbrev len : Fin 41 := 33
/-- Address scratch. -/
abbrev a : Fin 41 := 34
/-- The residue. -/
abbrev r : Fin 41 := 35
/-- Constant one. -/
abbrev one : Fin 41 := 36
/-- Constant two. -/
abbrev two : Fin 41 := 37
/-- Constant zero. -/
abbrev zero : Fin 41 := 38
/-- The address of the first entry pointer of the table. -/
abbrev pt2 : Fin 41 := 39
/-- The address of the first entry of the result. -/
abbrev f1 : Fin 41 := 40

/-- `p2 ← 2 p2`. -/
def pow2Body : Code .standard 41 := ram[ p2 ← p2 * two; idx ← idx + one ]

/-- `2^d`, from `p2 = 1`. -/
def pow2Loop : Code .standard 41 := .loop (.lt idx d) pow2Body

/-- The residue modulo 2 of the integer at `ptr`: its least significant digit modulo 2, or `0`. -/
def resCode : Code .standard 41 := ram[
  a ← ptr + one; len ← *a; if len = zero then [ r ← zero ] else [ a ← a + one; r ← *a; r ← r % two ] ]

/-- Reduce entry `idx`. -/
def redBody : Code .standard 41 := ram[
  ptr ← pt2 + idx; ptr ← *ptr; ⟪resCode⟫; a ← red + idx; *a ← r; idx ← idx + one ]

/-- Reduce all `d²` entries. -/
def redLoop : Code .standard 41 := .loop (.lt idx dd) redBody

/-- Write `2^d` at the frontier, the reduced matrix after the permutation, then the images of all
`2^d` residue vectors (`ResPermW` with base `2`), and advance the frontier past the matrix. -/
def program : Code .standard 41 := ram[
  one ← #1; two ← #2; zero ← #0; res ← frontier; d ← *pt; dd ← d * d; p2 ← #1; idx ← #0;
  ⟪pow2Loop⟫; *res ← p2; f1 ← res + one; red ← f1 + p2; pt2 ← pt + two; idx ← #0; ⟪redLoop⟫;
  rPr ← red; rNd ← d; rBase ← two; rOff ← zero; rDst ← f1;
  ⟪ResPermW.program.rename rbank⟫; frontier ← red + dd ]

/-- The instruction bound. -/
def time (dim : ℕ) : ℕ := 14 * (dim * dim) + 4 * dim + ResPermW.time dim 2 + 30

/-- The cells used: the permutation (`2^d + 1`) and the reduced matrix (`d²`), with the slack of
`ResPermW`. -/
def alloc (dim : ℕ) : ℕ := 2 ^ dim + dim * dim + 2 ^ dim + 8

/-- **The residue modulo 2** of an integer. -/
theorem resCode_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 41) {z : ℤ} {p F : ℕ}
    (hptr : y.regs ptr = p) (h1 : y.regs one = 1) (h2 : y.regs two = 2) (h0 : y.regs zero = 0)
    (hz : IntAt w y.mem p z F) (hfit : Fits w F) :
    ∃ y', ExecWithin w resCode y y' 7 ∧ y'.regs r = z.natAbs % 2 ∧ y'.mem = y.mem ∧
      ∀ q : Fin 41, q ≠ a → q ≠ len → q ≠ r → y'.regs q = y.regs q := by
  obtain ⟨-, ⟨hlen, hdig⟩, hend⟩ := hz
  unfold blockEnd at hend
  have f₁ : Fits w (p + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (p + 1 + 1) := hfit.of_le (by
    rcases Nat.eq_zero_or_pos (digitLen w z.natAbs) with h | h
    · omega
    · omega)
  unfold resCode
  by_cases hl : digitLen w z.natAbs = 0
  · have hz0 : z.natAbs = 0 := (digitLen_eq_zero_iff hw).1 hl
    wram_exec [hptr, h1, hlen, hl, h0]
    refine ⟨by wram_simp [h0, hz0], rfl, fun q hq₁ hq₂ hq₃ => by wram_simp⟩
  · have hpos : 0 < z.natAbs := by
      rcases Nat.eq_zero_or_pos z.natAbs with h | h
      · rw [h] at hl; exact absurd (by simp [digitLen, digitsOf]) hl
      · exact h
    have hd0 := hdig 0 (by omega)
    have f₃ : Fits w (y.mem (p + 1 + 1 + 0) % 2) := (fits_self w).of_le (by
      have := Nat.mod_lt (y.mem (p + 1 + 1 + 0)) (show 0 < 2 by norm_num)
      have : 2 ≤ w := hw
      have : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    rw [Nat.add_zero] at hd0 f₃
    wram_exec [hptr, h1, hlen, hl, h0, h2]
    refine ⟨?_, rfl, fun q hq₁ hq₂ hq₃ => by wram_simp⟩
    wram_simp [h2]
    rw [hd0, mod_two_eq_digit_zero hw hpos]

/-- The invariant of `redLoop` after `n` entries, from the memory `m₀`. -/
private def RedInv (m₀ : ℕ → ℕ) (T : Cslib.LinearAlgebra.IntTable) (D PT RED : ℕ) (n : ℕ)
    (y : Data 41) : Prop :=
  y.regs pt2 = PT + 2 ∧ y.regs red = RED ∧ y.regs dd = D * D ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs zero = 0 ∧
    (∀ e < n, y.mem (RED + e) = (T.entry (e / D) (e % D)).natAbs % 2) ∧
    ∀ c, (c < RED ∨ RED + n ≤ c) → y.mem c = m₀ c

private theorem red_step {w : ℕ} (hw : 2 ≤ w) {m₀ : ℕ → ℕ} {T : Cslib.LinearAlgebra.IntTable}
    {D PT RED F : ℕ}
    (hTe : ∀ e < D * D, IntAt w m₀ (m₀ (PT + 2 + e)) (T.entry (e / D) (e % D)) RED)
    (hPT : PT + 2 + D * D ≤ RED) (hRED : RED + D * D ≤ F) (hfit : Fits w F) (y : Data 41)
    (hy : RedInv m₀ T D PT RED (y.regs idx) y) (hlt : y.regs idx < D * D) :
    ∃ z, ExecWithin w redBody y z 12 ∧ RedInv m₀ T D PT RED (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hout, hmem⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n, y.regs idx = n := ⟨_, rfl⟩
  rw [hn] at hout hmem hlt ⊢
  have hptr : y.mem (PT + 2 + n) = m₀ (PT + 2 + n) := hmem _ (Or.inl (by omega))
  have hI : IntAt w y.mem (m₀ (PT + 2 + n)) (T.entry (n / D) (n % D)) RED :=
    (hTe n hlt).mono_mem fun c hc => hmem c (Or.inl hc)
  have f₁ : Fits w (PT + 2 + n) := hfit.of_le (by omega)
  have f₂ : Fits w (RED + n) := hfit.of_le (by omega)
  have f₃ : Fits w (n + 1) := hfit.of_le (by omega)
  unfold redBody
  wram_exec [h₁, hn, hptr]
  refine WP.name fun y₁ hy₁ => ?_
  obtain ⟨y₂, hy₂, hr₂, hm₂, hk₂⟩ := resCode_exec hw y₁ (z := T.entry (n / D) (n % D))
    (p := m₀ (PT + 2 + n)) (F := RED) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [h₄])
    (by subst hy₁; wram_simp [h₅]) (by subst hy₁; wram_simp [h₆])
    (by rw [show y₁.mem = y.mem by subst hy₁; rfl]; exact hI) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have g₂ : y₂.regs red = RED := by
    rw [hk₂ red (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [h₂]
  have g₃ : y₂.regs idx = n := by
    rw [hk₂ idx (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hn]
  have g₄ : y₂.regs one = 1 := by
    rw [hk₂ one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [h₄]
  have em : y₂.mem = y.mem := by rw [hm₂]; subst hy₁; rfl
  wram_exec [g₂, g₃, hr₂, g₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun e he => ?_, fun c hc => ?_⟩, by wram_simp [g₃]⟩
  · wram_simp; rw [hk₂ pt2 (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [h₁]
  · wram_simp [g₂]
  · wram_simp; rw [hk₂ dd (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [h₃]
  · wram_simp [g₄]
  · wram_simp; rw [hk₂ two (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [h₅]
  · wram_simp; rw [hk₂ zero (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [h₆]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · wram_simp [em]
      exact hout e he
    · wram_simp
  · wram_simp [em]
    exact hmem c (by omega)

/-- **The action on `M/2M` of an integer matrix** (refines `permOf2`). From an integer table
(`IntTableAt`) at `pt` whose `d × d` entries are those of `g ∈ GL_d(ℤ)`, below the frontier `f`,
with `f + alloc d` fitting a word and `w ≥ 2`, `program` writes the permutation `permOf2 g` of
`Fin (2^d)` at `f` (`PermAt`), leaves `f` in `res` and advances the frontier to
`f + 1 + 2^d + d²` (past the reduced matrix), within `time d` instructions. Each entry is reduced
modulo 2 through its least significant digit (the radix is even), then `ResPermW` (base 2)
computes the images (`permOf2_val_eq`). Memory below `f` and `pt` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 41) {dim : ℕ} {T : Cslib.LinearAlgebra.IntTable}
    {g : GL (Fin dim) ℤ} {f : ℕ} (hf : x.regs frontier = f)
    (hT : IntTableAt w x.mem (x.regs pt) T f) (hrows : T.numRows = dim)
    (hcols : T.numCols = dim) (hg : ∀ i j : Fin dim, T.entry i j = g.1 i j)
    (hfit : Fits w (f + alloc dim)) :
    ∃ y, ExecWithin w program x y (time dim) ∧ y.regs res = f ∧
      PermAt w y.mem f (RadicalRemoval.permOf2 g) (y.regs frontier) ∧
      y.regs frontier = f + 1 + 2 ^ dim + dim * dim ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pt = x.regs pt := by
  have hal : alloc dim = 2 ^ dim + dim * dim + 2 ^ dim + 8 := rfl
  have hp2 : 0 < 2 ^ dim := by positivity
  obtain ⟨-, hTf, hTr, -, hTe⟩ := hT
  rw [hrows] at hTf hTr hTe
  rw [hcols] at hTf hTe
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hPT] at hTf hTr hTe
  have hD2 : dim < 2 ^ dim := Nat.lt_two_pow_self
  have f₂ : Fits w 2 := hfit.of_le (by omega)
  have hdd : Fits w (dim * dim) := hfit.of_le (by omega)
  have hf2 : Fits w (2 ^ dim) := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfred : Fits w (f + 1 + 2 ^ dim) := hfit.of_le (by omega)
  have hfend : Fits w (f + 1 + 2 ^ dim + dim * dim) := hfit.of_le (by omega)
  have hfpt : Fits w (PT + 2) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hPT, hTr]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs idx = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨hp₂, hm₂, -⟩, -⟩ := ExecWithin.loop_count (w := w) (index := idx)
    (limit := d) (body := pow2Body) (N := dim) (T := 2)
    (fun c y => y.regs p2 = 2 ^ c ∧ y.mem = x.mem ∧ y.regs d = dim ∧ y.regs two = 2 ∧
      y.regs one = 1)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs idx = c := ⟨_, rfl⟩
      rw [hc] at e₁ hlt ⊢
      have hpow : 2 ^ c * 2 ≤ 2 ^ dim := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have fa : Fits w (2 ^ c * 2) := hfit.of_le (by omega)
      have fb : Fits w (c + 1) := hfit.of_le (by omega)
      unfold pow2Body
      wram_exec [e₁, e₄, hc, e₅]
      exact ⟨⟨by wram_simp; rw [pow_succ], by wram_simp [e₂], by wram_simp [e₃],
        by wram_simp [e₄], by wram_simp [e₅]⟩, by wram_simp⟩)
    (by rw [hy₁i]; exact Nat.zero_le _)
    (by
      rw [hy₁i]
      subst hy₁
      exact ⟨by wram_simp; simp, by wram_simp, by wram_simp [hPT, hTr], by wram_simp, by wram_simp⟩)
  have a₁ : y₂.regs res = f := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have a₂ : y₂.regs one = 1 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have a₃ : y₂.regs dd = dim * dim := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hPT, hTr]
  have a₄ : y₂.regs pt = PT := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hPT]
  have a₅ : y₂.regs two = 2 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have a₆ : y₂.regs zero = 0 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have a₇ : y₂.regs d = dim := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hPT, hTr]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [a₁, hp₂, a₂, a₄, a₅]
  refine WP.name fun y₃ hy₃ => ?_
  set RED := f + 1 + 2 ^ dim with hRED
  have hy₃idx : y₃.regs idx = 0 := by subst hy₃; wram_simp
  have hm₀ : y₃.mem = Function.update y₂.mem f (2 ^ dim) := by subst hy₃; rfl
  have hm₀x : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hm₀, Function.update_of_ne (by omega), hm₂]
  have hTe' : ∀ e < dim * dim,
      IntAt w y₃.mem (y₃.mem (PT + 2 + e)) (T.entry (e / dim) (e % dim)) RED := by
    intro e he
    have hD : 0 < dim := by
      rcases Nat.eq_zero_or_pos dim with h0 | h0
      · subst h0; simp at he
      · exact h0
    have hidx : e / dim * dim + e % dim = e := Nat.div_add_mod' e dim
    have hi : e / dim < dim := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)
    have hj : e % dim < dim := Nat.mod_lt _ hD
    have hIA := hTe (e / dim) hi (e % dim) hj
    rw [hidx] at hIA
    rw [hm₀x _ (by omega)]
    exact (hIA.mono_mem hm₀x).mono (by omega)
  have hR0 : RedInv y₃.mem T dim PT RED (y₃.regs idx) y₃ := by
    rw [hy₃idx]
    subst hy₃
    exact ⟨by wram_simp [a₄], by wram_simp [a₁], by wram_simp [a₃], by wram_simp [a₂],
      by wram_simp [a₅], by wram_simp [a₆], fun e he => absurd he (Nat.not_lt_zero e),
      fun c _ => rfl⟩
  obtain ⟨y₄, hy₄, ⟨-, -, -, -, -, -, hred₄, hrest₄⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := dd) (body := redBody) (RedInv y₃.mem T dim PT RED) (fun y hy => hy.2.2.1)
    (red_step hw hTe' (by omega) (show RED + dim * dim ≤ f + alloc dim by omega)
      (hfit.of_le (by omega))) (by omega) hR0
  have b₁ : y₄.regs res = f := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₁]
  have b₂ : y₄.regs pt = PT := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₄]
  have b₃ : y₄.regs f1 = f + 1 := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₁]
  have b₄ : y₄.regs red = RED := by
    rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₁, hp₂]
  have b₅ : y₄.regs d = dim := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₇]
  have b₆ : y₄.regs two = 2 := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₅]
  have b₇ : y₄.regs zero = 0 := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₆]
  have b₈ : y₄.regs dd = dim * dim := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [a₃]
  rw [hy₃idx, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  wram_exec [b₄, b₅, b₆, b₇, b₃]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hA2 : ∀ e < dim * dim, y₅.mem (RED + e) < 2 := fun e he => by
    rw [em₅, hred₄ e he]; exact Nat.mod_lt _ (by norm_num)
  wram_call (ResPermW.exec (y₅.comap rbank) (D := dim) (B := 2) (PR := RED) (DST := f + 1)
      (OFF := 0) (F := f + alloc dim - 2 ^ dim - 4) (le_refl 2)
      (by show y₅.regs rPr = RED; subst hy₅; wram_simp)
      (by show y₅.regs rNd = dim; subst hy₅; wram_simp)
      (by show y₅.regs rBase = 2; subst hy₅; wram_simp)
      (by show y₅.regs rOff = 0; subst hy₅; wram_simp)
      (by show y₅.regs rDst = f + 1; subst hy₅; wram_simp)
      hA2 (by omega) (Or.inl (by omega)) (by omega) (by omega)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hout₆, hmem₆, -, -, -, -, -⟩, hframe₆⟩
  have k₆ : ∀ q : Fin 41, 24 ≤ q.val → y₆.regs q = y₅.regs q :=
    fun q hq => hframe₆ q (natBank_ne _ hq)
  have c₁ : y₆.regs red = RED := by rw [k₆ red (by decide)]; subst hy₅; wram_simp [b₄]
  have c₂ : y₆.regs dd = dim * dim := by rw [k₆ dd (by decide)]; subst hy₅; wram_simp [b₈]
  wram_exec [c₁, c₂]
  refine ⟨?_, ?_, by wram_simp, fun c hc => ?_, ?_⟩
  · wram_simp; rw [k₆ res (by decide)]; subst hy₅; wram_simp [b₁]
  · wram_simp
    refine ⟨by omega, ?_, fun e => ?_⟩
    · rw [hmem₆ f (Or.inl (by omega)), em₅, hrest₄ f (Or.inl (by omega)), hm₀,
        Function.update_self]
    · have h := hout₆ e e.2
      rw [h, Nat.zero_add, RadicalF.permOf2_val_eq g hg e e.2]
      unfold MatVecBW.value
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hij : i * dim + j < dim * dim := by
        have : (i + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at this
        omega
      have hdiv : (i * dim + j) / dim = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (i * dim + j) % dim = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      show y₅.mem (RED + i * dim + j) * _ = _
      rw [em₅, Nat.add_assoc, hred₄ _ hij, hdiv, hmod]
  · wram_simp
    rw [hmem₆ c (Or.inl (by omega)), em₅, hrest₄ c (Or.inl (by omega)), hm₀x c hc]
  · wram_simp; rw [k₆ pt (by decide)]; subst hy₅; wram_simp [b₂, hPT]

/-- `PermOf2W.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (hw : 2 ≤ w) (gr : Fin 41 → Fin r') (hgr : gr.Injective)
    (x : Data r') {dim : ℕ} {T : Cslib.LinearAlgebra.IntTable} {g : GL (Fin dim) ℤ} {f : ℕ}
    (hf : x.regs (gr frontier) = f) (hT : IntTableAt w x.mem (x.regs (gr pt)) T f)
    (hrows : T.numRows = dim) (hcols : T.numCols = dim)
    (hg : ∀ i j : Fin dim, T.entry i j = g.1 i j) (hfit : Fits w (f + alloc dim)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim) ∧ y.regs (gr res) = f ∧
      PermAt w y.mem f (RadicalRemoval.permOf2 g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + 1 + 2 ^ dim + dim * dim ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pt) = x.regs (gr pt) ∧ ∀ u, (∀ u', gr u' ≠ u) → y.regs u = x.regs u := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hT hrows hcols hg hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PermOf2W

end RadicalRemovalW

end SingleExponentialLIP.WordRAM
