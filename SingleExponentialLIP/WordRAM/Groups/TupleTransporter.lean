import SingleExponentialLIP.WordRAM.Groups.Orbit
import SingleExponentialLIP.Algorithm.TupleTransporter

/-!
# Lemma 11 on the word RAM: the lifting machinery of a 2-adic step

Lemma 11 of the paper computes the transporter `{u ∈ a⟨H⟩ : u xⱼ = yⱼ}` of two tuples of vectors by
2-adic lifting; its Level-F version is `Algorithm/TupleTransporter.lean` (namespace `TwoAdic`).
This file is the word-RAM (Level W) counterpart of the Level-F functions used inside one lifting
step `TwoAdic.step`: the lift index `idx` (the point `pt` of a lift), the affine action `perm` of
`Stab([x]ᵢ)` on the `2^d` lifts, the combined permutation `comb` of
`Fin (3^d + 2^d) = (M/3M) ⊔ lifts`, the combined generators `H.map (comb i x)`, and the orbit search
`search` (the orbit traversal of `[x]_{i+1}` on the combined domain with `OrbitTransversalW`,
followed by the lookup of the point of `[a⁻¹ y]_{i+1}`). Every routine computes the Level-F value
exactly (same lists, same order, same programs). No numbered lemma of the paper is proved here.

## Level F

* `LiftW`: numbers of residue vectors of `(ℤ/2)^d` (`res2Equiv_val`, `testBit_res2Equiv`); addition
  is exclusive or (`res2Equiv_add`); the partial affine images `affPart A s m t = s + Σ_{j<t} mⱼ colⱼ`
  with `perm_val` and `res2Equiv_affPart_succ`; the bits of the lift index,
  `val_intCast_div_two_pow` (`(z / 2^i) mod 2` is bit `i` of `|z|` for `z ≥ 0` and the complement
  of bit `i` of `|z| - 1` for `z < 0`); `pt_val`, `pt_self_val` (`pt i x x = 3^d`), `comb_eq`,
  `sumPerm_val`; the digit bound of isometries from Eq. (20),
  `digitLen_entry_le_of_isQIsometry` (`≤ digitLen (d! · max(M, 1)^d · M)` for `D Q = A`,
  `|A_ij| ≤ M`).
* `StabGensF.stabGens_eq`: `TwoAdic.stabGens` without the shared program of `pstab`: the pruned
  values, on the matrix generators kept by the initial pruning (`pruneIdx`), of the programs of
  the pruned Schreier generators of `prune O (H.map (comb i x))` at `[x]_{i+1}`. This is the form
  in which the stabilizer generators can be computed with `PruneW` and `SchreierW`.
* `SearchW.search_eq`: `search` as the lookup of the number `3^d + num(idx i x (a⁻¹ y))`.

## Representation

* `IntVecAt w m p v f`: an integer vector `v : Fin d → ℤ`: the cell `p` holds `d`, the cell
  `p + 1 + j` a pointer to `v j` (`IntAt`).
* `TupleTransporterW.GLListAt w m q l f`: a list of elements of `GL_d(ℤ)` by their matrices: the
  length at `q`, then pointers to the matrices (`IntMatTableAt`); the same body as `GLListAt` of
  `WordRAM/Groups/Cosets.lean`.
* `TupleTransporterW.GLPairAt w m p g f`: `g ∈ GL_d(ℤ)` with its inverse: pointers to the matrices
  of `g` and `g⁻¹` (the representative `a` of a step, whose inverse `search` reads).

## Programs

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md`; composite routines leave
their result in `[f, frontier)` with its address in a register. Each has `exec` and
`exec_rename`. Costs, for dimension `d`, entries of at most `L` digits and `s` generators:

* `IntDotW` (48 registers): `Σ_{k<n} u k v k` over two strided arrays of pointers (`IntMul`,
  `IntAdd`); `time n L₁ L₂ = n (IntMul.time L₁ L₂ + IntAdd.time K K + 19) + 10` with
  `K = L₁ + L₂ + n` (`digitLen_sum_mul_le`), `alloc n L₁ L₂ = 2 + n (2K + 5)`.
* `MatVecW` (62 registers): `A v` (`IntVecAt` at `f`); `time d L₁ L₂ = d (IntDotW.time d L₁ L₂ + 15)
  + 12`.
* `LiftIdxW` (48 registers): the number `res2Equiv d (idx i x v)` in a register (`IntSub`, `NatSub`,
  `NatTestBit`; the frontier is restored); `time d L = d (IntSub.time L L + bitTime (L + 1) + 16) + 15`.
* `LiftPermW` (86 registers): `perm i x g` (`PermAt` at `f`): the shift (`MatVecW`, `LiftIdxW`), the
  numbers of the columns of `g mod 2`, and every image `s ⊕ ⨁_{kⱼ = 1} cⱼ` with exclusive or;
  `time d L = MatVecW.time d L L + LiftIdxW.time d (2L + d) + d (24 d + 10) + 2^d (9 d + 9) + 4 d + 33`.
* `SumPermW` (14 registers): `sumPerm σ τ`; `time N₁ N₂ = 7 N₁ + 8 N₂ + 17`.
* `CombW` (95 registers): `comb i x g` (`PermOf3W`, `LiftPermW`, `SumPermW`);
  `time d L = PermOf3W.time d L + LiftPermW.time d L + SumPermW.time (3^d) (2^d) + 18`.
* `CombListW` (108 registers): `H.map (comb i x)` (`PermListAt` at `f`);
  `time d L s = s (CombW.time d L + 16) + 9`.
* `SearchW` (137 registers): the combined generators, the orbit list of `[x]_{i+1}`
  (`OrbitTransversalW`), the point of `[a⁻¹ y]_{i+1}` (`MatVecW` on `a⁻¹`, `LiftIdxW`), and a scan
  of the orbit list: `found = 0` iff `search i x y a H = none`, else the point, the program and
  its value of `search i x y a H`; `time d L s = CombListW.time d L s +
  OrbitTransversalW.time (3^d + 2^d) s + MatVecW.time d L L + LiftIdxW.time d (2L + d) +
  10 (3^d + 2^d) + 5 d + 54`.

All bounds are polynomial in `d`, `2^d`, `3^d`, `s` and `L`; for `Q`-isometries `L` is bounded by
`digitLen_entry_le_of_isQIsometry`.

## Not yet at Level W

The rest of `TwoAdic.step` (the new representative `a · SLP.eval H e.2` and `stabGens`, which need
the evaluation of programs on matrices with inverses and pruning by `PermOf3W`/`PruneW` after the
reformulation `StabGensF.stabGens_eq`), `TwoAdic.iter`, `vecTransporter` (whose step count
`steps (bound Q x y)` needs `entryBound`, i.e. adjugates, determinants, floors and integer square
roots of rationals) and `tupleTransporter`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace LiftW

open Algorithm Algorithm.TwoAdic Matrix

variable {d : ℕ}

/-- The number of a residue vector of `(ℤ/2)^d` is the value of its binary digits. -/
theorem res2Equiv_val (u : Fin d → ZMod 2) :
    (res2Equiv d u : ℕ) = ∑ j, (u j).val * 2 ^ (j : ℕ) :=
  rfl

/-- The binary digits of a number. -/
theorem res2Equiv_symm_val (k : Fin (2 ^ d)) (j : Fin d) :
    ((res2Equiv d).symm k j).val = k / 2 ^ (j : ℕ) % 2 :=
  rfl

/-- Bit `r < d` of the number of a residue vector is its coordinate `r`. -/
theorem testBit_res2Equiv (u : Fin d → ZMod 2) {r : ℕ} (hr : r < d) :
    (res2Equiv d u : ℕ).testBit r = decide ((u ⟨r, hr⟩).val = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := res2Equiv_symm_val (res2Equiv d u) ⟨r, hr⟩
  rw [Equiv.symm_apply_apply] at h
  rw [h]

/-- Bits `r ≥ d` of the number of a residue vector vanish. -/
theorem testBit_res2Equiv_of_le (u : Fin d → ZMod 2) {r : ℕ} (hr : d ≤ r) :
    (res2Equiv d u : ℕ).testBit r = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (res2Equiv d u).2 (Nat.pow_le_pow_right two_pos hr))

/-- **Addition in `(ℤ/2)^d` is the exclusive or** of the numbers. -/
theorem res2Equiv_add (u v : Fin d → ZMod 2) :
    (res2Equiv d (u + v) : ℕ) = (res2Equiv d u : ℕ) ^^^ (res2Equiv d v : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_xor]
  by_cases hr : r < d
  · rw [testBit_res2Equiv _ hr, testBit_res2Equiv _ hr, testBit_res2Equiv _ hr, Pi.add_apply,
      ZMod.val_add]
    have hu := ZMod.val_lt (u ⟨r, hr⟩)
    have hv := ZMod.val_lt (v ⟨r, hr⟩)
    generalize (u ⟨r, hr⟩).val = a at hu ⊢
    generalize (v ⟨r, hr⟩).val = b at hv ⊢
    interval_cases a <;> interval_cases b <;> rfl
  · replace hr := not_lt.1 hr
    rw [testBit_res2Equiv_of_le _ hr, testBit_res2Equiv_of_le _ hr, testBit_res2Equiv_of_le _ hr]
    rfl

/-- The zero vector has number `0`. -/
theorem res2Equiv_zero : (res2Equiv d (0 : Fin d → ZMod 2) : ℕ) = 0 := by
  rw [res2Equiv_val]
  simp

/-- Scalar multiples: `num (a • c) = num c · a`. -/
theorem res2Equiv_smul (a : ZMod 2) (c : Fin d → ZMod 2) :
    (res2Equiv d (a • c) : ℕ) = (res2Equiv d c : ℕ) * a.val := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl
  · rw [zero_smul, res2Equiv_zero, ZMod.val_zero, Nat.mul_zero]
  · rw [one_smul, ZMod.val_one, Nat.mul_one]

/-- The column `j` of the reduction modulo 2 of an integer matrix. -/
def mcol (A : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) : Fin d → ZMod 2 := fun r => mod2Mat A r j

/-- The partial images `s + Σ_{j < t} mⱼ colⱼ` of the affine map `m ↦ s + Ā m`. -/
def affPart (A : Matrix (Fin d) (Fin d) ℤ) (s m : Fin d → ZMod 2) (t : ℕ) : Fin d → ZMod 2 :=
  s + ∑ j : Fin d, if (j : ℕ) < t then m j • mcol A j else 0

/-- No column yet. -/
theorem affPart_zero (A : Matrix (Fin d) (Fin d) ℤ) (s m : Fin d → ZMod 2) :
    affPart A s m 0 = s := by
  simp [affPart]

/-- One more column. -/
theorem affPart_succ (A : Matrix (Fin d) (Fin d) ℤ) (s m : Fin d → ZMod 2) {t : ℕ} (ht : t < d) :
    affPart A s m (t + 1) = affPart A s m t + m ⟨t, ht⟩ • mcol A ⟨t, ht⟩ := by
  unfold affPart
  rw [add_assoc]
  congr 1
  have key : ∀ j : Fin d, (if (j : ℕ) < t + 1 then m j • mcol A j else 0) =
      (if (j : ℕ) < t then m j • mcol A j else 0) +
        (if j = ⟨t, ht⟩ then m j • mcol A j else 0) := by
    intro j
    by_cases h1 : (j : ℕ) < t
    · have h2 : j ≠ ⟨t, ht⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h3 : (j : ℕ) = t
      · have h4 : j = ⟨t, ht⟩ := Fin.ext h3
        rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h4, zero_add, h4]
      · have h4 : j ≠ ⟨t, ht⟩ := fun h => h3 (by rw [h])
        rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h4, add_zero]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- All columns: the affine image `s + Ā m`. -/
theorem affPart_dim (A : Matrix (Fin d) (Fin d) ℤ) (s m : Fin d → ZMod 2) :
    affPart A s m d = s + mod2Mat A *ᵥ m := by
  unfold affPart
  congr 1
  funext r
  simp only [Fin.is_lt, ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mcol,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **`perm` in numbers**: the image of `k` is the number of `s + ḡ m` for the digits `m` of `k`
and the shift `s`. -/
theorem perm_val (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) (k : Fin (2 ^ d)) :
    (perm i x g k : ℕ) =
      (res2Equiv d (affPart g.1 (shift i x g) ((res2Equiv d).symm k) d) : ℕ) := by
  rw [perm, Equiv.permCongr_apply, affPart_dim, aff_apply]

/-- One more column, in numbers: exclusive or with the number of the column when the digit is
`1`. -/
theorem res2Equiv_affPart_succ (A : Matrix (Fin d) (Fin d) ℤ) (s m : Fin d → ZMod 2) {t : ℕ}
    (ht : t < d) :
    (res2Equiv d (affPart A s m (t + 1)) : ℕ) =
      (res2Equiv d (affPart A s m t) : ℕ) ^^^
        ((res2Equiv d (mcol A ⟨t, ht⟩) : ℕ) * (m ⟨t, ht⟩).val) := by
  rw [affPart_succ A s m ht, res2Equiv_add, res2Equiv_smul]

/-- The residue modulo 2 of an integer, from its magnitude. -/
theorem val_intCast_zmod_two (z : ℤ) : ((z : ZMod 2)).val = z.natAbs % 2 := by
  have h := ZMod.val_intCast (n := 2) z
  omega

/-- The number of a column of the reduction modulo 2. -/
theorem res2Equiv_mcol (A : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) :
    (res2Equiv d (mcol A j) : ℕ) = ∑ r : Fin d, (A r j).natAbs % 2 * 2 ^ (r : ℕ) := by
  rw [res2Equiv_val]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mcol, mod2Mat, Matrix.map_apply, eq_intCast, val_intCast_zmod_two]

/-- **Bit `i` of `z / 2^i`, modulo 2**, from the magnitude: for `z ≥ 0` bit `i` of `|z|`, and for
`z < 0` the complement of bit `i` of `|z| - 1`. -/
theorem val_intCast_div_two_pow (z : ℤ) (i : ℕ) :
    (((z / 2 ^ i : ℤ) : ZMod 2)).val =
      if z < 0 then 1 - (z.natAbs - 1) / 2 ^ i % 2 else z.natAbs / 2 ^ i % 2 := by
  have hv := ZMod.val_intCast (n := 2) (z / 2 ^ i)
  generalize ((z / 2 ^ i : ℤ) : ZMod 2).val = v at hv ⊢
  have h2 : (0 : ℤ) < 2 ^ i := by positivity
  have hc : ((2 ^ i : ℕ) : ℤ) = (2 : ℤ) ^ i := by push_cast; ring
  split_ifs with hz
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = Int.negSucc n := ⟨z.natAbs - 1, by omega⟩
    rw [Int.negSucc_ediv n h2] at hv
    have hq : (n : ℤ).ediv (2 ^ i) = ((n / 2 ^ i : ℕ) : ℤ) := by
      rw [Int.natCast_div, hc]
      rfl
    rw [hq] at hv
    have hn : (Int.negSucc n).natAbs - 1 = n := by simp [Int.natAbs_negSucc]
    rw [hn]
    have := Nat.mod_lt (n / 2 ^ i) (by norm_num : 0 < 2)
    omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.natAbs, by omega⟩
    have hq : (n : ℤ) / 2 ^ i = ((n / 2 ^ i : ℕ) : ℤ) := by
      rw [Int.natCast_div, hc]
    rw [hq] at hv
    rw [Int.natAbs_natCast]
    omega

/-- **Digit bounds for isometries** (Lemma 8, Eq. (20), with `TwoAdic.entryBound_le_of_int`): if
`D Q = A` is integral with `|A_ij| ≤ M`, every entry of a `Q`-isometry has at most as many digits
as `d! · max(M, 1)^d · M`. This is the bound `L` for the generators, the representative and its
inverse in the costs of the routines below. -/
theorem digitLen_entry_le_of_isQIsometry {w : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {D : ℕ} (hD : 0 < D) {A : Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i j, (A i j : ℚ) = D * Q i j)
    {M : ℕ} (hM : ∀ i j, |A i j| ≤ M) {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) (r c : Fin d) :
    digitLen w (g.1 r c).natAbs ≤ digitLen w (d.factorial * max M 1 ^ d * M) :=
  digitLen_mono ((natAbs_entry_le_entryBound hQ hg r c).trans
    (entryBound_le_of_int hQ hD hA hM r c))

/-- The coordinates of the lift index. -/
theorem idx_val (i : ℕ) (x v : Fin d → ℤ) (j : Fin d) :
    (idx i x v j).val = (((v j - x j) / 2 ^ i : ℤ) : ZMod 2).val :=
  rfl

/-- **The number of the lift index** of `v` over `x` at level `i`. -/
theorem res2Equiv_idx (i : ℕ) (x v : Fin d → ℤ) :
    (res2Equiv d (idx i x v) : ℕ) =
      ∑ j : Fin d, (((v j - x j) / 2 ^ i : ℤ) : ZMod 2).val * 2 ^ (j : ℕ) :=
  rfl

/-- The point of the lift of `[v]_{i+1}` in `Fin (3^d + 2^d)`. -/
theorem pt_val (i : ℕ) (x v : Fin d → ℤ) :
    (pt i x v : ℕ) = 3 ^ d + (res2Equiv d (idx i x v) : ℕ) :=
  rfl

/-- The base point `[x]_{i+1}` is the first point of the second block. -/
theorem pt_self_val (i : ℕ) (x : Fin d → ℤ) : (pt i x x : ℕ) = 3 ^ d := by
  rw [pt_val, idx_self, res2Equiv_zero, Nat.add_zero]

/-- `comb` is the sum of `permOf3` and `perm`. -/
theorem comb_eq (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) :
    comb i x g = sumPerm (permOf3 g) (perm i x g) :=
  rfl

/-- The entries of a sum of permutations. -/
theorem sumPerm_val {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k < m + n) :
    (sumPerm σ τ ⟨k, hk⟩ : ℕ) =
      if h : k < m then (σ ⟨k, h⟩ : ℕ) else m + (τ ⟨k - m, by omega⟩ : ℕ) := by
  split_ifs with h
  · have e : (⟨k, hk⟩ : Fin (m + n)) = Fin.castAdd n ⟨k, h⟩ := rfl
    rw [e, sumPerm_castAdd]
    rfl
  · have e : (⟨k, hk⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, by omega⟩ := by
      ext
      simp only [Fin.natAdd_mk]
      omega
    rw [e, sumPerm_natAdd]
    rfl

end LiftW

/-! ### Level F: the stabilizer generators without the shared program -/

namespace StabGensF

open Algorithm Algorithm.TwoAdic Algorithm.PermGroup

variable {N : ℕ}

/-- **Appended programs in any group.** The indices recorded by `appendGens` lie in the extended
program, and the values of the program there (over any generators `S` of any group) are the
values of the appended programs over the generators `T` that `refs` locates. -/
theorem appendGens_getD_values {G : Type*} [Group G] {S T : List G} {refs : ℕ → Option ℕ}
    (xs : List (Equiv.Perm (Fin N) × SLP)) (hxs : ∀ x ∈ xs, x.2 ≠ []) :
    ∀ (P : SLP), SLP.ValidRefs T (SLP.values S P) refs →
      (∀ y ∈ (appendGens refs P xs).gens, y.2 < (appendGens refs P xs).prog.length) ∧
      (appendGens refs P xs).gens.map
          (fun y => (SLP.values S (appendGens refs P xs).prog).getD y.2 1) =
        xs.map (fun x => SLP.eval T x.2) := by
  induction xs with
  | nil => intro P _; exact ⟨by simp [appendGens], by simp [appendGens]⟩
  | cons x xs ih =>
    intro P hrefs
    have hne : x.2 ≠ [] := hxs x List.mem_cons_self
    have hvals := SLP.values_append_substFrom P hrefs x.2
    obtain ⟨P', hP'⟩ : ∃ P', P ++ SLP.substFrom refs P.length 0 x.2 = P' := ⟨_, rfl⟩
    rw [hP'] at hvals
    have hlenP' : P'.length = P.length + x.2.length := by
      rw [← hP', List.length_append, SLP.length_substFrom]
    have hrefs' : SLP.ValidRefs T (SLP.values S P') refs := by rw [hvals]; exact hrefs.append _
    obtain ⟨ih1, ih2⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) P' hrefs'
    obtain ⟨l, hl⟩ := appendGens_prog_eq_append refs P' xs
    have hlen : 0 < x.2.length := List.length_pos_iff.2 hne
    rw [appendGens_cons, hP']
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · dsimp only
        rw [hl, List.length_append]
        omega
      · exact ih1 y hy
    · simp only [List.map_cons]
      rw [ih2]
      congr 1
      rw [hl, SLP.getD_values_append _ _ _ (by omega), hvals]
      have h := SLP.getD_last_values T (SLP.values S P) [] x.2 (by omega)
      rw [List.append_nil, SLP.length_values] at h
      exact h

/-- **Pointwise stabilizer of one point, evaluated in any group.** Evaluating the programs of
`pstab O S [β]` on generators `H` gives the values, on the generators of `H` kept by the initial
pruning (`pruneIdx O S`), of the programs of the pruned Schreier generators of `prune O S`. -/
theorem eval_pstab_singleton {G : Type*} [Group G] (O : MembershipOracle)
    (S : List (Equiv.Perm (Fin N))) (β : Fin N) (H : List G) :
    (pstab O S [β]).map (fun z => SLP.eval H z.2) =
      (pruneBy O Prod.fst (schreier (prune O S) β)).map
        (fun z => SLP.eval ((pruneIdx O S).map fun k => H.getD k 1) z.2) := by
  have hinit : (pstabInit O S).gens = (pruneIdx O S).map (fun i => (S.getD i 1, i)) := by
    show pruneBy O Prod.fst ((List.range S.length).map fun i => (S.getD i 1, i)) = _
    rw [pruneBy_map]
    rfl
  have hperms : (pstabInit O S).perms = prune O S := by
    rw [ChainState.perms, hinit, List.map_map, prune_eq_map_pruneIdx]
    rfl
  have hidx : (pstabInit O S).gens.map Prod.snd = pruneIdx O S := by
    rw [hinit, List.map_map]
    exact List.map_id _
  have hxs : ∀ x ∈ pruneBy O Prod.fst (schreier (pstabInit O S).perms β), x.2 ≠ [] :=
    fun x hx => prog_ne_nil_schreier _ β x ((sublist_pruneBy O Prod.fst _).subset hx)
  have hvalid : SLP.ValidRefs ((pruneIdx O S).map fun k => H.getD k 1)
      (SLP.values H (pstabInit O S).prog)
      (fun j => ((pstabInit O S).gens.map Prod.snd)[j]?) := by
    rw [hidx]
    have hv : SLP.values H (pstabInit O S).prog =
        (List.range S.length).map fun i => H.getD i 1 := values_map_gen H _
    rw [hv]
    intro j
    refine ⟨fun r hr => ?_, fun hr => ?_⟩
    · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hr
      have hrS : (pruneIdx O S)[j] < S.length :=
        lt_of_mem_pruneBy_range O _ (List.getElem_mem hj)
      refine ⟨by rw [List.length_map, List.length_range]; exact hrS, ?_⟩
      have e1 : ((List.range S.length).map fun i => H.getD i 1).getD (pruneIdx O S)[j] 1 =
          H.getD (pruneIdx O S)[j] 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hrS),
          List.getElem_map, List.getElem_range]
      have e2 : ((pruneIdx O S).map fun k => H.getD k 1).getD j 1 =
          H.getD (pruneIdx O S)[j] 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]
      rw [e1, e2]
    · rw [List.getElem?_eq_none_iff] at hr
      exact List.getD_eq_default _ _ (by rw [List.length_map]; exact hr)
  obtain ⟨h1, h2⟩ := appendGens_getD_values (S := H)
    (T := (pruneIdx O S).map fun k => H.getD k 1) _ hxs (pstabInit O S).prog hvalid
  show ((pstabStep O (pstabInit O S) β).gens.map
      fun x => (x.1, (pstabStep O (pstabInit O S) β).prog.take (x.2 + 1))).map
        (fun z => SLP.eval H z.2) = _
  rw [List.map_map, ← hperms]
  have e : ∀ y ∈ (pstabStep O (pstabInit O S) β).gens,
      ((fun z : Equiv.Perm (Fin N) × SLP => SLP.eval H z.2) ∘
        fun x => (x.1, (pstabStep O (pstabInit O S) β).prog.take (x.2 + 1))) y =
      (SLP.values H (pstabStep O (pstabInit O S) β).prog).getD y.2 1 :=
    fun y hy => SLP.eval_take _ _ (h1 y hy)
  rw [List.map_congr_left e]
  exact h2

/-- **The generators of `H_{i+1}` without the shared program.** `stabGens` prunes, with
`matMem`, the values on the matrix generators kept by the initial pruning of the combined
generators of the programs of the pruned Schreier generators of the stabilizer of `[x]_{i+1}`. -/
theorem stabGens_eq {d : ℕ} (O : MembershipOracle) (i : ℕ) (x : Fin d → ℤ)
    (H : List (GL (Fin d) ℤ)) :
    stabGens O i x H = pruneBy O permOf3
      ((pruneBy O Prod.fst (schreier (prune O (H.map (comb i x))) (pt i x x))).map
        fun z => SLP.eval ((pruneIdx O (H.map (comb i x))).map fun k => H.getD k 1) z.2) := by
  rw [stabGens, eval_pstab_singleton]

end StabGensF

/-! ### Integer vectors -/

/-- Registers with different values are different. -/
theorem fin_ne_of_lt_val {n : ℕ} {q s : Fin n} (h : s.val < q.val) : q ≠ s :=
  fun e => by rw [e] at h; exact lt_irrefl _ h

/-- An integer vector `v : Fin d → ℤ` at `p`: the cell `p` holds `d`, and the cell `p + 1 + j` a
pointer to the integer `v j` (`IntAt`), all below `f`. -/
def IntVecAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d : ℕ} (v : Fin d → ℤ) (f : ℕ) : Prop :=
  p + 1 + d ≤ f ∧ m p = d ∧ ∀ j : Fin d, IntAt w m (m (p + 1 + j)) (v j) f

section IntVecFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {d : ℕ} {v : Fin d → ℤ}

/-- **Frame.** An integer vector below `f` stays valid when memory below `f` is unchanged. -/
theorem IntVecAt.mono_mem (h : IntVecAt w m p v f) (hm : ∀ a < f, m' a = m a) :
    IntVecAt w m' p v f := by
  obtain ⟨hp, hd, hv⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hd], fun j => ?_⟩
  rw [hm (p + 1 + j) (by have := j.2; omega)]
  exact (hv j).mono_mem hm

/-- Raising the bound keeps an integer vector valid. -/
theorem IntVecAt.mono (h : IntVecAt w m p v f) {f' : ℕ} (hf : f ≤ f') : IntVecAt w m p v f' :=
  ⟨h.1.trans hf, h.2.1, fun j => (h.2.2 j).mono hf⟩

/-- The representation determines the vector. -/
theorem IntVecAt.unique {f' : ℕ} {v' : Fin d → ℤ} (h : IntVecAt w m p v f)
    (h' : IntVecAt w m p v' f') : v = v' :=
  funext fun j => (h.2.2 j).unique (h'.2.2 j)

end IntVecFrame

/-! ### Integer dot products -/

/-- The integer `0` at `p`: the sign `0` and the empty block. -/
theorem intAt_zero_of {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} (h0 : m p = 0) (h1 : m (p + 1) = 0)
    (hf : p + 2 ≤ f) : IntAt w m p 0 f := by
  refine ⟨by rw [h0]; rfl, holds_zero h1, ?_⟩
  unfold blockEnd
  rw [Int.natAbs_zero, digitLen_zero]
  omega

/-- A sum of `k` products of integers with at most `L₁` and `L₂` digits has at most
`L₁ + L₂ + k` digits. -/
theorem digitLen_sum_mul_le {w : ℕ} (hw : 2 ≤ w) {u v : ℕ → ℤ} {L₁ L₂ k : ℕ}
    (hu : ∀ j < k, digitLen w (u j).natAbs ≤ L₁) (hv : ∀ j < k, digitLen w (v j).natAbs ≤ L₂) :
    digitLen w (∑ j ∈ Finset.range k, u j * v j).natAbs ≤ L₁ + L₂ + k := by
  have hβ := one_lt_radix hw
  set B := radix w ^ (L₁ + L₂) with hB
  have hterm : ∀ j < k, (u j * v j).natAbs + 1 ≤ B := by
    intro j hj
    have h1 := (digitLen_le_iff hw).1 (hu j hj)
    have h2 := (digitLen_le_iff hw).1 (hv j hj)
    rw [Int.natAbs_mul, hB, pow_add]
    have : (u j).natAbs * (v j).natAbs < radix w ^ L₁ * radix w ^ L₂ :=
      Nat.mul_lt_mul_of_lt_of_lt h1 h2
    omega
  have hsum : (∑ j ∈ Finset.range k, u j * v j).natAbs + k ≤ k * B := by
    have h1 : (∑ j ∈ Finset.range k, u j * v j).natAbs ≤
        ∑ j ∈ Finset.range k, (u j * v j).natAbs := Int.natAbs_sum_le _ _
    have h2 : ∑ j ∈ Finset.range k, ((u j * v j).natAbs + 1) ≤ ∑ _j ∈ Finset.range k, B :=
      Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.1 hj)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    omega
  rw [digitLen_le_iff hw]
  have hk : k < radix w ^ k := Nat.lt_pow_self hβ
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  rw [show L₁ + L₂ + k = (L₁ + L₂) + k from rfl, pow_add, ← hB]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    simp only [Finset.range_zero, Finset.sum_empty, Int.natAbs_zero, pow_zero, Nat.mul_one]
    omega
  · calc (∑ j ∈ Finset.range k, u j * v j).natAbs < k * B := by omega
      _ ≤ radix w ^ k * B := Nat.mul_le_mul_right _ hk.le
      _ = B * radix w ^ k := Nat.mul_comm _ _

namespace IntDotW

/-- Bank register: first operand of `IntMul`. -/
abbrev mPa : Fin 48 := 25
/-- Bank register: second operand of `IntMul`. -/
abbrev mPb : Fin 48 := 26
/-- Bank register: radix of `IntMul`. -/
abbrev mBeta : Fin 48 := 27
/-- Bank register: frontier of `IntMul`. -/
abbrev mFr : Fin 48 := 28
/-- Bank register: result of `IntMul`. -/
abbrev mRes : Fin 48 := 29
/-- Bank register: first operand of `IntAdd`. -/
abbrev aPa : Fin 48 := 16
/-- Bank register: second operand of `IntAdd`. -/
abbrev aPb : Fin 48 := 17
/-- Bank register: radix of `IntAdd`. -/
abbrev aBeta : Fin 48 := 18
/-- Bank register: frontier of `IntAdd`. -/
abbrev aFr : Fin 48 := 19
/-- Bank register: result of `IntAdd`. -/
abbrev aRes : Fin 48 := 20
/-- The address of the pointer cell of the first entry of the first sequence (preserved). -/
abbrev p1 : Fin 48 := 36
/-- The stride of the pointer cells of the first sequence (preserved). -/
abbrev s1 : Fin 48 := 37
/-- The address of the pointer cell of the first entry of the second sequence (preserved). -/
abbrev p2 : Fin 48 := 38
/-- The stride of the pointer cells of the second sequence (preserved). -/
abbrev s2 : Fin 48 := 39
/-- The number of terms (preserved). -/
abbrev nn : Fin 48 := 40
/-- The radix (preserved). -/
abbrev beta : Fin 48 := 41
/-- The frontier. -/
abbrev frontier : Fin 48 := 42
/-- The result: the address of the partial sum. -/
abbrev res : Fin 48 := 43
/-- Loop index. -/
abbrev kk : Fin 48 := 44
/-- Scratch. -/
abbrev t : Fin 48 := 45
/-- Constant one. -/
abbrev one : Fin 48 := 46
/-- Constant zero. -/
abbrev zero : Fin 48 := 47

/-- Add the product of the entries `k` of both sequences to the partial sum. -/
def body : Code .standard 48 := ram[
  t ← s1 * kk; t ← p1 + t; mPa ← *t; t ← s2 * kk; t ← p2 + t; mPb ← *t;
  mBeta ← beta; mFr ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFr; t ← mRes; aPa ← res; aPb ← t; aBeta ← beta; aFr ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFr; res ← aRes; kk ← kk + one ]

/-- All terms. -/
def loop : Code .standard 48 := .loop (.lt kk nn) body

/-- Write the integer `0` at the frontier and add the products of the entries. -/
def program : Code .standard 48 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← zero; t ← res + one; *t ← zero;
  frontier ← t + one; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound of one term, for entries of at most `L₁` and `L₂` digits and partial
sums of at most `K` digits. -/
def bodyTime (L₁ L₂ K : ℕ) : ℕ := IntMul.time L₁ L₂ + IntAdd.time K K + 17

/-- The instruction bound for `n` terms. -/
def time (n L₁ L₂ : ℕ) : ℕ := n * (bodyTime L₁ L₂ (L₁ + L₂ + n) + 2) + 10

/-- The cells allocated at the frontier for `n` terms: the integer `0`, then per term a product
and a partial sum. -/
def alloc (n L₁ L₂ : ℕ) : ℕ := 2 + n * (2 * (L₁ + L₂ + n) + 5)

/-- The invariant after `k` terms. -/
def Inv (w : ℕ) (x : Data 48) (f n L₁ L₂ : ℕ) (u v : ℕ → ℤ) (k : ℕ) (y : Data 48) : Prop :=
  y.regs p1 = x.regs p1 ∧ y.regs s1 = x.regs s1 ∧ y.regs p2 = x.regs p2 ∧
    y.regs s2 = x.regs s2 ∧ y.regs nn = n ∧ y.regs beta = radix w ∧ y.regs one = 1 ∧
    f ≤ y.regs res ∧
    IntAt w y.mem (y.regs res) (∑ j ∈ Finset.range k, u j * v j) (y.regs frontier) ∧
    y.regs frontier ≤ f + 2 + k * (2 * (L₁ + L₂ + n) + 5) ∧
    (∀ c < f, y.mem c = x.mem c)

/-- **One term.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {n L₁ L₂ f : ℕ} {u v : ℕ → ℤ}
    (hu : ∀ k < n, x.regs p1 + x.regs s1 * k < f ∧
      IntAt w x.mem (x.mem (x.regs p1 + x.regs s1 * k)) (u k) f ∧ digitLen w (u k).natAbs ≤ L₁)
    (hv : ∀ k < n, x.regs p2 + x.regs s2 * k < f ∧
      IntAt w x.mem (x.mem (x.regs p2 + x.regs s2 * k)) (v k) f ∧ digitLen w (v k).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc n L₁ L₂)) (y : Data 48)
    (hy : Inv w x f n L₁ L₂ u v (y.regs kk) y) (hlt : y.regs kk < n) :
    ∃ z, ExecWithin w body y z (bodyTime L₁ L₂ (L₁ + L₂ + n)) ∧
      Inv w x f n L₁ L₂ u v (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hp1, hs1, hp2, hs2, hnn, hbeta, hone, hres, hacc, hfr, hmem⟩ := hy
  obtain ⟨hc1, hU, hUL⟩ := hu k hlt
  obtain ⟨hc2, hV, hVL⟩ := hv k hlt
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, y.regs res = R := ⟨_, rfl⟩
  rw [hF, hR] at hacc
  rw [hF] at hfr
  rw [hR] at hres
  have hRF := hacc.lt
  set K := L₁ + L₂ + n with hK
  have hal : alloc n L₁ L₂ = 2 + n * (2 * K + 5) := rfl
  have hkn : (k + 1) * (2 * K + 5) ≤ n * (2 * K + 5) := Nat.mul_le_mul_right _ hlt
  have hsucc : (k + 1) * (2 * K + 5) = k * (2 * K + 5) + (2 * K + 5) := Nat.succ_mul _ _
  set P1 := x.regs p1 with hP1
  set S1 := x.regs s1 with hS1
  set P2 := x.regs p2 with hP2
  set S2 := x.regs s2 with hS2
  have hyU : y.mem (P1 + S1 * k) = x.mem (P1 + S1 * k) := hmem _ hc1
  have hyV : y.mem (P2 + S2 * k) = x.mem (P2 + S2 * k) := hmem _ hc2
  have hf1 : Fits w (S1 * k) := hfit.of_le (by omega)
  have hf2 : Fits w (S2 * k) := hfit.of_le (by omega)
  have hf3 : Fits w (P1 + S1 * k) := hfit.of_le (by omega)
  have hf4 : Fits w (P2 + S2 * k) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  -- digit bounds
  have hlu : digitLen w (u k).natAbs ≤ L₁ := hUL
  have hlv : digitLen w (v k).natAbs ≤ L₂ := hVL
  have hlacc : digitLen w (∑ j ∈ Finset.range k, u j * v j).natAbs ≤ K :=
    (digitLen_sum_mul_le hw (fun j hj => (hu j (by omega)).2.2)
      (fun j hj => (hv j (by omega)).2.2)).trans (by omega)
  have hlprod : digitLen w (u k * v k).natAbs ≤ K := by
    rw [Int.natAbs_mul]
    exact (NatMul.digitLen_mul_le hw _ _).trans (by omega)
  unfold body
  wram_exec [hs1, hk, hp1, hyU, hs2, hp2, hyV, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs mPa = x.mem (P1 + S1 * k) := by subst hy₁; wram_simp
  have e₂ : y₁.regs mPb = x.mem (P2 + S2 * k) := by subst hy₁; wram_simp
  have e₃ : y₁.regs mBeta = radix w := by subst hy₁; wram_simp
  have e₄ : y₁.regs mFr = F := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hU₁ : IntAt w y₁.mem (y₁.regs mPa) (u k) F := by
    rw [e₁, em₁]
    exact (hU.mono_mem fun c hc => hmem c hc).mono (by omega)
  have hV₁ : IntAt w y₁.mem (y₁.regs mPb) (v k) F := by
    rw [e₂, em₁]
    exact (hV.mono_mem fun c hc => hmem c hc).mono (by omega)
  wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 48) (by norm_num)))
      (z₁ := u k) (z₂ := v k) (f := F) e₃ e₄ hU₁ hV₁
      (hfit.of_le (by unfold IntMul.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs mFr = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs mRes = F := hres₂
  have hP₂' : IntAt w y₂.mem F (u k * v k) F₁ := by rw [← hF₁]; exact hP₂
  have hhi₂' : F₁ ≤ F + IntMul.alloc (digitLen w (u k).natAbs) (digitLen w (v k).natAbs) := by
    rw [← hF₁]; exact hhi₂
  unfold IntMul.alloc at hhi₂'
  have hFF₁ : F < F₁ := hP₂'.lt
  have k₂ : ∀ r : Fin 48, 36 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res : y₂.regs res = R := by rw [k₂ res (by decide)]; subst hy₁; wram_simp [hR]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have hacc₂ : IntAt w y₂.mem R (∑ j ∈ Finset.range k, u j * v j) F₁ :=
    ((hacc.mono_mem fun c hc => by rw [hmem₂ c hc, em₁]).mono hFF₁.le)
  wram_exec [hF₁, hres₂', y₂res, y₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have f₁ : y₃.regs aPa = R := by subst hy₃; wram_simp
  have f₂ : y₃.regs aPb = F := by subst hy₃; wram_simp
  have f₃ : y₃.regs aBeta = radix w := by subst hy₃; wram_simp
  have f₄ : y₃.regs aFr = F₁ := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hA₃ : IntAt w y₃.mem (y₃.regs aPa) (∑ j ∈ Finset.range k, u j * v j) F₁ := by
    rw [f₁, em₃]; exact hacc₂
  have hB₃ : IntAt w y₃.mem (y₃.regs aPb) (u k * v k) F₁ := by
    rw [f₂, em₃]; exact hP₂'
  wram_call (IntAdd.exec hw (y₃.comap (natBank (k := 30) (n := 48) (by norm_num)))
      (z₁ := ∑ j ∈ Finset.range k, u j * v j) (z₂ := u k * v k) (f := F₁) f₃ f₄ hA₃ hB₃
      (hfit.of_le (by unfold IntAdd.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₄.regs aFr = F' := ⟨_, rfl⟩
  have hres₄' : y₄.regs aRes = F₁ := hres₄
  have hP₄' : IntAt w y₄.mem F₁ (∑ j ∈ Finset.range k, u j * v j + u k * v k) F₂ := by
    rw [← hF₂]; exact hP₄
  have hhi₄' : F₂ ≤ F₁ + IntAdd.alloc (digitLen w (∑ j ∈ Finset.range k, u j * v j).natAbs)
      (digitLen w (u k * v k).natAbs) := by rw [← hF₂]; exact hhi₄
  unfold IntAdd.alloc at hhi₄'
  have k₄ : ∀ r : Fin 48, 30 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r (natBank_ne _ hr)
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide)]; subst hy₃; wram_simp; rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  have y₄kk : y₄.regs kk = k := by
    rw [k₄ kk (by decide)]; subst hy₃; wram_simp; rw [k₂ kk (by decide)]; subst hy₁; wram_simp [hk]
  have hmax : max (digitLen w (∑ j ∈ Finset.range k, u j * v j).natAbs)
      (digitLen w (u k * v k).natAbs) ≤ K := max_le hlacc hlprod
  wram_exec [hF₂, hres₄', y₄one, y₄kk]
  have hT₁ : IntMul.time (digitLen w (u k).natAbs) (digitLen w (v k).natAbs) ≤
      IntMul.time L₁ L₂ := by
    unfold IntMul.time
    have h1 : 13 * digitLen w (u k).natAbs * digitLen w (v k).natAbs ≤ 13 * L₁ * L₂ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 13 hlu) hlv
    omega
  have hT₂ : IntAdd.time (digitLen w (∑ j ∈ Finset.range k, u j * v j).natAbs)
      (digitLen w (u k * v k).natAbs) ≤ IntAdd.time K K := by
    unfold IntAdd.time; omega
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₄ p1 (by decide)]; subst hy₃; wram_simp; rw [k₂ p1 (by decide)]
    subst hy₁; wram_simp [hp1]
    exact hP1
  · wram_simp; rw [k₄ s1 (by decide)]; subst hy₃; wram_simp; rw [k₂ s1 (by decide)]
    subst hy₁; wram_simp [hs1]
    exact hS1
  · wram_simp; rw [k₄ p2 (by decide)]; subst hy₃; wram_simp; rw [k₂ p2 (by decide)]
    subst hy₁; wram_simp [hp2]
    exact hP2
  · wram_simp; rw [k₄ s2 (by decide)]; subst hy₃; wram_simp; rw [k₂ s2 (by decide)]
    subst hy₁; wram_simp [hs2]
    exact hS2
  · wram_simp; rw [k₄ nn (by decide)]; subst hy₃; wram_simp; rw [k₂ nn (by decide)]
    subst hy₁; wram_simp [hnn]
  · wram_simp; rw [k₄ beta (by decide)]; subst hy₃; wram_simp [y₂beta]
  · wram_simp [y₄one]
  · wram_simp; omega
  · wram_simp
    rw [Finset.sum_range_succ]
    exact hP₄'
  · wram_simp
    show F₂ ≤ f + 2 + (k + 1) * (2 * K + 5)
    omega
  · intro c hc
    wram_simp
    rw [hmem₄ c (by omega), em₃, hmem₂ c (by omega), em₁, hmem c hc]

/-- **Integer dot product.** For `w ≥ 2`, the radix in `beta`, `n` in `nn`, and two sequences of
integers `u k`, `v k` (`k < n`) given by pointer cells at `p1 + s1 k` and `p2 + s2 k` below the
frontier `f`, with at most `L₁` and `L₂` digits, and `f + alloc n L₁ L₂` fitting a word, the
program computes `∑_{k < n} u k v k` (`IntMul`, `IntAdd`), leaves its address in `res` (in
`[f, frontier)`), within `time n L₁ L₂` instructions. All new cells lie in `[f, f + alloc n L₁ L₂)`.
Memory below `f` and the registers `beta`, `p1`, `s1`, `p2`, `s2`, `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {n L₁ L₂ f : ℕ} {u v : ℕ → ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hn : x.regs nn = n)
    (hu : ∀ k < n, x.regs p1 + x.regs s1 * k < f ∧
      IntAt w x.mem (x.mem (x.regs p1 + x.regs s1 * k)) (u k) f ∧ digitLen w (u k).natAbs ≤ L₁)
    (hv : ∀ k < n, x.regs p2 + x.regs s2 * k < f ∧
      IntAt w x.mem (x.mem (x.regs p2 + x.regs s2 * k)) (v k) f ∧ digitLen w (v k).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc n L₁ L₂)) :
    ∃ y, ExecWithin w program x y (time n L₁ L₂) ∧ f ≤ y.regs res ∧
      IntAt w y.mem (y.regs res) (∑ k ∈ Finset.range n, u k * v k) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n L₁ L₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs beta = radix w ∧ y.regs p1 = x.regs p1 ∧ y.regs s1 = x.regs s1 ∧
      y.regs p2 = x.regs p2 ∧ y.regs s2 = x.regs s2 ∧ y.regs nn = n := by
  have hal : alloc n L₁ L₂ = 2 + n * (2 * (L₁ + L₂ + n) + 5) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x f n L₁ L₂ u v (y₁.regs kk) y₁ := by
    rw [hk₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hn],
      by wram_simp [hbeta], by wram_simp, by wram_simp [hf]; exact le_rfl, ?_,
      by wram_simp [hf]; omega, fun c hc => by wram_simp [hf]⟩
    wram_simp [hf]
    rw [Finset.sum_range_zero]
    exact intAt_zero_of (by simp) (by simp) le_rfl
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := kk) (limit := nn) (body := body)
    (Inv w x f n L₁ L₂ u v) (fun y hy => hy.2.2.2.2.1) (body_step hw x hu hv hfit)
    (by omega) hI₁
  rw [hk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hp1, hs1, hp2, hs2, hnn, hbeta₂, -, hres, hacc, hfr, hmem⟩ := hI₂
  exact ⟨by unfold time; omega, hres, hacc, by omega, hmem, hbeta₂, hp1, hs1, hp2, hs2, hnn⟩

/-- **Integer dot product on renamed registers.** `IntDotW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 48 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n L₁ L₂ f : ℕ} {u v : ℕ → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = n)
    (hu : ∀ k < n, x.regs (g p1) + x.regs (g s1) * k < f ∧
      IntAt w x.mem (x.mem (x.regs (g p1) + x.regs (g s1) * k)) (u k) f ∧
      digitLen w (u k).natAbs ≤ L₁)
    (hv : ∀ k < n, x.regs (g p2) + x.regs (g s2) * k < f ∧
      IntAt w x.mem (x.mem (x.regs (g p2) + x.regs (g s2) * k)) (v k) f ∧
      digitLen w (v k).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc n L₁ L₂)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n L₁ L₂) ∧ f ≤ y.regs (g res) ∧
      IntAt w y.mem (y.regs (g res)) (∑ k ∈ Finset.range n, u k * v k) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n L₁ L₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g beta) = radix w ∧ y.regs (g p1) = x.regs (g p1) ∧
      y.regs (g s1) = x.regs (g s1) ∧ y.regs (g p2) = x.regs (g p2) ∧
      y.regs (g s2) = x.regs (g s2) ∧ y.regs (g nn) = n ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hn hu hv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IntDotW

/-! ### Matrix-vector products -/

/-- A vector `Fin d → ℤ` extended by `0` to all indices. -/
def finExt {d : ℕ} (v : Fin d → ℤ) (k : ℕ) : ℤ := if h : k < d then v ⟨k, h⟩ else 0

/-- `finExt` on an index below `d`. -/
theorem finExt_of_lt {d : ℕ} (v : Fin d → ℤ) {k : ℕ} (hk : k < d) : finExt v k = v ⟨k, hk⟩ := by
  simp [finExt, hk]

/-- A matrix-vector product as a sum over a range, through functions extending the entries. -/
theorem mulVec_eq_sum_range {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ)
    (e : ℕ → ℕ → ℤ) (he : ∀ i j : Fin d, e i j = A i j) (i : Fin d) :
    A.mulVec v i = ∑ k ∈ Finset.range d, e i k * finExt v k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => e i k * finExt v k) d]
  simp only [Matrix.mulVec, dotProduct, he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finExt_of_lt v k.2]

namespace MatVecW

/-- Bank register: `IntDotW.p1`. -/
abbrev dP1 : Fin 62 := 36
/-- Bank register: `IntDotW.s1`. -/
abbrev dS1 : Fin 62 := 37
/-- Bank register: `IntDotW.p2`. -/
abbrev dP2 : Fin 62 := 38
/-- Bank register: `IntDotW.s2`. -/
abbrev dS2 : Fin 62 := 39
/-- Bank register: `IntDotW.nn`. -/
abbrev dNn : Fin 62 := 40
/-- Bank register: `IntDotW.beta`. -/
abbrev dBeta : Fin 62 := 41
/-- Bank register: `IntDotW.frontier`. -/
abbrev dFr : Fin 62 := 42
/-- Bank register: `IntDotW.res`. -/
abbrev dRes : Fin 62 := 43
/-- The address of the matrix (`IntMatTableAt`; preserved). -/
abbrev pa : Fin 62 := 48
/-- The address of the vector (`IntVecAt`; preserved). -/
abbrev pv : Fin 62 := 49
/-- The radix (preserved). -/
abbrev beta : Fin 62 := 50
/-- The frontier. -/
abbrev frontier : Fin 62 := 51
/-- The result: the address of the product vector, the initial frontier. -/
abbrev res : Fin 62 := 52
/-- The dimension. -/
abbrev dd : Fin 62 := 53
/-- The address of the first entry pointer of the matrix. -/
abbrev base : Fin 62 := 54
/-- The address of the first entry pointer of the vector. -/
abbrev vp : Fin 62 := 55
/-- The address of the first entry pointer of the result. -/
abbrev vals : Fin 62 := 56
/-- The row index. -/
abbrev r : Fin 62 := 57
/-- Scratch. -/
abbrev t : Fin 62 := 58
/-- Address scratch. -/
abbrev a : Fin 62 := 59
/-- Constant one. -/
abbrev one : Fin 62 := 60
/-- Constant two. -/
abbrev two : Fin 62 := 61

/-- The entry of row `r`: the dot product of the row with the vector (`IntDotW`). -/
def body : Code .standard 62 := ram[
  t ← r * dd; dP1 ← base + t; dS1 ← one; dP2 ← vp; dS2 ← one; dNn ← dd; dBeta ← beta;
  dFr ← frontier;
  ⟪IntDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFr; t ← dRes; a ← vals + r; *a ← t; r ← r + one ]

/-- All rows. -/
def loop : Code .standard 62 := .loop (.lt r dd) body

/-- Reserve the header and the entry pointers of the result at the frontier, and compute the
entries. -/
def program : Code .standard 62 := ram[
  one ← #1; two ← #2; dd ← *pa; res ← frontier; *res ← dd; vals ← res + one;
  frontier ← vals + dd; base ← pa + two; vp ← pv + one; r ← #0; ⟪loop⟫ ]

/-- The instruction bound for dimension `d` and entries of at most `L₁` (matrix) and `L₂`
(vector) digits. -/
def time (d L₁ L₂ : ℕ) : ℕ := d * (IntDotW.time d L₁ L₂ + 15) + 12

/-- The cells allocated at the frontier. -/
def alloc (d L₁ L₂ : ℕ) : ℕ := 1 + d + d * IntDotW.alloc d L₁ L₂

/-- The invariant after `k` rows, for the table `T` of the matrix and the vector `v`. -/
def Inv (w : ℕ) (x : Data 62) (f dim L₁ L₂ : ℕ) (T : Cslib.LinearAlgebra.IntTable)
    (v : Fin dim → ℤ) (k : ℕ) (y : Data 62) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pv = x.regs pv ∧ y.regs beta = radix w ∧ y.regs res = f ∧
    y.regs dd = dim ∧ y.regs base = x.regs pa + 2 ∧ y.regs vp = x.regs pv + 1 ∧
    y.regs vals = f + 1 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    f + 1 + dim ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 1 + dim + k * IntDotW.alloc dim L₁ L₂ ∧
    y.mem f = dim ∧
    (∀ i < k, f + 1 + dim ≤ y.mem (f + 1 + i) ∧
      IntAt w y.mem (y.mem (f + 1 + i)) (∑ j ∈ Finset.range dim, T.entry i j * finExt v j)
        (y.regs frontier)) ∧
    (∀ c < f, y.mem c = x.mem c)

/-- **One row.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 62) {dim L₁ L₂ f : ℕ}
    {T : Cslib.LinearAlgebra.IntTable} {v : Fin dim → ℤ}
    (hT : IntTableAt w x.mem (x.regs pa) T f) (hrows : T.numRows = dim)
    (hcols : T.numCols = dim) (hv : IntVecAt w x.mem (x.regs pv) v f)
    (hLT : ∀ i < dim, ∀ j < dim, digitLen w (T.entry i j).natAbs ≤ L₁)
    (hLv : ∀ j : Fin dim, digitLen w (v j).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc dim L₁ L₂)) (y : Data 62)
    (hy : Inv w x f dim L₁ L₂ T v (y.regs r) y) (hlt : y.regs r < dim) :
    ∃ z, ExecWithin w body y z (IntDotW.time dim L₁ L₂ + 13) ∧
      Inv w x f dim L₁ L₂ T v (y.regs r + 1) z ∧ z.regs r = y.regs r + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs r = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpa, hpv, hbeta, hres, hdd, hbase, hvp, hvals, hone, htwo, hlo, hhi, hcell, hrows',
    hmem⟩ := hy
  obtain ⟨-, hTf, -, -, hTe⟩ := hT
  rw [hrows, hcols] at hTf
  rw [hcols] at hTe
  obtain ⟨hvf, -, hve⟩ := hv
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hrows'
  set PA := x.regs pa with hPA
  set PV := x.regs pv with hPV
  have hal : alloc dim L₁ L₂ = 1 + dim + dim * IntDotW.alloc dim L₁ L₂ := rfl
  have hkd : (k + 1) * IntDotW.alloc dim L₁ L₂ ≤ dim * IntDotW.alloc dim L₁ L₂ :=
    Nat.mul_le_mul_right _ hlt
  have hsucc : (k + 1) * IntDotW.alloc dim L₁ L₂ =
      k * IntDotW.alloc dim L₁ L₂ + IntDotW.alloc dim L₁ L₂ := Nat.succ_mul _ _
  have hrow : (k + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hlt
  have hrow' : (k + 1) * dim = k * dim + dim := Nat.succ_mul _ _
  have hfk : Fits w (k * dim) := hfit.of_le (by omega)
  have hfb : Fits w (PA + 2 + k * dim) := hfit.of_le (by omega)
  have hfa : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hk, hdd, hbase, hone, hvp, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs dP1 = PA + 2 + k * dim := by subst hy₁; wram_simp
  have e₂ : y₁.regs dS1 = 1 := by subst hy₁; wram_simp
  have e₃ : y₁.regs dP2 = PV + 1 := by subst hy₁; wram_simp
  have e₄ : y₁.regs dS2 = 1 := by subst hy₁; wram_simp
  have e₅ : y₁.regs dNn = dim := by subst hy₁; wram_simp
  have e₆ : y₁.regs dBeta = radix w := by subst hy₁; wram_simp
  have e₇ : y₁.regs dFr = F := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hU : ∀ j < dim, y₁.regs dP1 + y₁.regs dS1 * j < F ∧
      IntAt w y₁.mem (y₁.mem (y₁.regs dP1 + y₁.regs dS1 * j)) (T.entry k j) F ∧
      digitLen w (T.entry k j).natAbs ≤ L₁ := by
    intro j hj
    rw [e₁, e₂, em₁]
    have hidx : k * dim + j < dim * dim := by omega
    have e : PA + 2 + k * dim + 1 * j = PA + 2 + (k * dim + j) := by omega
    rw [e, hmem _ (by omega)]
    exact ⟨by omega, ((hTe k (by omega) j hj).mono_mem hmem).mono (by omega), hLT k hlt j hj⟩
  have hV : ∀ j < dim, y₁.regs dP2 + y₁.regs dS2 * j < F ∧
      IntAt w y₁.mem (y₁.mem (y₁.regs dP2 + y₁.regs dS2 * j)) (finExt v j) F ∧
      digitLen w (finExt v j).natAbs ≤ L₂ := by
    intro j hj
    rw [e₃, e₄, em₁]
    have e : PV + 1 + 1 * j = PV + 1 + (⟨j, hj⟩ : Fin dim) := by simp
    rw [e, hmem _ (by simp; omega), finExt_of_lt v hj]
    exact ⟨by simp; omega, ((hve ⟨j, hj⟩).mono_mem hmem).mono (by omega), hLv ⟨j, hj⟩⟩
  wram_call (IntDotW.exec hw (y₁.comap (natBank (k := 48) (n := 62) (by norm_num)))
      (n := dim) (L₁ := L₁) (L₂ := L₂) (f := F) (u := fun j => T.entry k j) (v := finExt v)
      e₆ e₇ e₅ hU hV (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs dFr = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₂.regs dRes = q := ⟨_, rfl⟩
  have hres₂' : F ≤ Q := by rw [← hQ]; exact hres₂
  have hP₂' : IntAt w y₂.mem Q (∑ j ∈ Finset.range dim, T.entry k j * finExt v j) F₁ := by
    rw [← hF₁, ← hQ]; exact hP₂
  have hhi₂' : F₁ ≤ F + IntDotW.alloc dim L₁ L₂ := by rw [← hF₁]; exact hhi₂
  have hQF₁ : Q < F₁ := hP₂'.lt
  have k₂ : ∀ q : Fin 62, 48 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have y₂vals : y₂.regs vals = f + 1 := by
    rw [k₂ vals (by decide)]; subst hy₁; wram_simp [hvals]
  have y₂r : y₂.regs r = k := by rw [k₂ r (by decide)]; subst hy₁; wram_simp [hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  have hm₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  wram_exec [hF₁, hQ, y₂vals, y₂r, y₂one]
  have reg : ∀ q : Fin 62, 48 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ a → q ≠ r →
      y₂.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ dP1 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dP1.val < 48) hq)
    have n₂ : q ≠ dS1 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dS1.val < 48) hq)
    have n₃ : q ≠ dP2 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dP2.val < 48) hq)
    have n₄ : q ≠ dS2 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dS2.val < 48) hq)
    have n₅ : q ≠ dNn := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dNn.val < 48) hq)
    have n₆ : q ≠ dBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dBeta.val < 48) hq)
    have n₇ : q ≠ dFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dFr.val < 48) hq)
    rw [k₂ q hq]
    subst hy₁
    wram_simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [reg pa (by decide) (by decide) (by decide) (by decide) (by decide), hpa]
  · wram_simp; rw [reg pv (by decide) (by decide) (by decide) (by decide) (by decide), hpv]
  · wram_simp; rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [reg res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  · wram_simp; rw [reg dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  · wram_simp; rw [reg base (by decide) (by decide) (by decide) (by decide) (by decide), hbase]
  · wram_simp; rw [reg vp (by decide) (by decide) (by decide) (by decide) (by decide), hvp]
  · wram_simp [y₂vals]
  · wram_simp [y₂one]
  · wram_simp; rw [reg two (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hm₂ f (by omega), hcell]
  · intro i hi
    by_cases hik : i = k
    · subst hik
      wram_simp
      exact ⟨by omega, hP₂'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _⟩
    · have hik' : i < k := by omega
      obtain ⟨h1, h2⟩ := hrows' i hik'
      wram_simp
      rw [hm₂ _ (by omega)]
      refine ⟨h1, ?_⟩
      have h2' := (h2.mono_mem fun c hc => hm₂ c hc).mono (show F ≤ F₁ by omega)
      exact h2'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _
  · intro c hc
    wram_simp
    rw [hm₂ c (by omega), hmem c hc]

/-- **Matrix-vector product** (refines `Matrix.mulVec`). For `w ≥ 2`, the radix in `beta`, an
integer matrix `A` of dimension `d` at `pa` (`IntMatTableAt`) and an integer vector `v` at `pv`
(`IntVecAt`), both below the frontier `f`, with entries of at most `L₁` and `L₂` digits, and
`f + alloc d L₁ L₂` fitting a word, the program writes the vector `A v` at `f` (`IntVecAt`; its
entries are computed by `IntDotW` above the header), leaves `f` in `res`, within
`time d L₁ L₂` instructions. All new cells lie in `[f, f + alloc d L₁ L₂)`. Memory below `f` and
the registers `beta`, `pa`, `pv` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 62) {dim L₁ L₂ f : ℕ}
    {A : Matrix (Fin dim) (Fin dim) ℤ} {v : Fin dim → ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hA : IntMatTableAt w x.mem (x.regs pa) A f) (hv : IntVecAt w x.mem (x.regs pv) v f)
    (hLA : ∀ i j, digitLen w (A i j).natAbs ≤ L₁) (hLv : ∀ j, digitLen w (v j).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc dim L₁ L₂)) :
    ∃ y, ExecWithin w program x y (time dim L₁ L₂) ∧ y.regs res = f ∧
      IntVecAt w y.mem f (A.mulVec v) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc dim L₁ L₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pv = x.regs pv := by
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hA
  have hLT : ∀ i < dim, ∀ j < dim, digitLen w (T.entry i j).natAbs ≤ L₁ := by
    intro i hi j hj
    have e := hent ⟨i, hi⟩ ⟨j, hj⟩
    simp only at e
    rw [e]
    exact hLA _ _
  have hal : alloc dim L₁ L₂ = 1 + dim + dim * IntDotW.alloc dim L₁ L₂ := rfl
  have hT' := hT
  obtain ⟨-, hTf, hTr, -, -⟩ := hT'
  have hvf := hv.1
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfd : Fits w (f + 1 + dim) := hfit.of_le (by omega)
  have hfa : Fits w (x.regs pa + 2) := hfit.of_le (by rw [hrows, hcols] at hTf; omega)
  have hfv : Fits w (x.regs pv + 1) := hfit.of_le (by omega)
  have hTr' : x.mem (x.regs pa) = dim := by rw [hTr, hrows]
  unfold program
  wram_exec [hf, hTr']
  refine WP.name fun y₁ hy₁ => ?_
  have hr₁ : y₁.regs r = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x f dim L₁ L₂ T v (y₁.regs r) y₁ := by
    rw [hr₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hf],
      by wram_simp [hTr'], by wram_simp, by wram_simp, by wram_simp [hf], by wram_simp,
      by wram_simp, by wram_simp [hf, hTr']; omega, by wram_simp [hf, hTr']; omega,
      by wram_simp [hf, hTr'], fun i hi => absurd hi (Nat.not_lt_zero i),
      fun c hc => by wram_simp [hf]⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := r) (limit := dd) (body := body)
    (Inv w x f dim L₁ L₂ T v) (fun y hy => hy.2.2.2.2.1)
    (body_step hw x hT hrows hcols hv hLT hLv hfit) (by omega) hI₁
  rw [hr₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hpa, hpv, hbeta₂, hres₂, -, -, -, -, -, -, hlo, hhi, hcell, hrows₂, hmem⟩ := hI₂
  have e : dim * (IntDotW.time dim L₁ L₂ + 13 + 2) = dim * (IntDotW.time dim L₁ L₂ + 15) := rfl
  refine ⟨by unfold time; omega, hres₂, ⟨hlo, hcell, fun j => ?_⟩, by omega, hmem, hbeta₂, hpa,
    hpv⟩
  rw [mulVec_eq_sum_range A v T.entry hent j]
  exact (hrows₂ j j.2).2

/-- **Matrix-vector product on renamed registers.** `MatVecW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 62 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {dim L₁ L₂ f : ℕ} {A : Matrix (Fin dim) (Fin dim) ℤ} {v : Fin dim → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hA : IntMatTableAt w x.mem (x.regs (g pa)) A f) (hv : IntVecAt w x.mem (x.regs (g pv)) v f)
    (hLA : ∀ i j, digitLen w (A i j).natAbs ≤ L₁) (hLv : ∀ j, digitLen w (v j).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc dim L₁ L₂)) :
    ∃ y, ExecWithin w (program.rename g) x y (time dim L₁ L₂) ∧ y.regs (g res) = f ∧
      IntVecAt w y.mem f (A.mulVec v) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc dim L₁ L₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hA hv hLA hLv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end MatVecW

/-! ### Lift indices -/

/-- The number `1` has one digit. -/
theorem digitLen_one_of_two_le {w : ℕ} (hw : 2 ≤ w) : digitLen w 1 = 1 := by
  have h := one_lt_radix hw
  unfold digitLen digitsOf
  rw [Nat.digits_of_lt (radix w) 1 one_ne_zero h]
  rfl

/-- The block of the number `1`: the digit count `1` and the digit `1`. -/
theorem holds_one_of {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p : ℕ} (h0 : m p = 1)
    (h1 : m (p + 1) = 1) : Holds w m p 1 := by
  have hβ := one_lt_radix hw
  rw [holds_iff hw, digitLen_one_of_two_le hw]
  refine ⟨h0, fun i hi => ?_⟩
  have hi0 : i = 0 := by omega
  subst hi0
  rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hβ]
  exact h1

/-- A tested bit as a number. -/
theorem testBit_ite_eq (A k : ℕ) : (if A.testBit k then 1 else 0) = A / 2 ^ k % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (A / 2 ^ k) (show 0 < 2 by norm_num)
  by_cases h : A / 2 ^ k % 2 = 1
  · simp [h]
  · simp [h]
    omega

/-- The digit count of a difference. -/
theorem digitLen_sub_le {w : ℕ} (hw : 2 ≤ w) {a b : ℤ} {L : ℕ}
    (ha : digitLen w a.natAbs ≤ L) (hb : digitLen w b.natAbs ≤ L) :
    digitLen w (a - b).natAbs ≤ L + 1 :=
  (digitLen_mono (Int.natAbs_sub_le a b)).trans
    ((digitLen_add_le hw _ _).trans (by omega))

namespace LiftIdxW

open Algorithm Algorithm.TwoAdic

/-- Bank register: first operand of `IntSub`. -/
abbrev sPa : Fin 48 := 16
/-- Bank register: second operand of `IntSub`. -/
abbrev sPb : Fin 48 := 17
/-- Bank register: radix of `IntSub`. -/
abbrev sBeta : Fin 48 := 18
/-- Bank register: frontier of `IntSub`. -/
abbrev sFr : Fin 48 := 19
/-- Bank register: result of `IntSub`. -/
abbrev sRes : Fin 48 := 20
/-- Bank register: frontier of `NatSub`. -/
abbrev uFr : Fin 48 := 0
/-- Bank register: result of `NatSub`. -/
abbrev uRes : Fin 48 := 1
/-- Bank register: first operand of `NatSub`. -/
abbrev uPa : Fin 48 := 2
/-- Bank register: second operand of `NatSub`. -/
abbrev uPb : Fin 48 := 3
/-- Bank register: radix of `NatSub`. -/
abbrev uBeta : Fin 48 := 4
/-- Bank register: the block of `NatTestBit`. -/
abbrev tPa : Fin 48 := 0
/-- Bank register: the half width of `NatTestBit`. -/
abbrev tHalf : Fin 48 := 1
/-- Bank register: the bit index of `NatTestBit`. -/
abbrev tK : Fin 48 := 2
/-- Bank register: the answer of `NatTestBit`. -/
abbrev tBit : Fin 48 := 3
/-- The address of the vector `v` (`IntVecAt`; preserved). -/
abbrev pv : Fin 48 := 30
/-- The address of the base vector `x` (`IntVecAt`; preserved). -/
abbrev px : Fin 48 := 31
/-- The level `i` (preserved). -/
abbrev ii : Fin 48 := 32
/-- The radix (preserved). -/
abbrev beta : Fin 48 := 33
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 48 := 34
/-- The frontier (restored at the end). -/
abbrev frontier : Fin 48 := 35
/-- The result: the number of the lift index. -/
abbrev res : Fin 48 := 36
/-- The dimension. -/
abbrev dd : Fin 48 := 37
/-- The coordinate index. -/
abbrev j : Fin 48 := 38
/-- The address of the current difference `vⱼ - xⱼ`. -/
abbrev z : Fin 48 := 39
/-- Its sign. -/
abbrev sgn : Fin 48 := 40
/-- The current bit. -/
abbrev b : Fin 48 := 41
/-- `2^j`. -/
abbrev pw : Fin 48 := 42
/-- The address of the block of the number `1`. -/
abbrev onep : Fin 48 := 43
/-- Constant one. -/
abbrev one : Fin 48 := 44
/-- Constant zero. -/
abbrev zero : Fin 48 := 45
/-- Scratch. -/
abbrev t : Fin 48 := 46
/-- The initial frontier. -/
abbrev f0 : Fin 48 := 47

/-- The bit `(z / 2^i) mod 2` of the integer at `z`: bit `i` of `|z|` for `z ≥ 0`, and the
complement of bit `i` of `|z| - 1` (`NatSub`) for `z < 0` (`NatTestBit`). -/
def bitCode : Code .standard 48 := ram[
  sgn ← *z;
  if sgn = zero then [
    tPa ← z + one; tHalf ← half; tK ← ii;
    ⟪NatTestBit.program.rename (natBank (by norm_num))⟫;
    b ← tBit ]
  else [
    uPa ← z + one; uPb ← onep; uBeta ← beta; uFr ← frontier;
    ⟪NatSub.program.rename (natBank (by norm_num))⟫;
    frontier ← uFr; tPa ← uRes; tHalf ← half; tK ← ii;
    ⟪NatTestBit.program.rename (natBank (by norm_num))⟫;
    b ← one - tBit ] ]

/-- The instruction bound of `bitCode` for a magnitude of at most `la` digits. -/
def bitTime (la : ℕ) : ℕ := NatSub.time la 1 + NatTestBit.time + 12

/-- **One bit.** -/
theorem bitCode_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 48) {zv : ℤ} {i F Z P : ℕ}
    (hz : y.regs z = Z) (hZ : IntAt w y.mem Z zv F) (hF : y.regs frontier = F)
    (hi : y.regs ii = i) (hfi : Fits w i) (hhalf : y.regs half = w / 2)
    (hbeta : y.regs beta = radix w) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (honep : y.regs onep = P) (hP : Holds w y.mem P 1) (hPF : blockEnd w P 1 ≤ F)
    (hfit : Fits w (F + (digitLen w zv.natAbs + 1))) :
    ∃ y', ExecWithin w bitCode y y' (bitTime (digitLen w zv.natAbs)) ∧
      y'.regs b = (((zv / 2 ^ i : ℤ) : ZMod 2)).val ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + (digitLen w zv.natAbs + 1) ∧
      (∀ c < F, y'.mem c = y.mem c) ∧
      ∀ q : Fin 48, 30 ≤ q.val → q ≠ sgn → q ≠ b → q ≠ frontier → y'.regs q = y.regs q := by
  obtain ⟨hs, hN, hE⟩ := hZ
  have hE' := hE
  unfold blockEnd at hE'
  have hfz : Fits w (Z + 1) := hfit.of_le (by omega)
  have hfE : Fits w (blockEnd w (Z + 1) zv.natAbs) := hfit.of_le (by unfold blockEnd; omega)
  rw [LiftW.val_intCast_div_two_pow]
  by_cases hneg : zv < 0
  · rw [ite_eq_left hneg] at hs ⊢
    have hpos : 1 ≤ zv.natAbs := by omega
    unfold bitCode
    wram_exec [hz, hs, hzero, hbeta, hF, honep, hone]
    refine WP.name fun y₁ hy₁ => ?_
    have e₁ : y₁.regs uPa = Z + 1 := by subst hy₁; wram_simp
    have e₂ : y₁.regs uPb = P := by subst hy₁; wram_simp
    have e₃ : y₁.regs uBeta = radix w := by subst hy₁; wram_simp
    have e₄ : y₁.regs uFr = F := by subst hy₁; wram_simp
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (NatSub.exec hw (y₁.comap (natBank (k := 16) (n := 48) (by norm_num)))
        (A := zv.natAbs) (B := 1) (f := F) e₃ e₄
        (by show Holds w y₁.mem (y₁.regs uPa) _; rw [e₁, em₁]; exact hN)
        (by show blockEnd w (y₁.regs uPa) _ ≤ F; rw [e₁]; exact hE)
        (by show Holds w y₁.mem (y₁.regs uPb) _; rw [e₂, em₁]; exact hP)
        (by show blockEnd w (y₁.regs uPb) _ ≤ F; rw [e₂]; exact hPF) hpos
        (hfit.of_le (by unfold NatSub.alloc; omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs uFr = F' := ⟨_, rfl⟩
    have hres₂' : y₂.regs uRes = F := hres₂
    have hlo₂' : blockEnd w F (zv.natAbs - 1) ≤ F₁ := by rw [← hF₁]; exact hlo₂
    have hhi₂' : F₁ ≤ F + NatSub.alloc (digitLen w zv.natAbs) (digitLen w 1) := by
      rw [← hF₁]; exact hhi₂
    unfold NatSub.alloc at hhi₂'
    have k₂ : ∀ q : Fin 48, 16 ≤ q.val → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q (natBank_ne _ hq)
    have y₂half : y₂.regs half = w / 2 := by
      rw [k₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
    have y₂ii : y₂.regs ii = i := by rw [k₂ ii (by decide)]; subst hy₁; wram_simp [hi]
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
    have hfF₁ : Fits w F₁ := hfit.of_le (by omega)
    wram_exec [hF₁, hres₂', y₂half, y₂ii]
    refine WP.name fun y₃ hy₃ => ?_
    have g₁ : y₃.regs tHalf = w / 2 := by subst hy₃; wram_simp
    have g₂ : Fits w (y₃.regs tK) := by subst hy₃; wram_simp; exact hfi
    have g₃ : Holds w y₃.mem (y₃.regs tPa) (zv.natAbs - 1) := by
      subst hy₃; wram_simp; exact hH₂
    have g₄ : Fits w (blockEnd w (y₃.regs tPa) (zv.natAbs - 1)) := by
      subst hy₃; wram_simp; exact hfF₁.of_le hlo₂'
    have g₅ : y₃.regs tK = i := by subst hy₃; wram_simp
    wram_call (NatTestBit.exec hw (y₃.comap (natBank (k := 11) (n := 48) (by norm_num)))
        g₁ g₂ g₃ g₄)
      renamed (natBank_injective _) with y₄ ⟨⟨hbit₄, hmem₄, -, -, -⟩, hout₄⟩
    have hbit₄' : y₄.regs tBit = if (zv.natAbs - 1).testBit i then 1 else 0 := by
      rw [← g₅]; exact hbit₄
    have k₄ : ∀ q : Fin 48, 11 ≤ q.val → y₄.regs q = y₃.regs q :=
      fun q hq => hout₄ q (natBank_ne _ hq)
    have y₄one : y₄.regs one = 1 := by
      rw [k₄ one (by decide)]; subst hy₃; wram_simp [y₂one]
    wram_exec [hbit₄', y₄one]
    have hd1 : digitLen w 1 = 1 := digitLen_one_of_two_le hw
    refine ⟨by unfold bitTime NatTestBit.time NatSub.time; omega, ?_, ?_, ?_, fun c hc => ?_, fun q hq h₁ h₂ h₃ => ?_⟩
    · wram_simp
      rw [testBit_ite_eq]
    · wram_simp
      rw [k₄ frontier (by decide)]; subst hy₃; wram_simp [hF₁]
      unfold blockEnd at hlo₂'
      omega
    · wram_simp
      rw [k₄ frontier (by decide)]; subst hy₃; wram_simp [hF₁]
      omega
    · wram_simp
      rw [hmem₄, show y₃.mem = y₂.mem by subst hy₃; rfl, hmem₂ c hc, em₁]
    · wram_simp
      have n₁ : q ≠ tPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : tPa.val < 30) hq)
      have n₂ : q ≠ tHalf := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : tHalf.val < 30) hq)
      have n₃ : q ≠ tK := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : tK.val < 30) hq)
      have n₄ : q ≠ uPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : uPa.val < 30) hq)
      have n₅ : q ≠ uPb := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : uPb.val < 30) hq)
      have n₆ : q ≠ uBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : uBeta.val < 30) hq)
      have n₇ : q ≠ uFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : uFr.val < 30) hq)
      rw [k₄ q (by omega)]
      subst hy₃
      wram_simp
      rw [k₂ q (by omega)]
      subst hy₁
      wram_simp
  · rw [ite_eq_right hneg] at hs ⊢
    unfold bitCode
    wram_exec [hz, hs, hzero, hhalf, hi, hone]
    refine WP.name fun y₃ hy₃ => ?_
    have g₁ : y₃.regs tHalf = w / 2 := by subst hy₃; wram_simp
    have g₂ : Fits w (y₃.regs tK) := by subst hy₃; wram_simp; exact hfi
    have g₃ : Holds w y₃.mem (y₃.regs tPa) zv.natAbs := by
      subst hy₃; wram_simp; exact hN
    have g₄ : Fits w (blockEnd w (y₃.regs tPa) zv.natAbs) := by
      subst hy₃; wram_simp; exact hfE
    have g₅ : y₃.regs tK = i := by subst hy₃; wram_simp
    wram_call (NatTestBit.exec hw (y₃.comap (natBank (k := 11) (n := 48) (by norm_num)))
        g₁ g₂ g₃ g₄)
      renamed (natBank_injective _) with y₄ ⟨⟨hbit₄, hmem₄, -, -, -⟩, hout₄⟩
    have hbit₄' : y₄.regs tBit = if zv.natAbs.testBit i then 1 else 0 := by
      rw [← g₅]; exact hbit₄
    have k₄ : ∀ q : Fin 48, 11 ≤ q.val → y₄.regs q = y₃.regs q :=
      fun q hq => hout₄ q (natBank_ne _ hq)
    wram_exec [hbit₄']
    refine ⟨by unfold bitTime NatTestBit.time; omega, ?_, ?_, ?_, fun c hc => ?_, fun q hq h₁ h₂ h₃ => ?_⟩
    · wram_simp
      rw [testBit_ite_eq]
    · wram_simp
      rw [k₄ frontier (by decide)]; subst hy₃; wram_simp [hF]
      exact le_rfl
    · wram_simp
      rw [k₄ frontier (by decide)]; subst hy₃; wram_simp [hF]
      omega
    · wram_simp
      rw [hmem₄]
      subst hy₃
      rfl
    · wram_simp
      have n₁ : q ≠ tPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : tPa.val < 30) hq)
      have n₂ : q ≠ tHalf := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : tHalf.val < 30) hq)
      have n₃ : q ≠ tK := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : tK.val < 30) hq)
      rw [k₄ q (by omega)]
      subst hy₃
      wram_simp

/-- One coordinate: the difference `vⱼ - xⱼ` (`IntSub`), its bit (`bitCode`), added with the
weight `2^j`. -/
def body : Code .standard 48 := ram[
  t ← pv + one; t ← t + j; sPa ← *t;
  t ← px + one; t ← t + j; sPb ← *t;
  sBeta ← beta; sFr ← frontier;
  ⟪IntSub.program.rename (natBank (by norm_num))⟫;
  frontier ← sFr; z ← sRes;
  ⟪bitCode⟫;
  b ← b * pw; res ← res + b; pw ← pw + pw; j ← j + one ]

/-- All coordinates. -/
def loop : Code .standard 48 := .loop (.lt j dd) body

/-- Write the block of `1` at the frontier, add the bits of all coordinates, and restore the
frontier (all cells written are scratch). -/
def program : Code .standard 48 := ram[
  one ← #1; zero ← #0; f0 ← frontier; *f0 ← one; t ← f0 + one; *t ← one; onep ← f0;
  frontier ← t + one; dd ← *pv; res ← #0; pw ← #1; j ← #0; ⟪loop⟫; frontier ← f0 ]

/-- The instruction bound of one coordinate, for entries of at most `L` digits. -/
def bodyTime (L : ℕ) : ℕ := IntSub.time L L + bitTime (L + 1) + 14

/-- The instruction bound for dimension `d` and entries of at most `L` digits. -/
def time (d L : ℕ) : ℕ := d * (bodyTime L + 2) + 15

/-- The scratch cells used above the frontier. -/
def alloc (d L : ℕ) : ℕ := 2 + d * (2 * L + 5)

/-- The bit of coordinate `j` of the lift index of `v` over `x` at level `i`. -/
def liftBit {d : ℕ} (i : ℕ) (v x : Fin d → ℤ) (j : ℕ) : ℕ :=
  (((finExt v j - finExt x j) / 2 ^ i : ℤ) : ZMod 2).val

/-- A bit is `0` or `1`. -/
theorem liftBit_lt {d : ℕ} (i : ℕ) (v x : Fin d → ℤ) (j : ℕ) : liftBit i v x j < 2 :=
  ZMod.val_lt _

/-- Binary numbers with `k` digits are below `2^k`. -/
theorem sum_bits_lt (u : ℕ → ℕ) (hu : ∀ e, u e < 2) (k : ℕ) :
    ∑ e ∈ Finset.range k, u e * 2 ^ e < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hu k
    have h2 : u k * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The number of the lift index** as a sum of the bits. -/
theorem res2Equiv_idx_eq_sum {d : ℕ} (i : ℕ) (x v : Fin d → ℤ) :
    (res2Equiv d (idx i x v) : ℕ) = ∑ j ∈ Finset.range d, liftBit i v x j * 2 ^ j := by
  rw [LiftW.res2Equiv_idx, ← Fin.sum_univ_eq_sum_range (fun j => liftBit i v x j * 2 ^ j) d]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [liftBit, finExt_of_lt v j.2, finExt_of_lt x j.2]

/-- The invariant after `k` coordinates. -/
def Inv (w : ℕ) (x : Data 48) (f dim i L : ℕ) (v xv : Fin dim → ℤ) (k : ℕ) (y : Data 48) :
    Prop :=
  y.regs pv = x.regs pv ∧ y.regs px = x.regs px ∧ y.regs ii = i ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs dd = dim ∧ y.regs onep = f ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.regs f0 = f ∧
    y.regs res = ∑ e ∈ Finset.range k, liftBit i v xv e * 2 ^ e ∧ y.regs pw = 2 ^ k ∧
    f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + k * (2 * L + 5) ∧
    y.mem f = 1 ∧ y.mem (f + 1) = 1 ∧ (∀ c < f, y.mem c = x.mem c)

/-- **One coordinate.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {dim i L f : ℕ} {v xv : Fin dim → ℤ}
    (hfi : Fits w i) (hv : IntVecAt w x.mem (x.regs pv) v f)
    (hx : IntVecAt w x.mem (x.regs px) xv f)
    (hLv : ∀ j, digitLen w (v j).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hpow : Fits w (2 ^ dim)) (hfit : Fits w (f + alloc dim L)) (y : Data 48)
    (hy : Inv w x f dim i L v xv (y.regs j) y) (hlt : y.regs j < dim) :
    ∃ z', ExecWithin w body y z' (bodyTime L) ∧
      Inv w x f dim i L v xv (y.regs j + 1) z' ∧ z'.regs j = y.regs j + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpv, hpx, hii, hbeta, hhalf, hdd, honep, hone, hzero, hf0, hres, hpw, hlo, hhi,
    hc0, hc1, hmem⟩ := hy
  obtain ⟨hvf, -, hve⟩ := hv
  obtain ⟨hxf, -, hxe⟩ := hx
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  set PV := x.regs pv with hPV
  set PX := x.regs px with hPX
  have hal : alloc dim L = 2 + dim * (2 * L + 5) := rfl
  have hkd : (k + 1) * (2 * L + 5) ≤ dim * (2 * L + 5) := Nat.mul_le_mul_right _ hlt
  have hsucc : (k + 1) * (2 * L + 5) = k * (2 * L + 5) + (2 * L + 5) := Nat.succ_mul _ _
  have hvk : v ⟨k, hlt⟩ = finExt v k := (finExt_of_lt v hlt).symm
  have hxk : xv ⟨k, hlt⟩ = finExt xv k := (finExt_of_lt xv hlt).symm
  have hU : IntAt w y.mem (y.mem (PV + 1 + k)) (finExt v k) F := by
    have h := hve ⟨k, hlt⟩
    simp only at h
    rw [hmem _ (by omega), ← hvk]
    exact (h.mono_mem hmem).mono (by omega)
  have hX : IntAt w y.mem (y.mem (PX + 1 + k)) (finExt xv k) F := by
    have h := hxe ⟨k, hlt⟩
    simp only at h
    rw [hmem _ (by omega), ← hxk]
    exact (h.mono_mem hmem).mono (by omega)
  have hLU : digitLen w (finExt v k).natAbs ≤ L := by rw [← hvk]; exact hLv _
  have hLX : digitLen w (finExt xv k).natAbs ≤ L := by rw [← hxk]; exact hLx _
  have hLD : digitLen w (finExt v k - finExt xv k).natAbs ≤ L + 1 := digitLen_sub_le hw hLU hLX
  have hpk : 2 ^ (k + 1) ≤ 2 ^ dim := Nat.pow_le_pow_right two_pos hlt
  have hsum := sum_bits_lt (liftBit i v xv) (liftBit_lt i v xv) k
  have hbk := liftBit_lt i v xv k
  have hf1 : Fits w (PV + 1 + k) := hfit.of_le (by omega)
  have hf2 : Fits w (PX + 1 + k) := hfit.of_le (by omega)
  have hf3 : Fits w (PV + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (PX + 1) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hpv, hone, hk, hpx, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs sPa = y.mem (PV + 1 + k) := by subst hy₁; wram_simp
  have e₂ : y₁.regs sPb = y.mem (PX + 1 + k) := by subst hy₁; wram_simp
  have e₃ : y₁.regs sBeta = radix w := by subst hy₁; wram_simp
  have e₄ : y₁.regs sFr = F := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntSub.exec hw (y₁.comap (natBank (k := 30) (n := 48) (by norm_num)))
      (z₁ := finExt v k) (z₂ := finExt xv k) (f := F) e₃ e₄
      (by show IntAt w y₁.mem (y₁.regs sPa) _ _; rw [e₁, em₁]; exact hU)
      (by show IntAt w y₁.mem (y₁.regs sPb) _ _; rw [e₂, em₁]; exact hX)
      (hfit.of_le (by unfold IntSub.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hD₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs sFr = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs sRes = F := hres₂
  have hD₂' : IntAt w y₂.mem F (finExt v k - finExt xv k) F₁ := by rw [← hF₁]; exact hD₂
  have hFF₁ : F < F₁ := hD₂'.lt
  have hhi₂' : F₁ ≤ F + IntSub.alloc (digitLen w (finExt v k).natAbs)
      (digitLen w (finExt xv k).natAbs) := by rw [← hF₁]; exact hhi₂
  unfold IntSub.alloc at hhi₂'
  have k₂ : ∀ q : Fin 48, 30 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  wram_exec [hF₁, hres₂']
  refine WP.name fun y₃ hy₃ => ?_
  have r₃ : ∀ q : Fin 48, 30 ≤ q.val → q ≠ frontier → q ≠ z → y₃.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    subst hy₃
    wram_simp
    exact k₂ q hq
  have r₁ : ∀ q : Fin 48, 30 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ sPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sPa.val < 30) hq)
    have n₂ : q ≠ sPb := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sPb.val < 30) hq)
    have n₃ : q ≠ sBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sBeta.val < 30) hq)
    have n₄ : q ≠ sFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sFr.val < 30) hq)
    subst hy₁
    wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hc0₃ : y₃.mem f = 1 := by rw [em₃, hm₂ f (by omega), hc0]
  have hc1₃ : y₃.mem (f + 1) = 1 := by rw [em₃, hm₂ (f + 1) (by omega), hc1]
  obtain ⟨y₄, hy₄, hb₄, hlo₄, hhi₄, hmem₄, hreg₄⟩ := bitCode_exec hw y₃ (zv := finExt v k - finExt xv k)
    (i := i) (F := F₁) (Z := F) (P := f) (by subst hy₃; wram_simp) (by rw [em₃]; exact hD₂')
    (by subst hy₃; wram_simp)
    (by rw [r₃ ii (by decide) (by decide) (by decide), r₁ ii (by decide) (by decide), hii])
    hfi
    (by rw [r₃ half (by decide) (by decide) (by decide), r₁ half (by decide) (by decide), hhalf])
    (by rw [r₃ beta (by decide) (by decide) (by decide), r₁ beta (by decide) (by decide), hbeta])
    (by rw [r₃ one (by decide) (by decide) (by decide), r₁ one (by decide) (by decide), hone])
    (by rw [r₃ zero (by decide) (by decide) (by decide), r₁ zero (by decide) (by decide), hzero])
    (by rw [r₃ onep (by decide) (by decide) (by decide), r₁ onep (by decide) (by decide), honep])
    (holds_one_of hw hc0₃ hc1₃)
    (by unfold blockEnd; rw [digitLen_one_of_two_le hw]; omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have y₄pw : y₄.regs pw = 2 ^ k := by
    rw [hreg₄ pw (by decide) (by decide) (by decide) (by decide),
      r₃ pw (by decide) (by decide) (by decide), r₁ pw (by decide) (by decide), hpw]
  have y₄res : y₄.regs res = ∑ e ∈ Finset.range k, liftBit i v xv e * 2 ^ e := by
    rw [hreg₄ res (by decide) (by decide) (by decide) (by decide),
      r₃ res (by decide) (by decide) (by decide), r₁ res (by decide) (by decide), hres]
  have y₄one : y₄.regs one = 1 := by
    rw [hreg₄ one (by decide) (by decide) (by decide) (by decide),
      r₃ one (by decide) (by decide) (by decide), r₁ one (by decide) (by decide), hone]
  have y₄j : y₄.regs j = k := by
    rw [hreg₄ j (by decide) (by decide) (by decide) (by decide),
      r₃ j (by decide) (by decide) (by decide), r₁ j (by decide) (by decide), hk]
  have hb₄' : y₄.regs b = liftBit i v xv k := hb₄
  have hbpw : liftBit i v xv k * 2 ^ k ≤ 2 ^ k := by
    have := Nat.mul_le_mul_right (2 ^ k) (show liftBit i v xv k ≤ 1 by omega)
    omega
  have hpk' : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  have hfb : Fits w (liftBit i v xv k * 2 ^ k) := hpow.of_le (by omega)
  have hfr : Fits w (∑ e ∈ Finset.range k, liftBit i v xv e * 2 ^ e + liftBit i v xv k * 2 ^ k) :=
    hpow.of_le (by omega)
  have hfp : Fits w (2 ^ k + 2 ^ k) := hpow.of_le (by omega)
  wram_exec [hb₄', y₄pw, y₄res, y₄one, y₄j]
  have reg : ∀ q : Fin 48, 30 ≤ q.val → q ≠ sgn → q ≠ b → q ≠ frontier → q ≠ z → q ≠ t →
      y₄.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    rw [hreg₄ q hq h₁ h₂ h₃, r₃ q hq h₃ h₄, r₁ q hq h₅]
  have hT₁ : IntSub.time (digitLen w (finExt v k).natAbs) (digitLen w (finExt xv k).natAbs) ≤
      IntSub.time L L := by unfold IntSub.time; omega
  have hT₂ : bitTime (digitLen w (finExt v k - finExt xv k).natAbs) ≤ bitTime (L + 1) := by
    unfold bitTime NatSub.time; omega
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [reg pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpv]
  · wram_simp
    rw [reg px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpx]
  · wram_simp
    rw [reg ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hii]
  · wram_simp
    rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [reg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [reg dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  · wram_simp
    rw [reg onep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), honep]
  · wram_simp [y₄one]
  · wram_simp
    rw [reg zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  · wram_simp
    rw [reg f0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hf0]
  · wram_simp
    rw [Finset.sum_range_succ]
  · wram_simp
    rw [hpk']
  · wram_simp
    have := hD₂'.lt
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem₄ f (by omega), hc0₃]
  · wram_simp
    rw [hmem₄ (f + 1) (by omega), hc1₃]
  · intro c hc
    wram_simp
    rw [hmem₄ c (by omega), em₃, hm₂ c (by omega), hmem c hc]

/-- **The lift index** (refines `TwoAdic.idx`, as the number `res2Equiv d (idx i x v)`). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the level `i` in `ii` (fitting a word), integer
vectors `v` at `pv` and `x` at `px` (`IntVecAt`) below the frontier `f` with entries of at most
`L` digits, `2^d` fitting a word, and `f + alloc d L` fitting a word, the program leaves in `res`
the number `∑ⱼ ((vⱼ - xⱼ) / 2^i mod 2) 2^j` of the lift index of `v` over `x`, within
`time d L` instructions; its scratch lies in `[f, f + alloc d L)` and the frontier is restored to
`f`. Memory below `f` and the registers `beta`, `half`, `pv`, `px`, `ii` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {dim i L f : ℕ} {v xv : Fin dim → ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hi : x.regs ii = i) (hfi : Fits w i)
    (hv : IntVecAt w x.mem (x.regs pv) v f) (hx : IntVecAt w x.mem (x.regs px) xv f)
    (hLv : ∀ j, digitLen w (v j).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hpow : Fits w (2 ^ dim)) (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w program x y (time dim L) ∧
      y.regs res = (res2Equiv dim (idx i xv v) : ℕ) ∧ y.regs frontier = f ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv ∧ y.regs px = x.regs px ∧ y.regs ii = i := by
  have hal : alloc dim L = 2 + dim * (2 * L + 5) := rfl
  have hvf := hv.1
  have hvd := hv.2.1
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hvd]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x f dim i L v xv (y₁.regs j) y₁ := by
    rw [hj₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hi], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hvd], by wram_simp [hf], by wram_simp, by wram_simp,
      by wram_simp [hf], by wram_simp; rfl, by wram_simp; rfl, by wram_simp [hf]; omega,
      by wram_simp [hf]; omega, by wram_simp [hf], by wram_simp [hf],
      fun c hc => by wram_simp [hf]⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := j) (limit := dd) (body := body)
    (Inv w x f dim i L v xv) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hw x hfi hv hx hLv hLx hpow hfit) (by omega) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hpv, hpx, hii, hbeta₂, hhalf₂, -, -, -, -, hf0, hres, -, -, -, -, -, hmem⟩ := hI₂
  wram_exec [hf0]
  refine ⟨by unfold time; omega, by wram_simp [hres, res2Equiv_idx_eq_sum], by wram_simp,
    fun c hc => by wram_simp [hmem c hc], by wram_simp [hbeta₂], by wram_simp [hhalf₂],
    by wram_simp [hpv], by wram_simp [hpx], by wram_simp [hii]⟩

/-- **The lift index on renamed registers.** `LiftIdxW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 48 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {dim i L f : ℕ} {v xv : Fin dim → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hi : x.regs (g ii) = i) (hfi : Fits w i)
    (hv : IntVecAt w x.mem (x.regs (g pv)) v f) (hx : IntVecAt w x.mem (x.regs (g px)) xv f)
    (hLv : ∀ j, digitLen w (v j).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hpow : Fits w (2 ^ dim)) (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time dim L) ∧
      y.regs (g res) = (res2Equiv dim (idx i xv v) : ℕ) ∧ y.regs (g frontier) = f ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g px) = x.regs (g px) ∧ y.regs (g ii) = i ∧
      ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hi hfi hv hx hLv hLx hpow hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end LiftIdxW

/-! ### The action on the lifts -/

namespace LiftPermW

open Algorithm Algorithm.TwoAdic

/-- Bank register: `MatVecW.pa`. -/
abbrev mPa : Fin 86 := 48
/-- Bank register: `MatVecW.pv`. -/
abbrev mPv : Fin 86 := 49
/-- Bank register: `MatVecW.beta`. -/
abbrev mBeta : Fin 86 := 50
/-- Bank register: `MatVecW.frontier`. -/
abbrev mFr : Fin 86 := 51
/-- Bank register: `MatVecW.res`. -/
abbrev mRes : Fin 86 := 52
/-- Bank register: `LiftIdxW.pv`. -/
abbrev lPv : Fin 86 := 30
/-- Bank register: `LiftIdxW.px`. -/
abbrev lPx : Fin 86 := 31
/-- Bank register: `LiftIdxW.ii`. -/
abbrev lIi : Fin 86 := 32
/-- Bank register: `LiftIdxW.beta`. -/
abbrev lBeta : Fin 86 := 33
/-- Bank register: `LiftIdxW.half`. -/
abbrev lHalf : Fin 86 := 34
/-- Bank register: `LiftIdxW.frontier`. -/
abbrev lFr : Fin 86 := 35
/-- Bank register: `LiftIdxW.res`. -/
abbrev lRes : Fin 86 := 36
/-- Bank register: `NatTestBit.pa`. -/
abbrev tPa : Fin 86 := 0
/-- Bank register: `NatTestBit.half`. -/
abbrev tHalf : Fin 86 := 1
/-- Bank register: `NatTestBit.kk`. -/
abbrev tK : Fin 86 := 2
/-- Bank register: `NatTestBit.bit`. -/
abbrev tBit : Fin 86 := 3
/-- The address of the matrix of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 86 := 62
/-- The address of the base vector `x` (`IntVecAt`; preserved). -/
abbrev px : Fin 86 := 63
/-- The level `i` (preserved). -/
abbrev ii : Fin 86 := 64
/-- The radix (preserved). -/
abbrev beta : Fin 86 := 65
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 86 := 66
/-- The frontier. -/
abbrev frontier : Fin 86 := 67
/-- The result: the address of the permutation, the initial frontier. -/
abbrev res : Fin 86 := 68
/-- The dimension `d`. -/
abbrev dd : Fin 86 := 69
/-- `2^d`. -/
abbrev p2 : Fin 86 := 70
/-- The address of the column masks. -/
abbrev msk : Fin 86 := 71
/-- The number of the shift `s`. -/
abbrev sh : Fin 86 := 72
/-- The address of the vector `g x`. -/
abbrev u : Fin 86 := 73
/-- The point index `k`. -/
abbrev kk : Fin 86 := 74
/-- The column index. -/
abbrev jj : Fin 86 := 75
/-- The row index. -/
abbrev rr : Fin 86 := 76
/-- The accumulator. -/
abbrev acc : Fin 86 := 77
/-- `2^r`. -/
abbrev pw : Fin 86 := 78
/-- Scratch. -/
abbrev t : Fin 86 := 79
/-- Address scratch. -/
abbrev a : Fin 86 := 80
/-- Constant one. -/
abbrev one : Fin 86 := 81
/-- Constant zero. -/
abbrev zero : Fin 86 := 82
/-- Constant two. -/
abbrev two : Fin 86 := 83
/-- The address of the first entry pointer of the matrix. -/
abbrev base : Fin 86 := 84
/-- The address of the first entry of the result. -/
abbrev f1 : Fin 86 := 85

/-- Double `p2`. -/
def powBody : Code .standard 86 := ram[ p2 ← p2 + p2; jj ← jj + one ]

/-- `2^d`, from `p2 = 1`. -/
def powLoop : Code .standard 86 := .loop (.lt jj dd) powBody

/-- Read `d`, compute `2^d`, reserve the permutation (`2^d + 1` cells) and the `d` masks. -/
def init : Code .standard 86 := ram[
  one ← #1; zero ← #0; two ← #2; dd ← *pg; p2 ← #1; jj ← #0; ⟪powLoop⟫;
  res ← frontier; *res ← p2; f1 ← res + one; msk ← f1 + p2; frontier ← msk + dd;
  base ← pg + two ]

/-- The shift: `g x` (`MatVecW`), then the number of its lift index over `x` (`LiftIdxW`). -/
def shiftCode : Code .standard 86 := ram[
  mPa ← pg; mPv ← px; mBeta ← beta; mFr ← frontier;
  ⟪MatVecW.program.rename (natBank (by norm_num))⟫;
  frontier ← mFr; u ← mRes;
  lPv ← u; lPx ← px; lIi ← ii; lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪LiftIdxW.program.rename (natBank (by norm_num))⟫;
  sh ← lRes ]

/-- Add the parity of the entry `(r, j)`, with weight `2^r`, to the mask of column `j`. -/
def maskInner : Code .standard 86 := ram[
  t ← rr * dd; t ← t + jj; t ← base + t; t ← *t; tPa ← t + one; tHalf ← half; tK ← zero;
  ⟪NatTestBit.program.rename (natBank (by norm_num))⟫;
  t ← tBit * pw; acc ← acc + t; pw ← pw + pw; rr ← rr + one ]

/-- The mask of column `j`. -/
def maskInnerLoop : Code .standard 86 := .loop (.lt rr dd) maskInner

/-- Compute and store the mask of column `j`. -/
def maskBody : Code .standard 86 := ram[
  acc ← #0; pw ← #1; rr ← #0; ⟪maskInnerLoop⟫; a ← msk + jj; *a ← acc; jj ← jj + one ]

/-- All masks. -/
def maskLoop : Code .standard 86 := .loop (.lt jj dd) maskBody

/-- Exclusive or with the mask of column `j` if bit `j` of `k` is set. -/
def mainInner : Code .standard 86 := ram[
  t ← kk >>> jj; t ← t &&& one; a ← msk + jj; a ← *a; t ← a * t; acc ← acc ^^^ t;
  jj ← jj + one ]

/-- The image of `k`. -/
def mainInnerLoop : Code .standard 86 := .loop (.lt jj dd) mainInner

/-- Compute and store the image of `k`. -/
def mainBody : Code .standard 86 := ram[
  acc ← sh; jj ← #0; ⟪mainInnerLoop⟫; a ← f1 + kk; *a ← acc; kk ← kk + one ]

/-- All images. -/
def mainLoop : Code .standard 86 := .loop (.lt kk p2) mainBody

/-- The permutation `perm i x g` of `Fin (2^d)`: the images `s ⊕ ⨁_{j : kⱼ = 1} cⱼ` of the shift
`s` and the column masks `cⱼ` of `g mod 2`. -/
def program : Code .standard 86 := ram[
  ⟪init⟫; ⟪shiftCode⟫; jj ← #0; ⟪maskLoop⟫; kk ← #0; ⟪mainLoop⟫ ]

/-- The invariant of `powLoop`. -/
def PowInv (D : ℕ) (m : ℕ → ℕ) (n : ℕ) (y : Data 86) : Prop :=
  y.regs dd = D ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs p2 = 2 ^ n

/-- One doubling. -/
theorem pow_step {w D : ℕ} {m : ℕ → ℕ} (hfit : Fits w (2 ^ D)) (y : Data 86)
    (hy : PowInv D m (y.regs jj) y) (hlt : y.regs jj < D) :
    ∃ z, ExecWithin w powBody y z 2 ∧ PowInv D m (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hd, hone, hm, hp⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hn] at hp hlt ⊢
  have h1 : 2 ^ (n + 1) ≤ 2 ^ D := Nat.pow_le_pow_right two_pos hlt
  have he : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hf : Fits w (2 ^ n + 2 ^ n) := hfit.of_le (by omega)
  have hf' : Fits w (n + 1) := hfit.of_le (by have := Nat.lt_two_pow_self (n := n + 1); omega)
  unfold powBody
  wram_exec [hp, hn, hone]
  exact ⟨⟨by wram_simp [hd], by wram_simp [hone], by wram_simp [hm], by wram_simp [he]⟩,
    by wram_simp⟩

/-- The mask of column `j` as a number: `∑_{e < r} (|T_{e j}| mod 2) 2^e` after `r` rows. -/
def maskPart (T : Cslib.LinearAlgebra.IntTable) (J r : ℕ) : ℕ :=
  ∑ e ∈ Finset.range r, (T.entry e J).natAbs % 2 * 2 ^ e

/-- The invariant of the mask of column `J` after `r` rows. -/
def MaskInnerInv (w : ℕ) (m : ℕ → ℕ) (D J PG2 : ℕ) (T : Cslib.LinearAlgebra.IntTable) (r : ℕ)
    (y : Data 86) : Prop :=
  y.mem = m ∧ y.regs dd = D ∧ y.regs jj = J ∧ y.regs base = PG2 ∧ y.regs half = w / 2 ∧
    y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs acc = maskPart T J r ∧ y.regs pw = 2 ^ r

/-- One row of a mask. -/
theorem maskInner_step {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {D J PG2 F : ℕ}
    {T : Cslib.LinearAlgebra.IntTable} (hJ : J < D) (hPG : PG2 + D * D ≤ F)
    (hTe : ∀ e < D, IntAt w m (m (PG2 + (e * D + J))) (T.entry e J) F)
    (hpow : Fits w (2 ^ D)) (hfit : Fits w F) (y : Data 86)
    (hy : MaskInnerInv w m D J PG2 T (y.regs rr) y) (hlt : y.regs rr < D) :
    ∃ z, ExecWithin w maskInner y z (NatTestBit.time + 11) ∧
      MaskInnerInv w m D J PG2 T (y.regs rr + 1) z ∧ z.regs rr = y.regs rr + 1 := by
  obtain ⟨hm, hd, hj, hb, hh, hz, ho, hacc, hpw⟩ := hy
  obtain ⟨e, he⟩ : ∃ e, y.regs rr = e := ⟨_, rfl⟩
  rw [he] at hacc hpw hlt ⊢
  have hidx : e * D + J < D * D := by
    have : (e + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨hs, hN, hE⟩ := hTe e hlt
  set Z := m (PG2 + (e * D + J)) with hZ
  have hE' := hE
  unfold blockEnd at hE'
  have hf1 : Fits w (e * D) := hfit.of_le (by omega)
  have hf2 : Fits w (e * D + J) := hfit.of_le (by omega)
  have hf3 : Fits w (PG2 + (e * D + J)) := hfit.of_le (by omega)
  have hf4 : Fits w (Z + 1) := hfit.of_le (by omega)
  have hpe : 2 ^ (e + 1) ≤ 2 ^ D := Nat.pow_le_pow_right two_pos hlt
  have hf5 : Fits w (e + 1) := hpow.of_le (by have := Nat.lt_two_pow_self (n := e + 1); omega)
  have hpe' : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; ring
  have hsum : maskPart T J e < 2 ^ e :=
    LiftIdxW.sum_bits_lt (fun e' => (T.entry e' J).natAbs % 2) (fun _ => Nat.mod_lt _ two_pos) e
  unfold maskInner
  wram_exec [he, hd, hj, hb, hm, ← hZ, ho, hh, hz]
  refine WP.name fun y₁ hy₁ => ?_
  have g₁ : y₁.regs tHalf = w / 2 := by subst hy₁; wram_simp
  have g₂ : Fits w (y₁.regs tK) := by subst hy₁; wram_simp
  have g₃ : Holds w y₁.mem (y₁.regs tPa) (T.entry e J).natAbs := by
    subst hy₁; wram_simp [hm]; exact hN
  have g₄ : Fits w (blockEnd w (y₁.regs tPa) (T.entry e J).natAbs) := by
    subst hy₁; wram_simp; exact hfit.of_le hE
  have g₅ : y₁.regs tK = 0 := by subst hy₁; wram_simp
  wram_call (NatTestBit.exec hw (y₁.comap (natBank (k := 11) (n := 86) (by norm_num)))
      g₁ g₂ g₃ g₄)
    renamed (natBank_injective _) with y₂ ⟨⟨hbit₂, hmem₂, -, -, -⟩, hout₂⟩
  have hbit₂' : y₂.regs tBit = (T.entry e J).natAbs % 2 := by
    have h : y₂.regs tBit = if (T.entry e J).natAbs.testBit (y₁.regs tK) then 1 else 0 := hbit₂
    rw [h, g₅, testBit_ite_eq, pow_zero, Nat.div_one]
  have k₂ : ∀ q : Fin 86, 11 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have y₂pw : y₂.regs pw = 2 ^ e := by rw [k₂ pw (by decide)]; subst hy₁; wram_simp [hpw]
  have y₂acc : y₂.regs acc = maskPart T J e := by
    rw [k₂ acc (by decide)]; subst hy₁; wram_simp [hacc]
  have y₂rr : y₂.regs rr = e := by rw [k₂ rr (by decide)]; subst hy₁; wram_simp [he]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [ho]
  have hb2 : (T.entry e J).natAbs % 2 * 2 ^ e ≤ 2 ^ e := by
    have := Nat.mul_le_mul_right (2 ^ e) (show (T.entry e J).natAbs % 2 ≤ 1 by omega)
    omega
  have hfa : Fits w ((T.entry e J).natAbs % 2 * 2 ^ e) := hpow.of_le (by omega)
  have hfb : Fits w (maskPart T J e + (T.entry e J).natAbs % 2 * 2 ^ e) := hpow.of_le (by omega)
  have hfc : Fits w (2 ^ e + 2 ^ e) := hpow.of_le (by omega)
  wram_exec [hbit₂', y₂pw, y₂acc, y₂rr, y₂one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hmem₂]
    subst hy₁
    wram_simp [hm]
  · wram_simp; rw [k₂ dd (by decide)]; subst hy₁; wram_simp [hd]
  · wram_simp; rw [k₂ jj (by decide)]; subst hy₁; wram_simp [hj]
  · wram_simp; rw [k₂ base (by decide)]; subst hy₁; wram_simp [hb]
  · wram_simp; rw [k₂ half (by decide)]; subst hy₁; wram_simp [hh]
  · wram_simp; rw [k₂ zero (by decide)]; subst hy₁; wram_simp [hz]
  · wram_simp [y₂one]
  · wram_simp
    simp only [maskPart, Finset.sum_range_succ]
  · wram_simp [hpe']

/-- The invariant of `maskLoop` after `j` columns, from the memory `m₀`. -/
def MaskInv (w : ℕ) (m₀ : ℕ → ℕ) (D PG2 M : ℕ) (T : Cslib.LinearAlgebra.IntTable) (j : ℕ)
    (y : Data 86) : Prop :=
  y.regs dd = D ∧ y.regs base = PG2 ∧ y.regs msk = M ∧ y.regs half = w / 2 ∧ y.regs zero = 0 ∧
    y.regs one = 1 ∧ (∀ j' < j, y.mem (M + j') = maskPart T j' D) ∧
    ∀ c, ¬(M ≤ c ∧ c < M + j) → y.mem c = m₀ c

/-- One mask. -/
theorem maskBody_step {w : ℕ} (hw : 2 ≤ w) {m₀ : ℕ → ℕ} {D PG2 M F : ℕ}
    {T : Cslib.LinearAlgebra.IntTable} (hPG : PG2 + D * D ≤ F) (hFM : F ≤ M)
    (hTe : ∀ e < D, ∀ J < D, IntAt w m₀ (m₀ (PG2 + (e * D + J))) (T.entry e J) F)
    (hpow : Fits w (2 ^ D)) (hfit : Fits w (M + D)) (y : Data 86)
    (hy : MaskInv w m₀ D PG2 M T (y.regs jj) y) (hlt : y.regs jj < D) :
    ∃ z, ExecWithin w maskBody y z (D * (NatTestBit.time + 13) + 8) ∧
      MaskInv w m₀ D PG2 M T (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨hd, hb, hm, hh, hz, ho, hdone, hrest⟩ := hy
  obtain ⟨J, hJ⟩ : ∃ J, y.regs jj = J := ⟨_, rfl⟩
  rw [hJ] at hdone hrest hlt ⊢
  have hlow : ∀ c < F, y.mem c = m₀ c := fun c hc => hrest c (by omega)
  have hTe' : ∀ e < D, IntAt w y.mem (y.mem (PG2 + (e * D + J))) (T.entry e J) F := by
    intro e he
    have hidx : e * D + J < D * D := by
      have : (e + 1) * D ≤ D * D := Nat.mul_le_mul_right _ he
      rw [Nat.succ_mul] at this
      omega
    rw [hlow _ (by omega)]
    exact (hTe e he J hlt).mono_mem hlow
  unfold maskBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hr₁ : y₁.regs rr = 0 := by subst hy₁; wram_simp
  have hI₁ : MaskInnerInv w y.mem D J PG2 T (y₁.regs rr) y₁ := by
    rw [hr₁]
    subst hy₁
    exact ⟨by wram_simp, by wram_simp [hd], by wram_simp [hJ], by wram_simp [hb],
      by wram_simp [hh], by wram_simp [hz], by wram_simp [ho], by wram_simp [maskPart]; rfl,
      by wram_simp; rfl⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := rr) (limit := dd)
    (body := maskInner) (MaskInnerInv w y.mem D J PG2 T) (fun y hy => hy.2.1)
    (maskInner_step hw hlt hPG hTe' hpow (hfit.of_le (by omega))) (by omega) hI₁
  rw [hr₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hm₂, hd₂, hj₂, hb₂, hh₂, hz₂, ho₂, hacc₂, -⟩ := hI₂
  have hm₂' : y₂.regs msk = M := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hm]
  have hfa : Fits w (M + J) := hfit.of_le (by omega)
  have hfj : Fits w (J + 1) := hfit.of_le (by omega)
  wram_exec [hm₂', hj₂, hacc₂, ho₂]
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun j' => maskPart T j' D) (m₀ := m₀)
    (m := y₂.mem) (d := M) (j := J) (fun j' hj' => by rw [hm₂]; exact hdone j' hj')
    (fun c hc => by rw [hm₂]; exact hrest c hc) rfl
  refine ⟨by unfold NatTestBit.time; omega, ⟨by wram_simp [hd₂], by wram_simp [hb₂],
    by wram_simp [hm₂'], by wram_simp [hh₂], by wram_simp [hz₂], by wram_simp [ho₂],
    fun j' hj' => by wram_simp; exact hc' j' hj',
    fun c hc => by wram_simp; rw [hm₂]; exact hrest c (by omega)⟩, by wram_simp⟩

/-- The image numbers: `num (s + ḡ m)` for the digits `m` of `k < 2^D`, and `0` past `2^D`. -/
def imgNum {D : ℕ} (A : Matrix (Fin D) (Fin D) ℤ) (s : Fin D → ZMod 2) (k : ℕ) : ℕ :=
  if h : k < 2 ^ D then (res2Equiv D (LiftW.affPart A s ((res2Equiv D).symm ⟨k, h⟩) D) : ℕ)
  else 0

/-- The invariant of the image of `K` after `j` columns. -/
def MainInnerInv {D : ℕ} (m : ℕ → ℕ) (M K : ℕ) (hK : K < 2 ^ D) (A : Matrix (Fin D) (Fin D) ℤ)
    (s : Fin D → ZMod 2) (j : ℕ) (y : Data 86) : Prop :=
  y.mem = m ∧ y.regs kk = K ∧ y.regs msk = M ∧ y.regs dd = D ∧ y.regs one = 1 ∧
    y.regs acc = (res2Equiv D (LiftW.affPart A s ((res2Equiv D).symm ⟨K, hK⟩) j) : ℕ)

/-- One column of an image. -/
theorem mainInner_step {w D : ℕ} {m : ℕ → ℕ} {M K : ℕ} (hK : K < 2 ^ D)
    {A : Matrix (Fin D) (Fin D) ℤ} {s : Fin D → ZMod 2}
    (hM : ∀ j (hj : j < D), m (M + j) = (res2Equiv D (LiftW.mcol A ⟨j, hj⟩) : ℕ))
    (hpow : Fits w (2 ^ D)) (hfit : Fits w (M + D)) (y : Data 86)
    (hy : MainInnerInv m M K hK A s (y.regs jj) y) (hlt : y.regs jj < D) :
    ∃ z, ExecWithin w mainInner y z 7 ∧ MainInnerInv m M K hK A s (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hm, hk, hmk, hd, ho, hacc⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hacc hlt ⊢
  have hbit : K >>> j &&& 1 = ((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val := by
    rw [LiftW.res2Equiv_symm_val, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hmask := hM j hlt
  have hstep := LiftW.res2Equiv_affPart_succ A s ((res2Equiv D).symm ⟨K, hK⟩) hlt
  have hlt1 := (res2Equiv D (LiftW.affPart A s ((res2Equiv D).symm ⟨K, hK⟩) (j + 1))).2
  have hltc := (res2Equiv D (LiftW.mcol A ⟨j, hlt⟩)).2
  have hv1 : ((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val < 2 := ZMod.val_lt _
  have hf1 : Fits w (K >>> j) :=
    hpow.of_le (by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self K (2 ^ j); omega)
  have hf2 : Fits w (((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val) := hpow.of_le (by omega)
  have hf3 : Fits w (M + j) := hfit.of_le (by omega)
  have hprod : (res2Equiv D (LiftW.mcol A ⟨j, hlt⟩) : ℕ) *
      ((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val ≤ (res2Equiv D (LiftW.mcol A ⟨j, hlt⟩) : ℕ) := by
    have := Nat.mul_le_mul_left (res2Equiv D (LiftW.mcol A ⟨j, hlt⟩) : ℕ)
      (show ((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val ≤ 1 by omega)
    omega
  have hf4 : Fits w ((res2Equiv D (LiftW.mcol A ⟨j, hlt⟩) : ℕ) *
      ((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val) := hpow.of_le (by omega)
  have hf5 : Fits w ((res2Equiv D (LiftW.affPart A s ((res2Equiv D).symm ⟨K, hK⟩) j) : ℕ) ^^^
      ((res2Equiv D (LiftW.mcol A ⟨j, hlt⟩) : ℕ) *
        ((res2Equiv D).symm ⟨K, hK⟩ ⟨j, hlt⟩).val)) := by
    rw [← hstep]; exact hpow.of_le hlt1.le
  have hf6 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold mainInner
  wram_exec [hk, hj, ho, hbit, hmk, hm, hmask, hacc]
  exact ⟨⟨by wram_simp [hm], by wram_simp [hk], by wram_simp [hmk], by wram_simp [hd],
    by wram_simp [ho], by wram_simp [hstep]⟩, by wram_simp⟩

/-- The invariant of `mainLoop` after `k` images, from the memory `m₂`. -/
def MainInv {D : ℕ} (m₂ : ℕ → ℕ) (F1 M S : ℕ) (A : Matrix (Fin D) (Fin D) ℤ)
    (s : Fin D → ZMod 2) (k : ℕ) (y : Data 86) : Prop :=
  y.regs p2 = 2 ^ D ∧ y.regs sh = S ∧ y.regs f1 = F1 ∧ y.regs msk = M ∧ y.regs dd = D ∧
    y.regs one = 1 ∧ (∀ k' < k, y.mem (F1 + k') = imgNum A s k') ∧
    ∀ c, ¬(F1 ≤ c ∧ c < F1 + k) → y.mem c = m₂ c

/-- One image. -/
theorem mainBody_step {w D : ℕ} {m₂ : ℕ → ℕ} {F1 M S : ℕ} {A : Matrix (Fin D) (Fin D) ℤ}
    {s : Fin D → ZMod 2} (hS : S = (res2Equiv D s : ℕ)) (hFM : F1 + 2 ^ D ≤ M)
    (hM : ∀ j (hj : j < D), m₂ (M + j) = (res2Equiv D (LiftW.mcol A ⟨j, hj⟩) : ℕ))
    (hpow : Fits w (2 ^ D)) (hfit : Fits w (M + D)) (y : Data 86)
    (hy : MainInv m₂ F1 M S A s (y.regs kk) y) (hlt : y.regs kk < 2 ^ D) :
    ∃ z, ExecWithin w mainBody y z (D * 9 + 7) ∧ MainInv m₂ F1 M S A s (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hp, hsh, hf1, hmk, hd, ho, hdone, hrest⟩ := hy
  obtain ⟨K, hK⟩ : ∃ K, y.regs kk = K := ⟨_, rfl⟩
  rw [hK] at hdone hrest hlt ⊢
  have hM' : ∀ j (hj : j < D), y.mem (M + j) = (res2Equiv D (LiftW.mcol A ⟨j, hj⟩) : ℕ) := by
    intro j hj
    rw [hrest _ (by omega)]
    exact hM j hj
  unfold mainBody
  wram_exec [hsh]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hI₁ : MainInnerInv y.mem M K hlt A s (y₁.regs jj) y₁ := by
    rw [hj₁]
    subst hy₁
    exact ⟨by wram_simp, by wram_simp [hK], by wram_simp [hmk], by wram_simp [hd],
      by wram_simp [ho], by wram_simp [LiftW.affPart_zero, hS]⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := dd)
    (body := mainInner) (MainInnerInv y.mem M K hlt A s) (fun y hy => hy.2.2.2.1)
    (mainInner_step hlt hM' hpow hfit) (by omega) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hm₂, hk₂, hmk₂, hd₂, ho₂, hacc₂⟩ := hI₂
  have hf1₂ : y₂.regs f1 = F1 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf1]
  have hp₂ : y₂.regs p2 = 2 ^ D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hp]
  have hsh₂ : y₂.regs sh = S := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hsh]
  have hfa : Fits w (F1 + K) := hfit.of_le (by omega)
  have hfk : Fits w (K + 1) := hpow.of_le (by omega)
  have himg : (res2Equiv D (LiftW.affPart A s ((res2Equiv D).symm ⟨K, hlt⟩) D) : ℕ) =
      imgNum A s K := by
    simp [imgNum, hlt]
  wram_exec [hf1₂, hk₂, hacc₂, ho₂, himg]
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := imgNum A s) (m₀ := m₂)
    (m := y₂.mem) (d := F1) (j := K) (fun k' hk' => by rw [hm₂]; exact hdone k' hk')
    (fun c hc => by rw [hm₂]; exact hrest c hc) rfl
  refine ⟨⟨by wram_simp [hp₂], by wram_simp [hsh₂], by wram_simp [hf1₂],
    by wram_simp [hmk₂], by wram_simp [hd₂], by wram_simp [ho₂],
    fun k' hk' => by wram_simp; exact hc' k' hk',
    fun c hc => by wram_simp; rw [hm₂]; exact hrest c (by omega)⟩, by wram_simp⟩

/-- The registers kept by the loops of the masks. -/
theorem maskLoop_preserves :
    ∀ q ∈ [pg, px, ii, beta, half, res, frontier, p2, sh, f1, msk, dd], maskLoop.Preserves q := by
  decide

/-- The registers kept by the loops of the images. -/
theorem mainLoop_preserves :
    ∀ q ∈ [pg, px, ii, beta, half, res, frontier], mainLoop.Preserves q := by
  decide

/-- The instruction bound for dimension `d` and entries of at most `L` digits. -/
def time (d L : ℕ) : ℕ :=
  (4 * d + 14) + (MatVecW.time d L L + LiftIdxW.time d (2 * L + d) + 13) + 1 +
    (d * (d * (NatTestBit.time + 13) + 8 + 2) + 2) + 1 + (2 ^ d * (d * 9 + 7 + 2) + 2)

/-- The cells used above the frontier: the permutation, the masks, the vector `g x`, and the
scratch of `LiftIdxW`. -/
def alloc (d L : ℕ) : ℕ := 1 + 2 ^ d + d + MatVecW.alloc d L L + LiftIdxW.alloc d (2 * L + d)

/-- The entries of `A v` have at most `L₁ + L₂ + d` digits. -/
theorem digitLen_mulVec_le {w : ℕ} (hw : 2 ≤ w) {d L₁ L₂ : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {v : Fin d → ℤ} (hA : ∀ i j, digitLen w (A i j).natAbs ≤ L₁)
    (hv : ∀ j, digitLen w (v j).natAbs ≤ L₂) (i : Fin d) :
    digitLen w (A.mulVec v i).natAbs ≤ L₁ + L₂ + d := by
  rw [mulVec_eq_sum_range A v (fun i j => if h : i < d ∧ j < d then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
    (fun i j => by simp)]
  refine digitLen_sum_mul_le hw (fun j hj => ?_) (fun j hj => ?_)
  · simp only [i.2, hj, and_self, dite_true]
    exact hA _ _
  · rw [finExt_of_lt v hj]
    exact hv _

set_option maxHeartbeats 4000000 in
/-- **The action on the lifts** (refines `TwoAdic.perm`). For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, the level `i` in `ii` (fitting a word), the matrix of `g ∈ GL_d(ℤ)` at `pg`
(`IntMatTableAt`) and the base vector `x` at `px` (`IntVecAt`) below the frontier `f`, with
entries of at most `L` digits, and `f + alloc d L` fitting a word, the program writes the
permutation `perm i x g` of `Fin (2^d)` at `f` (`PermAt`), leaves `f` in `res`, within
`time d L` instructions: it computes the shift `s` (the lift index of `g x` over `x`, by `MatVecW`
and `LiftIdxW`), the numbers `cⱼ` of the columns of `g mod 2` (`NatTestBit`), and each image
`s ⊕ ⨁_{kⱼ = 1} cⱼ` with exclusive or. All new cells lie in `[f, f + alloc d L)`. Memory below `f`
and the registers `beta`, `half`, `pg`, `px`, `ii` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 86) {dim i L f : ℕ} {g : GL (Fin dim) ℤ}
    {xv : Fin dim → ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hi : x.regs ii = i) (hfi : Fits w i)
    (hA : IntMatTableAt w x.mem (x.regs pg) g.1 f) (hx : IntVecAt w x.mem (x.regs px) xv f)
    (hLA : ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w program x y (time dim L) ∧ y.regs res = f ∧
      PermAt w y.mem f (perm i xv g) (y.regs frontier) ∧ y.regs frontier ≤ f + alloc dim L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pg = x.regs pg ∧ y.regs px = x.regs px ∧ y.regs ii = i := by
  have hA₀ := hA
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hA
  obtain ⟨-, hTf, hTr, -, hTe⟩ := hT
  rw [hrows, hcols] at hTf
  rw [hrows] at hTe
  rw [hcols] at hTe
  have hxf := hx.1
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  rw [hPG] at hTf hTr hTe hA₀
  have hal : alloc dim L = 1 + 2 ^ dim + dim + MatVecW.alloc dim L L +
      LiftIdxW.alloc dim (2 * L + dim) := rfl
  have hp2pos : 0 < 2 ^ dim := by positivity
  have hpow : Fits w (2 ^ dim) := hfit.of_le (by omega)
  have hfF₀ : ∀ c, c ≤ f → c < f + 1 + 2 ^ dim + dim := fun c hc => by omega
  have hnc1 : ∀ c ≤ f, ¬(f + 1 ≤ c ∧ c < f + 1 + 2 ^ dim) := fun c hc => by omega
  have hncM : ∀ c ≤ f, ¬(f + 1 + 2 ^ dim ≤ c ∧ c < f + 1 + 2 ^ dim + dim) := fun c hc => by omega
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfM : Fits w (f + 1 + 2 ^ dim) := hfit.of_le (by omega)
  have hfM' : Fits w (f + 1 + 2 ^ dim + dim) := hfit.of_le (by omega)
  have hfPG : Fits w (PG + 2) := hfit.of_le (by omega)
  have hTr' : x.mem PG = dim := by rw [hTr, hrows]
  -- `init`
  unfold program init shiftCode
  wram_exec [hTr', hPG]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hP₁ : PowInv dim x.mem (y₁.regs jj) y₁ := by
    rw [hj₁]
    subst hy₁
    exact ⟨by wram_simp [hTr'], by wram_simp, by wram_simp, by wram_simp [pow_zero]⟩
  obtain ⟨y₂, hy₂, ⟨-, -, hm₂, hp₂⟩, -⟩ := ExecWithin.loop_count (index := jj) (limit := dd)
    (body := powBody) (PowInv dim x.mem) (fun y hy => hy.1) (pow_step hpow) (by omega) hP₁
  rw [hj₁, Nat.sub_zero] at hy₂
  have y₂one : y₂.regs one = 1 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have y₂dd : y₂.regs dd = dim := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hTr']
  have y₂two : y₂.regs two = 2 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have y₂fr : y₂.regs frontier = f := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have y₂pg : y₂.regs pg = PG := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hPG]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂fr, hp₂, y₂one, y₂dd, y₂pg, y₂two]
  refine WP.name fun y₃ hy₃ => ?_
  -- `MatVecW`: the vector `g x`
  have em₃ : ∀ c < f, y₃.mem c = x.mem c := by
    intro c hc; subst hy₃; wram_simp; rw [hm₂]
  have hm₃f : y₃.mem f = 2 ^ dim := by subst hy₃; wram_simp
  have e₁ : y₃.regs mPa = PG := by subst hy₃; wram_simp
  have e₂ : y₃.regs mPv = x.regs px := by
    subst hy₃; wram_simp; rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have e₃ : y₃.regs mBeta = radix w := by
    subst hy₃; wram_simp; rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hbeta]
  have e₄ : y₃.regs mFr = f + 1 + 2 ^ dim + dim := by subst hy₃; wram_simp
  have hgx : ∀ r, digitLen w ((g.1).mulVec xv r).natAbs ≤ 2 * L + dim := fun r =>
    (digitLen_mulVec_le hw hLA hLx r).trans (by omega)
  wram_call (MatVecW.exec hw (y₃.comap (natBank (k := 62) (n := 86) (by norm_num)))
      (dim := dim) (L₁ := L) (L₂ := L) (f := f + 1 + 2 ^ dim + dim) (A := g.1) (v := xv) e₃ e₄
      (by show IntMatTableAt w y₃.mem (y₃.regs mPa) _ _; rw [e₁]
          exact (hA₀.mono_mem em₃).mono (by omega))
      (by show IntVecAt w y₃.mem (y₃.regs mPv) _ _; rw [e₂]
          exact (hx.mono_mem em₃).mono (by omega))
      hLA hLx (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hU₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₄.regs mFr = F' := ⟨_, rfl⟩
  have hres₄' : y₄.regs mRes = f + 1 + 2 ^ dim + dim := hres₄
  have hU₄' : IntVecAt w y₄.mem (f + 1 + 2 ^ dim + dim) ((g.1).mulVec xv) F₁ := by
    rw [← hF₁]; exact hU₄
  have hhi₄' : F₁ ≤ f + 1 + 2 ^ dim + dim + MatVecW.alloc dim L L := by rw [← hF₁]; exact hhi₄
  have hlo₄ : f + 1 + 2 ^ dim + dim + 1 + dim ≤ F₁ := hU₄'.1
  have hF₁hi : F₁ ≤ f + alloc dim L := by rw [hal]; omega
  have hF₁lo : f + 1 + 2 ^ dim ≤ F₁ := by omega
  have k₄ : ∀ q : Fin 86, 62 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  have y₂px : y₂.regs px = x.regs px := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have y₂ii : y₂.regs ii = i := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hi]
  have y₂beta : y₂.regs beta = radix w := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hhalf]
  have y₄px : y₄.regs px = x.regs px := by
    rw [k₄ px (by decide)]; subst hy₃; wram_simp [y₂px]
  have y₄ii : y₄.regs ii = i := by rw [k₄ ii (by decide)]; subst hy₃; wram_simp [y₂ii]
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by decide)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by decide)]; subst hy₃; wram_simp [y₂half]
  have em₄ : ∀ c < f + 1 + 2 ^ dim + dim, y₄.mem c = y₃.mem c := hmem₄
  -- `LiftIdxW`: the shift
  wram_exec [hF₁, hres₄', y₄px, y₄ii, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₁ : y₅.regs lBeta = radix w := by subst hy₅; wram_simp
  have g₂ : y₅.regs lHalf = w / 2 := by subst hy₅; wram_simp
  have g₃ : y₅.regs lFr = F₁ := by subst hy₅; wram_simp
  have g₄ : y₅.regs lIi = i := by subst hy₅; wram_simp
  have g₅ : y₅.regs lPv = f + 1 + 2 ^ dim + dim := by subst hy₅; wram_simp
  have g₆ : y₅.regs lPx = x.regs px := by subst hy₅; wram_simp
  have hx₅ : IntVecAt w y₅.mem (x.regs px) xv F₁ := by
    rw [em₅]
    exact ((hx.mono_mem fun c hc => by rw [em₄ c (by omega), em₃ c hc]).mono (by omega))
  wram_call (LiftIdxW.exec hw (y₅.comap (natBank (k := 48) (n := 86) (by norm_num)))
      (dim := dim) (i := i) (L := 2 * L + dim) (f := F₁) (v := (g.1).mulVec xv) (xv := xv)
      g₁ g₂ g₃ g₄ hfi
      (by show IntVecAt w y₅.mem (y₅.regs lPv) _ _; rw [g₅, em₅]; exact hU₄')
      (by show IntVecAt w y₅.mem (y₅.regs lPx) _ _; rw [g₆]; exact hx₅)
      hgx (fun j => (hLx j).trans (by omega)) hpow (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, -, hmem₆, -, -, -, -, -⟩, hout₆⟩
  have hres₆' : y₆.regs lRes = (res2Equiv dim (idx i xv ((g.1).mulVec xv)) : ℕ) := hres₆
  have k₆ : ∀ q : Fin 86, 48 ≤ q.val → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q (natBank_ne _ hq)
  have em₆ : ∀ c < F₁, y₆.mem c = y₅.mem c := hmem₆
  have r₆ : ∀ q : Fin 86, 62 ≤ q.val → q ≠ frontier → q ≠ u → y₆.regs q = y₃.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ lPv := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lPv.val < 62) hq)
    have n₂ : q ≠ lPx := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lPx.val < 62) hq)
    have n₃ : q ≠ lIi := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lIi.val < 62) hq)
    have n₄ : q ≠ lBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lBeta.val < 62) hq)
    have n₅ : q ≠ lHalf := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lHalf.val < 62) hq)
    have n₆ : q ≠ lFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lFr.val < 62) hq)
    rw [k₆ q (by omega)]
    subst hy₅
    wram_simp
    exact k₄ q hq
  have y₃dd : y₃.regs dd = dim := by subst hy₃; wram_simp [y₂dd]
  have y₃base : y₃.regs base = PG + 2 := by subst hy₃; wram_simp
  have y₃msk : y₃.regs msk = f + 1 + 2 ^ dim := by subst hy₃; wram_simp
  have y₃half : y₃.regs half = w / 2 := by subst hy₃; wram_simp [y₂half]
  have y₃zero : y₃.regs zero = 0 := by
    subst hy₃; wram_simp; rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have y₃one : y₃.regs one = 1 := by subst hy₃; wram_simp [y₂one]
  have y₃p2 : y₃.regs p2 = 2 ^ dim := by subst hy₃; wram_simp [hp₂]
  have y₃f1 : y₃.regs f1 = f + 1 := by subst hy₃; wram_simp
  have y₃res : y₃.regs res = f := by subst hy₃; wram_simp
  have y₃beta : y₃.regs beta = radix w := by subst hy₃; wram_simp [y₂beta]
  have y₃pg : y₃.regs pg = PG := by subst hy₃; wram_simp [y₂pg]
  have y₃px : y₃.regs px = x.regs px := by subst hy₃; wram_simp [y₂px]
  have y₃ii : y₃.regs ii = i := by subst hy₃; wram_simp [y₂ii]
  have y₆fr : y₆.regs frontier = F₁ := by
    rw [k₆ frontier (by decide)]; subst hy₅; wram_simp
  have hres₆'' : y₆.regs lRes = (res2Equiv dim (shift i xv g) : ℕ) := hres₆'
  -- the masks
  wram_exec [hres₆'']
  refine WP.name fun y₇ hy₇ => ?_
  have hj₇ : y₇.regs jj = 0 := by subst hy₇; wram_simp
  have hF₀F₁ : f + 1 + 2 ^ dim + dim ≤ F₁ :=
    le_trans (Nat.le_add_right _ (1 + dim)) (by rw [← Nat.add_assoc]; exact hlo₄)
  have hm₀c : ∀ c < f, y₇.mem c = x.mem c := by
    intro c hc
    have h₁ := hfF₀ c hc.le
    have h₂ := lt_of_lt_of_le h₁ hF₀F₁
    subst hy₇
    wram_simp
    rw [em₆ c h₂, em₅, em₄ c h₁, em₃ c hc]
  have hm₀f : y₇.mem f = 2 ^ dim := by
    have h₁ := hfF₀ f le_rfl
    have h₂ := lt_of_lt_of_le h₁ hF₀F₁
    subst hy₇; wram_simp; rw [em₆ f h₂, em₅, em₄ f h₁, hm₃f]
  have hTe₇ : ∀ e < dim, ∀ J < dim,
      IntAt w y₇.mem (y₇.mem (PG + 2 + (e * dim + J))) (T.entry e J) f := by
    intro e he J hJ
    have hidx : e * dim + J < dim * dim := by
      have : (e + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ he
      rw [Nat.succ_mul] at this
      omega
    rw [hm₀c _ (by omega)]
    exact (hTe e he J hJ).mono_mem hm₀c
  have hI₇ : MaskInv w y₇.mem dim (PG + 2) (f + 1 + 2 ^ dim) T (y₇.regs jj) y₇ := by
    rw [hj₇]
    subst hy₇
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero j'),
      fun c _ => rfl⟩
    · wram_simp; rw [r₆ dd (by decide) (by decide) (by decide), y₃dd]
    · wram_simp; rw [r₆ base (by decide) (by decide) (by decide), y₃base]
    · wram_simp; rw [r₆ msk (by decide) (by decide) (by decide), y₃msk]
    · wram_simp; rw [r₆ half (by decide) (by decide) (by decide), y₃half]
    · wram_simp; rw [r₆ zero (by decide) (by decide) (by decide), y₃zero]
    · wram_simp; rw [r₆ one (by decide) (by decide) (by decide), y₃one]
  obtain ⟨y₈, hy₈, hI₈, -⟩ := ExecWithin.loop_count (index := jj) (limit := dd)
    (body := maskBody) (MaskInv w y₇.mem dim (PG + 2) (f + 1 + 2 ^ dim) T)
    (fun y hy => hy.1) (maskBody_step hw hTf (by omega) hTe₇ hpow (hfit.of_le (by omega)))
    (by omega) hI₇
  rw [hj₇, Nat.sub_zero] at hy₈
  refine WP.of_execWithin hy₈ ?_
  obtain ⟨-, -, -, -, -, ho₈, hmask₈, hrest₈⟩ := hI₈
  have y₈kk_pre : ∀ q : Fin 86, maskLoop.Preserves q → y₈.regs q = y₇.regs q :=
    fun q hq => hy₈.regs_eq hq
  have y₇reg : ∀ q : Fin 86, 62 ≤ q.val → q ≠ frontier → q ≠ u → q ≠ sh → q ≠ jj →
      y₇.regs q = y₃.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    subst hy₇
    wram_simp
    exact r₆ q hq h₁ h₂
  have y₈p2 : y₈.regs p2 = 2 ^ dim := by
    rw [y₈kk_pre p2 (maskLoop_preserves p2 (by simp)), y₇reg p2 (by decide) (by decide) (by decide) (by decide)
      (by decide), y₃p2]
  have y₈sh : y₈.regs sh = (res2Equiv dim (shift i xv g) : ℕ) := by
    rw [y₈kk_pre sh (maskLoop_preserves sh (by simp))]; subst hy₇; wram_simp
  have y₈f1 : y₈.regs f1 = f + 1 := by
    rw [y₈kk_pre f1 (maskLoop_preserves f1 (by simp)), y₇reg f1 (by decide) (by decide) (by decide) (by decide)
      (by decide), y₃f1]
  have y₈msk : y₈.regs msk = f + 1 + 2 ^ dim := by
    rw [y₈kk_pre msk (maskLoop_preserves msk (by simp)), y₇reg msk (by decide) (by decide) (by decide) (by decide)
      (by decide), y₃msk]
  have y₈dd : y₈.regs dd = dim := by
    rw [y₈kk_pre dd (maskLoop_preserves dd (by simp)), y₇reg dd (by decide) (by decide) (by decide) (by decide)
      (by decide), y₃dd]
  have hmaskv : ∀ j (hj : j < dim),
      y₈.mem (f + 1 + 2 ^ dim + j) = (res2Equiv dim (LiftW.mcol g.1 ⟨j, hj⟩) : ℕ) := by
    intro j hj
    rw [hmask₈ j hj, LiftW.res2Equiv_mcol, maskPart,
      ← Fin.sum_univ_eq_sum_range (fun e => (T.entry e j).natAbs % 2 * 2 ^ e) dim]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e := hent r ⟨j, hj⟩
    simp only at e
    rw [e]
  -- the images
  wram_exec
  refine WP.name fun y₉ hy₉ => ?_
  have hk₉ : y₉.regs kk = 0 := by subst hy₉; wram_simp
  have hI₉ : MainInv y₉.mem (f + 1) (f + 1 + 2 ^ dim) (res2Equiv dim (shift i xv g) : ℕ) g.1
      (shift i xv g) (y₉.regs kk) y₉ := by
    rw [hk₉]
    subst hy₉
    exact ⟨by wram_simp [y₈p2], by wram_simp [y₈sh], by wram_simp [y₈f1], by wram_simp [y₈msk],
      by wram_simp [y₈dd], by wram_simp [ho₈], fun k' hk' => absurd hk' (Nat.not_lt_zero k'),
      fun c _ => rfl⟩
  obtain ⟨y₁₀, hy₁₀, hI₁₀, -⟩ := ExecWithin.loop_count (index := kk) (limit := p2)
    (body := mainBody) (MainInv y₉.mem (f + 1) (f + 1 + 2 ^ dim)
      (res2Equiv dim (shift i xv g) : ℕ) g.1 (shift i xv g))
    (fun y hy => hy.1) (mainBody_step rfl le_rfl (fun j hj => by
      rw [show y₉.mem = y₈.mem by subst hy₉; rfl]; exact hmaskv j hj) hpow
      (hfit.of_le (by omega))) (by omega) hI₉
  rw [hk₉, Nat.sub_zero] at hy₁₀
  refine WP.of_execWithin hy₁₀ ?_
  obtain ⟨-, -, -, -, -, -, himg, hrest₁₀⟩ := hI₁₀
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have y₁₀reg : ∀ q : Fin 86, mainLoop.Preserves q → y₁₀.regs q = y₉.regs q :=
    fun q hq => hy₁₀.regs_eq hq
  have y₉reg : ∀ q : Fin 86, q ≠ kk → y₉.regs q = y₈.regs q := by
    intro q hq; subst hy₉; wram_simp
  have hfin : ∀ q : Fin 86, 62 ≤ q.val → q ≠ frontier → q ≠ u → q ≠ sh → q ≠ jj → q ≠ kk →
      q ≠ acc → q ≠ pw → q ≠ rr → q ≠ t → q ≠ a → mainLoop.Preserves q → maskLoop.Preserves q →
      y₁₀.regs q = y₃.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ hp₁ hp₂
    rw [y₁₀reg q hp₁, y₉reg q h₅, y₈kk_pre q hp₂, y₇reg q hq h₁ h₂ h₃ h₄]
  have hfr₁₀ : y₁₀.regs frontier = F₁ := by
    rw [y₁₀reg frontier (mainLoop_preserves frontier (by simp)), y₉reg frontier (by decide),
      y₈kk_pre frontier (maskLoop_preserves frontier (by simp))]
    subst hy₇; wram_simp [y₆fr]
  refine ⟨?_, ?_, ⟨?_, ?_, fun k => ?_⟩, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time NatTestBit.time
    clear * -
    omega
  · rw [hfin res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (mainLoop_preserves res (by simp))
      (maskLoop_preserves res (by simp)), y₃res]
  · rw [hfr₁₀]; exact hF₁lo
  · rw [hrest₁₀ f (hnc1 f le_rfl), em₉, hrest₈ f (hncM f le_rfl), hm₀f]
  · rw [himg k k.2, LiftW.perm_val]
    simp [imgNum, k.2]
  · rw [hfr₁₀]; exact hF₁hi
  · rw [hrest₁₀ c (hnc1 c hc.le), em₉, hrest₈ c (hncM c hc.le), hm₀c c hc]
  · rw [hfin beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (mainLoop_preserves beta (by simp))
      (maskLoop_preserves beta (by simp)),
      y₃beta]
  · rw [hfin half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (mainLoop_preserves half (by simp))
      (maskLoop_preserves half (by simp)),
      y₃half]
  · rw [hfin pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (mainLoop_preserves pg (by simp))
      (maskLoop_preserves pg (by simp)),
      y₃pg, hPG]
  · rw [hfin px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (mainLoop_preserves px (by simp))
      (maskLoop_preserves px (by simp)),
      y₃px]
  · rw [hfin ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (mainLoop_preserves ii (by simp))
      (maskLoop_preserves ii (by simp)),
      y₃ii]

/-- **The action on the lifts on renamed registers.** `LiftPermW.exec` for the program run on
the registers chosen by an injective `gr`; the registers outside the image of `gr` keep their
contents. -/
theorem exec_rename {r w : ℕ} (gr : Fin 86 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim i L f : ℕ} {g : GL (Fin dim) ℤ} {xv : Fin dim → ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hi : x.regs (gr ii) = i) (hfi : Fits w i)
    (hA : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f)
    (hLA : ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L) ∧ y.regs (gr res) = f ∧
      PermAt w y.mem f (perm i xv g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc dim L ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr px) = x.regs (gr px) ∧
      y.regs (gr ii) = i ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec hw (x.comap gr) hbeta hhalf hf hi hfi hA hx hLA hLx hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end LiftPermW


/-! ### Sums of permutations -/

namespace SumPermW

/-- The address of `σ` (preserved). -/
abbrev pa : Fin 14 := 0
/-- The address of `τ` (preserved). -/
abbrev pb : Fin 14 := 1
/-- The frontier. -/
abbrev frontier : Fin 14 := 2
/-- The result: the address of the sum, the initial frontier. -/
abbrev res : Fin 14 := 3
/-- The degree `N₁` of `σ`. -/
abbrev n1 : Fin 14 := 4
/-- The degree `N₂` of `τ`. -/
abbrev n2 : Fin 14 := 5
/-- Loop index. -/
abbrev i : Fin 14 := 6
/-- The address of the first entry of `σ`. -/
abbrev sa : Fin 14 := 7
/-- The address of the first entry of `τ`. -/
abbrev sb : Fin 14 := 8
/-- The address of the first entry of the result. -/
abbrev dst : Fin 14 := 9
/-- The address of the entry `N₁` of the result. -/
abbrev dst2 : Fin 14 := 10
/-- Address scratch. -/
abbrev addr : Fin 14 := 11
/-- Value scratch. -/
abbrev t : Fin 14 := 12
/-- Constant one. -/
abbrev one : Fin 14 := 13

/-- Copy the entry `i` of `σ`. -/
def body1 : Code .standard 14 := ram[
  addr ← sa + i; t ← *addr; addr ← dst + i; *addr ← t; i ← i + one ]

/-- The first block. -/
def loop1 : Code .standard 14 := .loop (.lt i n1) body1

/-- Write `N₁ + τ i` at the entry `N₁ + i`. -/
def body2 : Code .standard 14 := ram[
  addr ← sb + i; t ← *addr; t ← t + n1; addr ← dst2 + i; *addr ← t; i ← i + one ]

/-- The second block. -/
def loop2 : Code .standard 14 := .loop (.lt i n2) body2

/-- Write `N₁ + N₂` at the frontier, then both blocks, and advance the frontier. -/
def program : Code .standard 14 := ram[
  one ← #1; res ← frontier; n1 ← *pa; n2 ← *pb; t ← n1 + n2; *res ← t; sa ← pa + one;
  sb ← pb + one; dst ← res + one; dst2 ← dst + n1; i ← #0; ⟪loop1⟫; i ← #0; ⟪loop2⟫;
  frontier ← dst2 + n2 ]

/-- The instruction bound for degrees `N₁` and `N₂`. -/
def time (N₁ N₂ : ℕ) : ℕ := 7 * N₁ + 8 * N₂ + 17

/-- The cells allocated at the frontier. -/
def alloc (N₁ N₂ : ℕ) : ℕ := N₁ + N₂ + 1

/-- The invariant of the first block after `j` entries. -/
def Inv1 (pA f N₁ N₂ : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 14) : Prop :=
  y.regs sa = pA + 1 ∧ y.regs dst = f + 1 ∧ y.regs n1 = N₁ ∧ y.regs one = 1 ∧
    (∀ k < j, y.mem (f + 1 + k) = m₀ (pA + 1 + k)) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m₀ f (N₁ + N₂) a

/-- One entry of the first block. -/
theorem body1_step {w pA f N₁ N₂ : ℕ} {m₀ : ℕ → ℕ} (hA : pA + 1 + N₁ ≤ f)
    (hfit : Fits w (f + (N₁ + N₂ + 1))) (y : Data 14) (hy : Inv1 pA f N₁ N₂ m₀ (y.regs i) y)
    (hlt : y.regs i < N₁) :
    ∃ z, ExecWithin w body1 y z 5 ∧ Inv1 pA f N₁ N₂ m₀ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hsa, hdst, hn1, hone, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hread : y.mem (pA + 1 + j) = m₀ (pA + 1 + j) := by
    rw [hrest _ (by omega), Function.update_of_ne (by omega)]
  have h1 : Fits w (pA + 1 + j) := hfit.of_le (by omega)
  have h2 : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have h3 : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => m₀ (pA + 1 + k)) hdone hrest rfl
  unfold body1
  wram_exec [hsa, hj, hread, hdst, hone]
  exact ⟨⟨by wram_simp [hsa], by wram_simp [hdst], by wram_simp [hn1], by wram_simp [hone],
    hc', hr'⟩, by wram_simp⟩

/-- The invariant of the second block after `j` entries. -/
def Inv2 (pB f N₁ N₂ : ℕ) (m₀ m₁ : ℕ → ℕ) (j : ℕ) (y : Data 14) : Prop :=
  y.regs sb = pB + 1 ∧ y.regs dst2 = f + 1 + N₁ ∧ y.regs n1 = N₁ ∧ y.regs n2 = N₂ ∧
    y.regs one = 1 ∧
    (∀ k < j, y.mem (f + 1 + N₁ + k) = m₀ (pB + 1 + k) + N₁) ∧
    ∀ a, ¬(f + 1 + N₁ ≤ a ∧ a < f + 1 + N₁ + j) → y.mem a = m₁ a

/-- One entry of the second block. -/
theorem body2_step {w pB f N₁ N₂ : ℕ} {m₀ m₁ : ℕ → ℕ} (hB : pB + 1 + N₂ ≤ f)
    (hm₁ : ∀ a < f, m₁ a = m₀ a) (hτ : ∀ k < N₂, m₀ (pB + 1 + k) < N₂)
    (hfit : Fits w (f + (N₁ + N₂ + 1))) (y : Data 14)
    (hy : Inv2 pB f N₁ N₂ m₀ m₁ (y.regs i) y) (hlt : y.regs i < N₂) :
    ∃ z, ExecWithin w body2 y z 6 ∧ Inv2 pB f N₁ N₂ m₀ m₁ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hsb, hdst, hn1, hn2, hone, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hread : y.mem (pB + 1 + j) = m₀ (pB + 1 + j) := by
    rw [hrest _ (by omega), hm₁ _ (by omega)]
  have hτj := hτ j hlt
  have h1 : Fits w (pB + 1 + j) := hfit.of_le (by omega)
  have h2 : Fits w (f + 1 + N₁ + j) := hfit.of_le (by omega)
  have h3 : Fits w (j + 1) := hfit.of_le (by omega)
  have h4 : Fits w (m₀ (pB + 1 + j) + N₁) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => m₀ (pB + 1 + k) + N₁) (m₀ := m₁)
    (d := f + 1 + N₁) hdone hrest rfl
  unfold body2
  wram_exec [hsb, hj, hread, hn1, hdst, hone]
  exact ⟨⟨by wram_simp [hsb], by wram_simp [hdst], by wram_simp [hn1], by wram_simp [hn2],
    by wram_simp [hone], hc', hr'⟩, by wram_simp⟩

/-- **Sum of permutations** (refines `Algorithm.sumPerm`). With `σ` of degree `N₁` at `pa` and
`τ` of degree `N₂` at `pb` below the frontier `f`, and `f + N₁ + N₂ + 1` fitting a word, the program
writes the permutation `sumPerm σ τ` of `Fin (N₁ + N₂)` (`σ` on the first block, `τ` shifted by
`N₁` on the second) at `f`, leaves `f` in `res` and advances the frontier to
`f + N₁ + N₂ + 1`, within `7 N₁ + 8 N₂ + 17` instructions. Memory below `f` and the registers
`pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 14) {N₁ N₂ : ℕ} {σ : Equiv.Perm (Fin N₁)}
    {τ : Equiv.Perm (Fin N₂)} {f : ℕ} (hf : x.regs frontier = f)
    (hpa : PermAt w x.mem (x.regs pa) σ f) (hpb : PermAt w x.mem (x.regs pb) τ f)
    (hfit : Fits w (f + alloc N₁ N₂)) :
    ∃ y, ExecWithin w program x y (time N₁ N₂) ∧ y.regs res = f ∧
      PermAt w y.mem f (Algorithm.sumPerm σ τ) (y.regs frontier) ∧
      y.regs frontier = f + alloc N₁ N₂ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  have hal : alloc N₁ N₂ = N₁ + N₂ + 1 := rfl
  rw [hal] at hfit ⊢
  have hAf := hpa.1
  have hBf := hpb.1
  have hAn := hpa.2.1
  have hBn := hpb.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + N₁) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + N₁ + N₂) := hfit.of_le (by omega)
  have hf4 : Fits w (N₁ + N₂) := hfit.of_le (by omega)
  have hfa : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfb : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hpB, hAn, hBn]
  refine WP.name fun y₁ hy₁ => ?_
  have hi₁ : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv1 pA f N₁ N₂ x.mem (y₁.regs i) y₁ := by
    rw [hi₁]
    subst hy₁
    exact ⟨by wram_simp [hpA], by wram_simp [hf], by wram_simp [hAn], by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => by subst hf; rfl⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, -, hdone₂, hrest₂⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := n1) (body := body1) (Inv1 pA f N₁ N₂ x.mem) (fun y hy => hy.2.2.1)
    (body1_step hAf hfit) (by omega) hI₁
  rw [hi₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have y₂sb : y₂.regs sb = pB + 1 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpB]
  have y₂dst : y₂.regs dst = f + 1 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have y₂n1 : y₂.regs n1 = N₁ := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hAn]
  have y₂n2 : y₂.regs n2 = N₂ := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hBn]
  have y₂one : y₂.regs one = 1 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have y₂dst2 : y₂.regs dst2 = f + 1 + N₁ := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf, hAn]
  have hm₁ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hrest₂ a (by omega), Function.update_of_ne (by omega)]
  have hτ : ∀ k < N₂, x.mem (pB + 1 + k) < N₂ := fun k hk => hpb.apply_lt hk
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hi₃ : y₃.regs i = 0 := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hI₃ : Inv2 pB f N₁ N₂ x.mem y₃.mem (y₃.regs i) y₃ := by
    rw [hi₃]
    subst hy₃
    exact ⟨by wram_simp [y₂sb], by wram_simp [y₂dst2], by wram_simp [y₂n1], by wram_simp [y₂n2],
      by wram_simp [y₂one], fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨y₄, hy₄, ⟨-, -, -, -, -, hdone₄, hrest₄⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := n2) (body := body2) (Inv2 pB f N₁ N₂ x.mem y₃.mem) (fun y hy => hy.2.2.2.1)
    (body2_step hBf (fun a ha => by rw [em₃]; exact hm₁ a ha) hτ hfit) (by omega) hI₃
  rw [hi₃, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  have y₄dst2 : y₄.regs dst2 = f + 1 + N₁ := by
    rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [y₂dst2]
  have y₄n2 : y₄.regs n2 = N₂ := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [y₂n2]
  wram_exec [y₄dst2, y₄n2]
  refine ⟨by unfold time; omega, ?_, ⟨by wram_simp; omega, ?_, fun k => ?_⟩, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_⟩
  · wram_simp; rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp
    rw [hrest₄ f (by omega), em₃, hrest₂ f (by omega), Function.update_self]
  · wram_simp
    rw [LiftW.sumPerm_val σ τ k k.2]
    split_ifs with hk
    · rw [hrest₄ _ (by omega), em₃, hdone₂ k hk]
      exact hpa.2.2 ⟨k, hk⟩
    · have e : f + 1 + (k : ℕ) = f + 1 + N₁ + ((k : ℕ) - N₁) := by omega
      rw [e, hdone₄ _ (by have := k.2; omega), Nat.add_comm]
      have := hpb.2.2 ⟨(k : ℕ) - N₁, by have := k.2; omega⟩
      simp only at this
      rw [this]
  · wram_simp
    rw [hrest₄ a (by omega), em₃, hm₁ a ha]
  · wram_simp; rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpA]
  · wram_simp; rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpB]

/-- **Sum of permutations on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (x : Data r) {N₁ N₂ : ℕ}
    {σ : Equiv.Perm (Fin N₁)} {τ : Equiv.Perm (Fin N₂)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpa : PermAt w x.mem (x.regs (g pa)) σ f) (hpb : PermAt w x.mem (x.regs (g pb)) τ f)
    (hfit : Fits w (f + alloc N₁ N₂)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N₁ N₂) ∧ y.regs (g res) = f ∧
      PermAt w y.mem f (Algorithm.sumPerm σ τ) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N₁ N₂ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SumPermW


/-! ### The combined action -/

namespace CombW

open Algorithm Algorithm.TwoAdic

/-- Bank register: `PermOf3W.pt`. -/
abbrev oPt : Fin 95 := 0
/-- Bank register: `PermOf3W.beta`. -/
abbrev oBeta : Fin 95 := 1
/-- Bank register: `PermOf3W.frontier`. -/
abbrev oFr : Fin 95 := 2
/-- Bank register: `PermOf3W.res`. -/
abbrev oRes : Fin 95 := 3
/-- Bank register: `LiftPermW.pg`. -/
abbrev lPg : Fin 95 := 62
/-- Bank register: `LiftPermW.px`. -/
abbrev lPx : Fin 95 := 63
/-- Bank register: `LiftPermW.ii`. -/
abbrev lIi : Fin 95 := 64
/-- Bank register: `LiftPermW.beta`. -/
abbrev lBeta : Fin 95 := 65
/-- Bank register: `LiftPermW.half`. -/
abbrev lHalf : Fin 95 := 66
/-- Bank register: `LiftPermW.frontier`. -/
abbrev lFr : Fin 95 := 67
/-- Bank register: `LiftPermW.res`. -/
abbrev lRes : Fin 95 := 68
/-- Bank register: `SumPermW.pa`. -/
abbrev sPa : Fin 95 := 0
/-- Bank register: `SumPermW.pb`. -/
abbrev sPb : Fin 95 := 1
/-- Bank register: `SumPermW.frontier`. -/
abbrev sFr : Fin 95 := 2
/-- Bank register: `SumPermW.res`. -/
abbrev sRes : Fin 95 := 3
/-- The address of the matrix of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 95 := 86
/-- The address of the base vector `x` (`IntVecAt`; preserved). -/
abbrev px : Fin 95 := 87
/-- The level `i` (preserved). -/
abbrev ii : Fin 95 := 88
/-- The radix (preserved). -/
abbrev beta : Fin 95 := 89
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 95 := 90
/-- The frontier. -/
abbrev frontier : Fin 95 := 91
/-- The result: the address of `comb i x g`. -/
abbrev res : Fin 95 := 92
/-- The address of `permOf3 g`. -/
abbrev p3 : Fin 95 := 93
/-- The address of `perm i x g`. -/
abbrev q2 : Fin 95 := 94

/-- `permOf3 g` (`PermOf3W`), `perm i x g` (`LiftPermW`), and their sum (`SumPermW`). -/
def program : Code .standard 95 := ram[
  oPt ← pg; oBeta ← beta; oFr ← frontier;
  ⟪PermOf3W.program.rename (natBank (by norm_num))⟫;
  frontier ← oFr; p3 ← oRes;
  lPg ← pg; lPx ← px; lIi ← ii; lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪LiftPermW.program.rename (natBank (by norm_num))⟫;
  frontier ← lFr; q2 ← lRes;
  sPa ← p3; sPb ← q2; sFr ← frontier;
  ⟪SumPermW.program.rename (natBank (by norm_num))⟫;
  frontier ← sFr; res ← sRes ]

/-- The instruction bound for dimension `d` and entries of at most `L` digits. -/
def time (d L : ℕ) : ℕ :=
  PermOf3W.time d L + LiftPermW.time d L + SumPermW.time (3 ^ d) (2 ^ d) + 18

/-- The cells allocated at the frontier. -/
def alloc (d L : ℕ) : ℕ :=
  PermOf3W.alloc d + LiftPermW.alloc d L + SumPermW.alloc (3 ^ d) (2 ^ d)

/-- **The combined permutation** (refines `TwoAdic.comb`). For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, the level `i` in `ii` (fitting a word), the matrix of `g ∈ GL_d(ℤ)` at `pg`
(`IntMatTableAt`) and the base vector `x` at `px` (`IntVecAt`) below the frontier `f`, with
entries of at most `L` digits, and `f + alloc d L` fitting a word, the program writes the
permutation `comb i x g = sumPerm (permOf3 g) (perm i x g)` of `Fin (3^d + 2^d)` and leaves its
address in `res`, within `time d L` instructions. All new cells lie in `[f, f + alloc d L)`. Memory
below `f` and the registers `beta`, `half`, `pg`, `px`, `ii` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 95) {dim i L f : ℕ} {g : GL (Fin dim) ℤ}
    {xv : Fin dim → ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hi : x.regs ii = i) (hfi : Fits w i)
    (hA : IntMatTableAt w x.mem (x.regs pg) g.1 f) (hx : IntVecAt w x.mem (x.regs px) xv f)
    (hLA : ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w program x y (time dim L) ∧ f ≤ y.regs res ∧
      PermAt w y.mem (y.regs res) (comb i xv g) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc dim L ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs px = x.regs px ∧ y.regs ii = i := by
  have hA₀ := hA
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hA
  have hal : alloc dim L = PermOf3W.alloc dim + LiftPermW.alloc dim L +
      SumPermW.alloc (3 ^ dim) (2 ^ dim) := rfl
  have h3pos : 0 < 3 ^ dim := by positivity
  have h2pos : 0 < 2 ^ dim := by positivity
  have hLT : ∀ r < dim, ∀ c < dim, digitLen w (T.entry r c).natAbs ≤ L := by
    intro r hr c hc
    have e := hent ⟨r, hr⟩ ⟨c, hc⟩
    simp only at e
    rw [e]
    exact hLA _ _
  unfold program
  wram_exec [hf, hbeta]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs oBeta = radix w := by subst hy₁; wram_simp
  have e₂ : y₁.regs oFr = f := by subst hy₁; wram_simp
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hT₁ : IntTableAt w y₁.mem (y₁.regs oPt) T f := by
    rw [em₁, show y₁.regs oPt = x.regs pg by subst hy₁; wram_simp]
    exact hT
  wram_call (PermOf3W.exec (y₁.comap (natBank (k := 32) (n := 95) (by norm_num)))
      (dim := dim) (g := g) (L := L) e₁ e₂ hT₁ hrows hcols hent hLT (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs oFr = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs oRes = f := hres₂
  have hP₂' : PermAt w y₂.mem f (permOf3 g) F₁ := by rw [← hF₁]; exact hP₂
  have hhi₂' : F₁ ≤ f + PermOf3W.alloc dim := by rw [← hF₁]; exact hhi₂
  have hlo₂ : f + 1 + 3 ^ dim ≤ F₁ := hP₂'.1
  have k₂ : ∀ q : Fin 95, 32 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have em₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂pg : y₂.regs pg = x.regs pg := by rw [k₂ pg (by decide)]; subst hy₁; wram_simp
  have y₂px : y₂.regs px = x.regs px := by rw [k₂ px (by decide)]; subst hy₁; wram_simp
  have y₂ii : y₂.regs ii = i := by rw [k₂ ii (by decide)]; subst hy₁; wram_simp [hi]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
  wram_exec [hF₁, hres₂', y₂pg, y₂px, y₂ii, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₁ : y₃.regs lBeta = radix w := by subst hy₃; wram_simp
  have g₂ : y₃.regs lHalf = w / 2 := by subst hy₃; wram_simp
  have g₃ : y₃.regs lFr = F₁ := by subst hy₃; wram_simp
  have g₄ : y₃.regs lIi = i := by subst hy₃; wram_simp
  have hA₃ : IntMatTableAt w y₃.mem (y₃.regs lPg) g.1 F₁ := by
    rw [em₃, show y₃.regs lPg = x.regs pg by subst hy₃; wram_simp]
    exact (hA₀.mono_mem em₂).mono (by omega)
  have hx₃ : IntVecAt w y₃.mem (y₃.regs lPx) xv F₁ := by
    rw [em₃, show y₃.regs lPx = x.regs px by subst hy₃; wram_simp]
    exact (hx.mono_mem em₂).mono (by omega)
  wram_call (LiftPermW.exec hw (y₃.comap (natBank (k := 86) (n := 95) (by norm_num)))
      (dim := dim) (i := i) (L := L) (f := F₁) (g := g) (xv := xv) g₁ g₂ g₃ g₄ hfi hA₃ hx₃ hLA hLx
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₄.regs lFr = F' := ⟨_, rfl⟩
  have hres₄' : y₄.regs lRes = F₁ := hres₄
  have hP₄' : PermAt w y₄.mem F₁ (perm i xv g) F₂ := by rw [← hF₂]; exact hP₄
  have hhi₄' : F₂ ≤ F₁ + LiftPermW.alloc dim L := by rw [← hF₂]; exact hhi₄
  have hlo₄ : F₁ + 1 + 2 ^ dim ≤ F₂ := hP₄'.1
  have k₄ : ∀ q : Fin 95, 86 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  have em₄ : ∀ c < F₁, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have y₄p3 : y₄.regs p3 = f := by rw [k₄ p3 (by decide)]; subst hy₃; wram_simp
  wram_exec [hF₂, hres₄', y₄p3]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have h₁ : y₅.regs sFr = F₂ := by subst hy₅; wram_simp
  have hP₅a : PermAt w y₅.mem (y₅.regs sPa) (permOf3 g) F₂ := by
    rw [em₅, show y₅.regs sPa = f by subst hy₅; wram_simp]
    exact (hP₂'.mono_mem em₄).mono (by omega)
  have hP₅b : PermAt w y₅.mem (y₅.regs sPb) (perm i xv g) F₂ := by
    rw [em₅, show y₅.regs sPb = F₁ by subst hy₅; wram_simp]
    exact hP₄'
  wram_call (SumPermW.exec (y₅.comap (natBank (k := 14) (n := 95) (by norm_num)))
      h₁ hP₅a hP₅b (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hP₆, hfr₆, hmem₆, -, -⟩, hout₆⟩
  have hres₆' : y₆.regs sRes = F₂ := hres₆
  have hfr₆' : y₆.regs sFr = F₂ + SumPermW.alloc (3 ^ dim) (2 ^ dim) := hfr₆
  have hP₆' : PermAt w y₆.mem F₂ (sumPerm (permOf3 g) (perm i xv g))
      (F₂ + SumPermW.alloc (3 ^ dim) (2 ^ dim)) := by rw [← hfr₆']; exact hP₆
  have k₆ : ∀ q : Fin 95, 14 ≤ q.val → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q (natBank_ne _ hq)
  have reg : ∀ q : Fin 95, 86 ≤ q.val → q ≠ frontier → q ≠ p3 → q ≠ q2 →
      y₆.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ sPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sPa.val < 86) hq)
    have n₂ : q ≠ sPb := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sPb.val < 86) hq)
    have n₃ : q ≠ sFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : sFr.val < 86) hq)
    have n₄ : q ≠ lPg := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lPg.val < 86) hq)
    have n₅ : q ≠ lPx := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lPx.val < 86) hq)
    have n₆ : q ≠ lIi := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lIi.val < 86) hq)
    have n₇ : q ≠ lBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lBeta.val < 86) hq)
    have n₈ : q ≠ lHalf := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lHalf.val < 86) hq)
    have n₉ : q ≠ lFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lFr.val < 86) hq)
    have n₁₀ : q ≠ oPt := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oPt.val < 86) hq)
    have n₁₁ : q ≠ oBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oBeta.val < 86) hq)
    have n₁₂ : q ≠ oFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oFr.val < 86) hq)
    rw [k₆ q (by omega)]
    subst hy₅
    wram_simp
    rw [k₄ q hq]
    subst hy₃
    wram_simp
    rw [k₂ q (by omega)]
    subst hy₁
    wram_simp
  wram_exec [hfr₆', hres₆']
  refine ⟨by unfold time; omega, by wram_simp; omega, by wram_simp; exact hP₆', by wram_simp; omega,
    fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmem₆ c (by omega), em₅, em₄ c (by omega), em₂ c hc]
  · wram_simp
    rw [reg beta (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [reg half (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [reg pg (by decide) (by decide) (by decide) (by decide)]
  · wram_simp
    rw [reg px (by decide) (by decide) (by decide) (by decide)]
  · wram_simp
    rw [reg ii (by decide) (by decide) (by decide) (by decide), hi]

/-- **The combined permutation on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 95 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim i L f : ℕ} {g : GL (Fin dim) ℤ} {xv : Fin dim → ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hi : x.regs (gr ii) = i) (hfi : Fits w i)
    (hA : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f)
    (hLA : ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L) ∧ f ≤ y.regs (gr res) ∧
      PermAt w y.mem (y.regs (gr res)) (comb i xv g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc dim L ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr px) = x.regs (gr px) ∧
      y.regs (gr ii) = i ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec hw (x.comap gr) hbeta hhalf hf hi hfi hA hx hLA hLx hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end CombW


/-! ### Group elements and lists of them -/

namespace TupleTransporterW

/-- A list of elements of `GL_d(ℤ)` at `q`, by their matrices: the cell `q` holds the length and
the cell `q + 1 + k` a pointer to the integer matrix of `l[k]` (`IntMatTableAt`), all below `f`.
(The same body as `GLListAt` of `WordRAM/Groups/Cosets.lean`, kept in this namespace so that the
two modules can be imported together.) -/
def GLListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {d : ℕ} (l : List (GL (Fin d) ℤ)) (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), IntMatTableAt w m (m (q + 1 + k)) (l[k]).1 f

/-- An element `g ∈ GL_d(ℤ)` with its inverse at `p`: the cells `p` and `p + 1` hold pointers to
the integer matrices of `g` and of `g⁻¹` (`IntMatTableAt`), all below `f`. Both matrices are data
of the unit; this is the representation intended for the representative `a` of a lifting step
(`TwoAdic.search` reads `a⁻¹ y`) and for generators whose programs contain `inv` instructions. -/
def GLPairAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d : ℕ} (g : GL (Fin d) ℤ) (f : ℕ) : Prop :=
  p + 1 < f ∧ IntMatTableAt w m (m p) g.1 f ∧ IntMatTableAt w m (m (p + 1)) g⁻¹.1 f

section GLFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {d : ℕ}

/-- **Frame.** A list of elements below `f` stays valid when memory below `f` is unchanged. -/
theorem GLListAt.mono_mem {H : List (GL (Fin d) ℤ)} (h : GLListAt w m p H f)
    (hm : ∀ a < f, m' a = m a) : GLListAt w m' p H f := by
  obtain ⟨hp, hlen, hH⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hlen], fun k hk => ?_⟩
  rw [hm (p + 1 + k) (by omega)]
  exact (hH k hk).mono_mem hm

/-- Raising the bound keeps a list of elements valid. -/
theorem GLListAt.mono {H : List (GL (Fin d) ℤ)} (h : GLListAt w m p H f) {f' : ℕ}
    (hf : f ≤ f') : GLListAt w m p H f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **Frame.** An element with its inverse below `f` stays valid when memory below `f` is
unchanged. -/
theorem GLPairAt.mono_mem {g : GL (Fin d) ℤ} (h : GLPairAt w m p g f)
    (hm : ∀ a < f, m' a = m a) : GLPairAt w m' p g f := by
  obtain ⟨hp, h1, h2⟩ := h
  refine ⟨hp, ?_, ?_⟩
  · rw [hm p (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 1) hp]; exact h2.mono_mem hm

/-- Raising the bound keeps an element with its inverse valid. -/
theorem GLPairAt.mono {g : GL (Fin d) ℤ} (h : GLPairAt w m p g f) {f' : ℕ} (hf : f ≤ f') :
    GLPairAt w m p g f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.mono hf⟩

end GLFrame

end TupleTransporterW

/-! ### The combined generators -/

namespace CombListW

open Algorithm Algorithm.TwoAdic

/-- Bank register: `CombW.pg`. -/
abbrev cPg : Fin 108 := 86
/-- Bank register: `CombW.px`. -/
abbrev cPx : Fin 108 := 87
/-- Bank register: `CombW.ii`. -/
abbrev cIi : Fin 108 := 88
/-- Bank register: `CombW.beta`. -/
abbrev cBeta : Fin 108 := 89
/-- Bank register: `CombW.half`. -/
abbrev cHalf : Fin 108 := 90
/-- Bank register: `CombW.frontier`. -/
abbrev cFr : Fin 108 := 91
/-- Bank register: `CombW.res`. -/
abbrev cRes : Fin 108 := 92
/-- The address of the generators `H` (`TupleTransporterW.GLListAt`; preserved). -/
abbrev ph : Fin 108 := 95
/-- The address of the base vector `x` (`IntVecAt`; preserved). -/
abbrev px : Fin 108 := 96
/-- The level `i` (preserved). -/
abbrev ii : Fin 108 := 97
/-- The radix (preserved). -/
abbrev beta : Fin 108 := 98
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 108 := 99
/-- The frontier. -/
abbrev frontier : Fin 108 := 100
/-- The result: the address of the list of combined permutations, the initial frontier. -/
abbrev res : Fin 108 := 101
/-- The number of generators. -/
abbrev n : Fin 108 := 102
/-- Loop index. -/
abbrev k : Fin 108 := 103
/-- Scratch. -/
abbrev t : Fin 108 := 104
/-- Address scratch. -/
abbrev a : Fin 108 := 105
/-- Constant one. -/
abbrev one : Fin 108 := 106
/-- The address of the first pointer of the result. -/
abbrev out1 : Fin 108 := 107

/-- The combined permutation of the generator `k` (`CombW`), and its pointer. -/
def body : Code .standard 108 := ram[
  t ← ph + one; t ← t + k; t ← *t;
  cPg ← t; cPx ← px; cIi ← ii; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪CombW.program.rename (natBank (by norm_num))⟫;
  frontier ← cFr; t ← cRes; a ← out1 + k; *a ← t; k ← k + one ]

/-- All generators. -/
def loop : Code .standard 108 := .loop (.lt k n) body

/-- Reserve the list at the frontier and fill it. -/
def program : Code .standard 108 := ram[
  one ← #1; n ← *ph; res ← frontier; *res ← n; out1 ← res + one; frontier ← out1 + n; k ← #0;
  ⟪loop⟫ ]

/-- The instruction bound for dimension `d`, entries of at most `L` digits and `s` generators. -/
def time (d L s : ℕ) : ℕ := s * (CombW.time d L + 16) + 9

/-- The cells allocated at the frontier. -/
def alloc (d L s : ℕ) : ℕ := 1 + s + s * CombW.alloc d L

/-- The invariant after `j` generators. -/
def Inv (w : ℕ) (x : Data 108) (f dim i L : ℕ) (H : List (GL (Fin dim) ℤ)) (xv : Fin dim → ℤ)
    (j : ℕ) (y : Data 108) : Prop :=
  y.regs ph = x.regs ph ∧ y.regs px = x.regs px ∧ y.regs ii = i ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs n = H.length ∧ y.regs res = f ∧ y.regs out1 = f + 1 ∧
    y.regs one = 1 ∧ f + 1 + H.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 1 + H.length + j * CombW.alloc dim L ∧ y.mem f = H.length ∧
    (∀ e (he : e < j) (heH : e < H.length), f + 1 + H.length ≤ y.mem (f + 1 + e) ∧
      PermAt w y.mem (y.mem (f + 1 + e)) (comb i xv H[e]) (y.regs frontier)) ∧
    (∀ c < f, y.mem c = x.mem c)

/-- **One generator.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 108) {dim i L f : ℕ}
    {H : List (GL (Fin dim) ℤ)} {xv : Fin dim → ℤ} (hfi : Fits w i)
    (hH : TupleTransporterW.GLListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f)
    (hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hfit : Fits w (f + alloc dim L H.length))
    (y : Data 108) (hy : Inv w x f dim i L H xv (y.regs k) y) (hlt : y.regs k < H.length) :
    ∃ z, ExecWithin w body y z (CombW.time dim L + 14) ∧
      Inv w x f dim i L H xv (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hph, hpx, hii, hbeta, hhalf, hn, hres, hout1, hone, hlo, hhi, hcell, hdone, hmem⟩ := hy
  obtain ⟨hHf, -, hHe⟩ := hH
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hdone
  obtain ⟨PH, hPH⟩ : ∃ p, x.regs ph = p := ⟨_, rfl⟩
  rw [hPH] at hph hHf hHe
  have hal : alloc dim L H.length = 1 + H.length + H.length * CombW.alloc dim L := rfl
  have hkd : (j + 1) * CombW.alloc dim L ≤ H.length * CombW.alloc dim L :=
    Nat.mul_le_mul_right _ hlt
  have hsucc : (j + 1) * CombW.alloc dim L = j * CombW.alloc dim L + CombW.alloc dim L :=
    Nat.succ_mul _ _
  have hGA := hHe j hlt
  set P := x.mem (PH + 1 + j) with hP
  have hyP : y.mem (PH + 1 + j) = P := hmem _ (by omega)
  have hf1 : Fits w (PH + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (PH + 1 + j) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have hf4 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hph, hone, hj, hyP, hpx, hii, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : y₁.regs cBeta = radix w := by subst hy₁; wram_simp
  have g₂ : y₁.regs cHalf = w / 2 := by subst hy₁; wram_simp
  have g₃ : y₁.regs cFr = F := by subst hy₁; wram_simp
  have g₄ : y₁.regs cIi = i := by subst hy₁; wram_simp
  have hA₁ : IntMatTableAt w y₁.mem (y₁.regs cPg) H[j].1 F := by
    rw [em₁, show y₁.regs cPg = P by subst hy₁; wram_simp]
    exact (hGA.mono_mem hmem).mono (by omega)
  have hx₁ : IntVecAt w y₁.mem (y₁.regs cPx) xv F := by
    rw [em₁, show y₁.regs cPx = x.regs px by subst hy₁; wram_simp]
    exact (hx.mono_mem hmem).mono (by omega)
  wram_call (CombW.exec hw (y₁.comap (natBank (k := 95) (n := 108) (by norm_num)))
      (dim := dim) (i := i) (L := L) (f := F) (g := H[j]) (xv := xv) g₁ g₂ g₃ g₄ hfi hA₁ hx₁
      (hLH _ (List.getElem_mem hlt)) hLx (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs cFr = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₂.regs cRes = q := ⟨_, rfl⟩
  have hres₂' : F ≤ Q := by rw [← hQ]; exact hres₂
  have hP₂' : PermAt w y₂.mem Q (comb i xv H[j]) F₁ := by rw [← hF₁, ← hQ]; exact hP₂
  have hhi₂' : F₁ ≤ F + CombW.alloc dim L := by rw [← hF₁]; exact hhi₂
  have hQF₁ : Q < F₁ := hP₂'.lt
  have k₂ : ∀ q : Fin 108, 95 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂out1 : y₂.regs out1 = f + 1 := by
    rw [k₂ out1 (by decide)]; subst hy₁; wram_simp [hout1]
  have y₂k : y₂.regs k = j := by rw [k₂ k (by decide)]; subst hy₁; wram_simp [hj]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  wram_exec [hF₁, hQ, y₂out1, y₂k, y₂one]
  have reg : ∀ q : Fin 108, 95 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ a → q ≠ k →
      y₂.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ cPg := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : cPg.val < 95) hq)
    have n₂ : q ≠ cPx := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : cPx.val < 95) hq)
    have n₃ : q ≠ cIi := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : cIi.val < 95) hq)
    have n₄ : q ≠ cBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : cBeta.val < 95) hq)
    have n₅ : q ≠ cHalf := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : cHalf.val < 95) hq)
    have n₆ : q ≠ cFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : cFr.val < 95) hq)
    rw [k₂ q hq]
    subst hy₁
    wram_simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [reg ph (by decide) (by decide) (by decide) (by decide) (by decide), hph, hPH]
  · wram_simp; rw [reg px (by decide) (by decide) (by decide) (by decide) (by decide), hpx]
  · wram_simp; rw [reg ii (by decide) (by decide) (by decide) (by decide) (by decide), hii]
  · wram_simp; rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [reg half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [reg n (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  · wram_simp; rw [reg res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  · wram_simp [y₂out1]
  · wram_simp [y₂one]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hm₂ f (by omega), hcell]
  · intro e he heH
    by_cases hej : e = j
    · subst hej
      wram_simp
      exact ⟨by omega, hP₂'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _⟩
    · have hej' : e < j := by omega
      obtain ⟨h1, h2⟩ := hdone e hej' heH
      wram_simp
      rw [hm₂ _ (by omega)]
      refine ⟨h1, ?_⟩
      have h2' := (h2.mono_mem fun c hc => hm₂ c hc).mono (show F ≤ F₁ by omega)
      exact h2'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _
  · intro c hc
    wram_simp
    rw [hm₂ c (by omega), hmem c hc]

/-- **The combined generators** (refines `H.map (TwoAdic.comb i x)`). For `w ≥ 2`, the radix in
`beta`, `w / 2` in `half`, the level `i` in `ii` (fitting a word), the generators `H` at `ph`
(`TupleTransporterW.GLListAt`) and the base vector `x` at `px` (`IntVecAt`) below the frontier
`f`, with entries of
the matrices `g ∈ H` and of `x` of at most `L` digits, and `f + alloc d L |H|` fitting a word,
the program writes at `f` the list `H.map (comb i x)` (`PermListAt`; each permutation computed by
`CombW`), leaves `f` in `res`, within `time d L |H|` instructions. All new cells lie in
`[f, f + alloc d L |H|)`. Memory below `f` and the registers `beta`, `half`, `ph`, `px`, `ii` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 108) {dim i L f : ℕ} {H : List (GL (Fin dim) ℤ)}
    {xv : Fin dim → ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hi : x.regs ii = i) (hfi : Fits w i)
    (hH : TupleTransporterW.GLListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f)
    (hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hfit : Fits w (f + alloc dim L H.length)) :
    ∃ y, ExecWithin w program x y (time dim L H.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (H.map (comb i xv)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc dim L H.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs ph = x.regs ph ∧
      y.regs px = x.regs px ∧ y.regs ii = i := by
  have hal : alloc dim L H.length = 1 + H.length + H.length * CombW.alloc dim L := rfl
  have hHf := hH.1
  have hHn := hH.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + H.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hHn]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x f dim i L H xv (y₁.regs k) y₁ := by
    rw [hk₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hi], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hHn], by wram_simp [hf], by wram_simp [hf],
      by wram_simp, by wram_simp [hf, hHn]; exact le_rfl, by wram_simp [hf, hHn]; omega,
      by wram_simp [hf, hHn], fun e he => absurd he (Nat.not_lt_zero e),
      fun c hc => by wram_simp [hf]⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := k) (limit := n) (body := body)
    (Inv w x f dim i L H xv) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hw x hfi hH hx hLH hLx hfit) (by omega) hI₁
  rw [hk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hph, hpx, hii, hbeta₂, hhalf₂, -, hres₂, -, -, hlo, hhi, hcell, hdone, hmem⟩ := hI₂
  have e : H.length * (CombW.time dim L + 14 + 2) = H.length * (CombW.time dim L + 16) := rfl
  refine ⟨by unfold time; omega, hres₂, ⟨by rw [List.length_map]; omega,
    by rw [List.length_map]; exact hcell, fun e he => ?_⟩, by omega, hmem, hbeta₂, hhalf₂, hph,
    hpx, hii⟩
  rw [List.length_map] at he
  rw [List.getElem_map]
  exact (hdone e he he).2

/-- **The combined generators on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 108 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim i L f : ℕ} {H : List (GL (Fin dim) ℤ)} {xv : Fin dim → ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hi : x.regs (gr ii) = i) (hfi : Fits w i)
    (hH : TupleTransporterW.GLListAt w x.mem (x.regs (gr ph)) H f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f)
    (hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hfit : Fits w (f + alloc dim L H.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L H.length) ∧ y.regs (gr res) = f ∧
      PermListAt w y.mem f (H.map (comb i xv)) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc dim L H.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr ph) = x.regs (gr ph) ∧ y.regs (gr px) = x.regs (gr px) ∧
      y.regs (gr ii) = i ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec hw (x.comap gr) hbeta hhalf hf hi hfi hH hx hLH hLx hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end CombListW


/-! ### The orbit search of a lifting step -/

namespace SearchW

open Algorithm Algorithm.TwoAdic Algorithm.PermGroup

/-- The base point `[x]_{i+1}` is the point `3^d`. -/
theorem pt_self_eq {d : ℕ} (i : ℕ) (x : Fin d → ℤ) :
    pt i x x = ⟨3 ^ d, by have : 0 < 2 ^ d := by positivity
                          omega⟩ :=
  Fin.ext (LiftW.pt_self_val i x)

/-- **The search as a lookup of a number.** `TwoAdic.search` looks up, in the orbit list from the
point `3^d`, the first entry whose point is `3^d` plus the number of the lift index of `a⁻¹ y`. -/
theorem search_eq {d : ℕ} (i : ℕ) (x y : Fin d → ℤ) (a : GL (Fin d) ℤ)
    (H : List (GL (Fin d) ℤ)) :
    search i x y a H = (orbitTransversal (H.map (comb i x)) (pt i x x)).find? fun e =>
      decide ((e.1 : ℕ) = 3 ^ d + (res2Equiv d (idx i x ((a⁻¹.1).mulVec y)) : ℕ)) := by
  unfold search
  congr 1

/-- A scan that finds no entry. -/
theorem find?_eq_none_of_forall {α : Type*} {L : List α} {p : α → Bool}
    (h : ∀ k (hk : k < L.length), p L[k] = false) : L.find? p = none := by
  rw [List.find?_eq_none]
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  rw [h k hk]
  decide

/-- A scan that finds the entry `k` first. -/
theorem find?_eq_some_of_first {α : Type*} {L : List α} {p : α → Bool} {k : ℕ}
    (hk : k < L.length) (hp : p L[k] = true) (hfirst : ∀ j (hj : j < k), p (L[j]'(by omega)) = false) :
    L.find? p = some L[k] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hp, k, hk, rfl, fun j hj => ?_⟩
  rw [hfirst j hj]
  rfl

/-- Bank register: `CombListW.ph`. -/
abbrev cPh : Fin 137 := 95
/-- Bank register: `CombListW.px`. -/
abbrev cPx : Fin 137 := 96
/-- Bank register: `CombListW.ii`. -/
abbrev cIi : Fin 137 := 97
/-- Bank register: `CombListW.beta`. -/
abbrev cBeta : Fin 137 := 98
/-- Bank register: `CombListW.half`. -/
abbrev cHalf : Fin 137 := 99
/-- Bank register: `CombListW.frontier`. -/
abbrev cFr : Fin 137 := 100
/-- Bank register: `CombListW.res`. -/
abbrev cRes : Fin 137 := 101
/-- Bank register: `OrbitTransversalW.pg`. -/
abbrev oPg : Fin 137 := 20
/-- Bank register: `OrbitTransversalW.nn`. -/
abbrev oNn : Fin 137 := 21
/-- Bank register: `OrbitTransversalW.bp`. -/
abbrev oBp : Fin 137 := 22
/-- Bank register: `OrbitTransversalW.frontier`. -/
abbrev oFr : Fin 137 := 23
/-- Bank register: `OrbitTransversalW.res`. -/
abbrev oRes : Fin 137 := 24
/-- Bank register: `MatVecW.pa`. -/
abbrev mPa : Fin 137 := 48
/-- Bank register: `MatVecW.pv`. -/
abbrev mPv : Fin 137 := 49
/-- Bank register: `MatVecW.beta`. -/
abbrev mBeta : Fin 137 := 50
/-- Bank register: `MatVecW.frontier`. -/
abbrev mFr : Fin 137 := 51
/-- Bank register: `MatVecW.res`. -/
abbrev mRes : Fin 137 := 52
/-- Bank register: `LiftIdxW.pv`. -/
abbrev lPv : Fin 137 := 30
/-- Bank register: `LiftIdxW.px`. -/
abbrev lPx : Fin 137 := 31
/-- Bank register: `LiftIdxW.ii`. -/
abbrev lIi : Fin 137 := 32
/-- Bank register: `LiftIdxW.beta`. -/
abbrev lBeta : Fin 137 := 33
/-- Bank register: `LiftIdxW.half`. -/
abbrev lHalf : Fin 137 := 34
/-- Bank register: `LiftIdxW.frontier`. -/
abbrev lFr : Fin 137 := 35
/-- Bank register: `LiftIdxW.res`. -/
abbrev lRes : Fin 137 := 36
/-- The address of the generators `H` (`TupleTransporterW.GLListAt`; preserved). -/
abbrev ph : Fin 137 := 108
/-- The address of the base vector `x` (`IntVecAt`; preserved). -/
abbrev px : Fin 137 := 109
/-- The address of the target vector `y` (`IntVecAt`; preserved). -/
abbrev py : Fin 137 := 110
/-- The address of the representative `a` with its inverse (`TupleTransporterW.GLPairAt`;
preserved). -/
abbrev pa : Fin 137 := 111
/-- The level `i` (preserved). -/
abbrev ii : Fin 137 := 112
/-- The radix (preserved). -/
abbrev beta : Fin 137 := 113
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 137 := 114
/-- The frontier. -/
abbrev frontier : Fin 137 := 115
/-- The dimension `d`. -/
abbrev dd : Fin 137 := 116
/-- `3^d`. -/
abbrev p3 : Fin 137 := 117
/-- `2^d`. -/
abbrev p2 : Fin 137 := 118
/-- `3^d + 2^d`. -/
abbrev nn : Fin 137 := 119
/-- The address of the combined generators. -/
abbrev gens : Fin 137 := 120
/-- The address of the orbit list. -/
abbrev orb : Fin 137 := 121
/-- The target point. -/
abbrev tgt : Fin 137 := 122
/-- The length of the orbit list. -/
abbrev len : Fin 137 := 123
/-- Loop index. -/
abbrev k : Fin 137 := 124
/-- Output: `1` if the target is in the orbit, `0` otherwise. -/
abbrev found : Fin 137 := 125
/-- The index of the entry found. -/
abbrev kf : Fin 137 := 126
/-- Address scratch. -/
abbrev a1 : Fin 137 := 127
/-- The point of the current entry. -/
abbrev v : Fin 137 := 128
/-- Scratch. -/
abbrev t : Fin 137 := 129
/-- Constant one. -/
abbrev one : Fin 137 := 130
/-- Constant zero. -/
abbrev zero : Fin 137 := 131
/-- Constant three. -/
abbrev three : Fin 137 := 132
/-- The address of the first record of the orbit list. -/
abbrev rec1 : Fin 137 := 133
/-- Output: the point of the entry found. -/
abbrev pnt : Fin 137 := 134
/-- Output: the address of its program. -/
abbrev prog : Fin 137 := 135
/-- Output: the address of the value of its program on the combined generators. -/
abbrev perm : Fin 137 := 136

/-- `3^j` and `2^j`, one more power. -/
def powBody : Code .standard 137 := ram[ p3 ← p3 * three; p2 ← p2 + p2; k ← k + one ]

/-- `3^d` and `2^d`. -/
def powLoop : Code .standard 137 := .loop (.lt k dd) powBody

/-- Read `d`, compute `3^d`, `2^d` and `N = 3^d + 2^d`. -/
def init : Code .standard 137 := ram[
  one ← #1; zero ← #0; three ← #3; dd ← *px; p3 ← #1; p2 ← #1; k ← #0; ⟪powLoop⟫;
  nn ← p3 + p2 ]

/-- The combined generators (`CombListW`) and the orbit list of `3^d` (`OrbitTransversalW`). -/
def orbCode : Code .standard 137 := ram[
  cPh ← ph; cPx ← px; cIi ← ii; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪CombListW.program.rename (natBank (by norm_num))⟫;
  frontier ← cFr; gens ← cRes;
  oPg ← gens; oNn ← nn; oBp ← p3; oFr ← frontier;
  ⟪OrbitTransversalW.program.rename (natBank (by norm_num))⟫;
  frontier ← oFr; orb ← oRes ]

/-- The target point `3^d + num(idx i x (a⁻¹ y))` (`MatVecW`, `LiftIdxW`). -/
def tgtCode : Code .standard 137 := ram[
  t ← pa + one; t ← *t; mPa ← t; mPv ← py; mBeta ← beta; mFr ← frontier;
  ⟪MatVecW.program.rename (natBank (by norm_num))⟫;
  frontier ← mFr; t ← mRes;
  lPv ← t; lPx ← px; lIi ← ii; lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪LiftIdxW.program.rename (natBank (by norm_num))⟫;
  tgt ← lRes; tgt ← tgt + p3 ]

/-- Compare the point of the entry `k` with the target, recording the first match. -/
def scanBody : Code .standard 137 := ram[
  a1 ← k * three; a1 ← rec1 + a1; v ← *a1;
  if found = zero then [ if v = tgt then [ found ← one; kf ← k ] else [ t ← t ] ]
  else [ t ← t ];
  k ← k + one ]

/-- All entries. -/
def scanLoop : Code .standard 137 := .loop (.lt k len) scanBody

/-- Scan the orbit list and read the entry found. -/
def scanCode : Code .standard 137 := ram[
  len ← *orb; rec1 ← orb + one; found ← #0; kf ← #0; k ← #0; ⟪scanLoop⟫;
  a1 ← kf * three; a1 ← rec1 + a1; pnt ← *a1; a1 ← a1 + one; prog ← *a1; a1 ← a1 + one;
  perm ← *a1 ]

/-- **The orbit search of a lifting step.** -/
def program : Code .standard 137 := ram[ ⟪init⟫; ⟪orbCode⟫; ⟪tgtCode⟫; ⟪scanCode⟫ ]

/-- The invariant of `powLoop`. -/
def PowInv (D : ℕ) (m : ℕ → ℕ) (n : ℕ) (y : Data 137) : Prop :=
  y.regs dd = D ∧ y.regs one = 1 ∧ y.regs three = 3 ∧ y.mem = m ∧ y.regs p3 = 3 ^ n ∧
    y.regs p2 = 2 ^ n

/-- One power. -/
theorem pow_step {w D : ℕ} {m : ℕ → ℕ} (hfit : Fits w (3 ^ D + 2 ^ D)) (y : Data 137)
    (hy : PowInv D m (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w powBody y z 3 ∧ PowInv D m (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hd, hone, hthree, hm, hp3, hp2⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n, y.regs k = n := ⟨_, rfl⟩
  rw [hn] at hp3 hp2 hlt ⊢
  have h1 : 3 ^ (n + 1) ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hlt
  have h2 : 2 ^ (n + 1) ≤ 2 ^ D := Nat.pow_le_pow_right two_pos hlt
  have e3 : 3 ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have e2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hf3 : Fits w (3 ^ n * 3) := hfit.of_le (by omega)
  have hf2 : Fits w (2 ^ n + 2 ^ n) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) :=
    hfit.of_le (by have := Nat.lt_two_pow_self (n := n + 1); omega)
  unfold powBody
  wram_exec [hp3, hthree, hp2, hn, hone]
  exact ⟨⟨by wram_simp [hd], by wram_simp [hone], by wram_simp [hthree], by wram_simp [hm],
    by wram_simp [e3], by wram_simp [e2]⟩, by wram_simp⟩

/-- The invariant of the scan after `j` entries, with the points `pts e` of the entries. -/
def ScanInv (m : ℕ → ℕ) (R T n : ℕ) (pts : ℕ → ℕ) (j : ℕ) (y : Data 137) : Prop :=
  y.mem = m ∧ y.regs rec1 = R ∧ y.regs tgt = T ∧ y.regs len = n ∧ y.regs zero = 0 ∧
    y.regs one = 1 ∧ y.regs three = 3 ∧
    ((y.regs found = 0 ∧ y.regs kf = 0 ∧ ∀ e < j, pts e ≠ T) ∨
      (y.regs found = 1 ∧ y.regs kf < j ∧ pts (y.regs kf) = T ∧ ∀ e < y.regs kf, pts e ≠ T))

/-- One entry of the scan. -/
theorem scan_step {w : ℕ} {m : ℕ → ℕ} {R T n : ℕ} {pts : ℕ → ℕ}
    (hpts : ∀ e < n, m (R + e * 3) = pts e) (hfit : Fits w (R + n * 3)) (y : Data 137)
    (hy : ScanInv m R T n pts (y.regs k) y) (hlt : y.regs k < n) :
    ∃ z, ExecWithin w scanBody y z 8 ∧ ScanInv m R T n pts (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hm, hR, hT, hn, hz, ho, h3, hcase⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hcase hlt ⊢
  have hread : y.mem (R + j * 3) = pts j := by rw [hm]; exact hpts j hlt
  have hf1 : Fits w (j * 3) := hfit.of_le (by omega)
  have hf2 : Fits w (R + j * 3) := hfit.of_le (by omega)
  have hf3 : Fits w (j + 1) := hfit.of_le (by omega)
  rcases hcase with ⟨hf0, hkf0, hnone⟩ | ⟨hf1', hkf, hpt, hfirst⟩
  · by_cases hv : pts j = T
    · unfold scanBody
      wram_exec [hj, h3, hR, hread, hf0, hz, hv, hT, ho]
      refine ⟨⟨by wram_simp [hm], by wram_simp [hR], by wram_simp [hT], by wram_simp [hn],
        by wram_simp [hz], by wram_simp [ho], by wram_simp [h3], Or.inr ⟨by wram_simp,
        by wram_simp; omega, by wram_simp [hv], fun e he => ?_⟩⟩, by wram_simp⟩
      wram_simp at he
      exact hnone e he
    · unfold scanBody
      wram_exec [hj, h3, hR, hread, hf0, hz, hT, ho]
      refine ⟨⟨by wram_simp [hm], by wram_simp [hR], by wram_simp [hT], by wram_simp [hn],
        by wram_simp [hz], by wram_simp [ho], by wram_simp [h3], Or.inl ⟨by wram_simp [hf0],
        by wram_simp [hkf0], fun e he => ?_⟩⟩, by wram_simp⟩
      by_cases hej : e = j
      · subst hej; exact hv
      · exact hnone e (by omega)
  · unfold scanBody
    wram_exec [hj, h3, hR, hread, hf1', hz, ho]
    refine ⟨⟨by wram_simp [hm], by wram_simp [hR], by wram_simp [hT], by wram_simp [hn],
      by wram_simp [hz], by wram_simp [ho], by wram_simp [h3], Or.inr ⟨by wram_simp [hf1'],
      by wram_simp; omega, by wram_simp [hpt], fun e he => ?_⟩⟩, by wram_simp⟩
    wram_simp at he
    exact hfirst e he

/-- The registers kept by the scan. -/
theorem scanLoop_preserves :
    ∀ q ∈ [ph, px, py, pa, ii, beta, half, frontier, gens, orb, p3], scanLoop.Preserves q := by
  decide

/-- The instruction bound, for dimension `d`, entries of at most `L` digits and `s`
generators. -/
def time (d L s : ℕ) : ℕ :=
  (5 * d + 10) + (CombListW.time d L s + OrbitTransversalW.time (3 ^ d + 2 ^ d) s + 14) +
    (MatVecW.time d L L + LiftIdxW.time d (2 * L + d) + 16) + (10 * (3 ^ d + 2 ^ d) + 14)

/-- The cells used above the frontier. -/
def alloc (d L s : ℕ) : ℕ :=
  CombListW.alloc d L s + OrbitTransversalW.alloc (3 ^ d + 2 ^ d) + MatVecW.alloc d L L +
    LiftIdxW.alloc d (2 * L + d)

set_option maxHeartbeats 4000000 in
/-- **The orbit search of a lifting step** (refines `TwoAdic.search`). For `w ≥ 2`, the radix in
`beta`, `w / 2` in `half`, the level `i` in `ii` (fitting a word), the generators `H` at `ph`
(`TupleTransporterW.GLListAt`), the vectors `x` at `px` and `y` at `py` (`IntVecAt`), and the
representative `a` with its inverse at `pa` (`TupleTransporterW.GLPairAt`), all below the frontier
`f`, with entries of at most `L` digits, and `f + alloc d L |H|` fitting a word, the program writes
the combined generators `H.map (comb i x)` at `f` (`CombListW`, address in `gens`), the orbit list
from `[x]_{i+1}` (`OrbitTransversalW`, address in `orb`), computes the point of `[a⁻¹ y]_{i+1}`
(`MatVecW`, `LiftIdxW`), and scans the orbit list for it: `found = 0` if
`search i x y a H = none`, and otherwise `found = 1` with the point, the program and the value of
the program on the combined generators of the entry `search i x y a H` (in `pnt`, `prog`,
`perm`), within `time d L |H|` instructions. All new cells lie in `[f, f + alloc d L |H|)`.
Memory below `f` and the registers `beta`, `half`, `ph`, `px`, `py`, `pa`, `ii` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 137) {dim i L f : ℕ} {H : List (GL (Fin dim) ℤ)}
    {xv yv : Fin dim → ℤ} {a : GL (Fin dim) ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hi : x.regs ii = i) (hfi : Fits w i)
    (hH : TupleTransporterW.GLListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f) (hy : IntVecAt w x.mem (x.regs py) yv f)
    (ha : TupleTransporterW.GLPairAt w x.mem (x.regs pa) a f)
    (hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hLa : ∀ r c, digitLen w (a⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L H.length)) :
    ∃ y, ExecWithin w program x y (time dim L H.length) ∧ y.regs gens = f ∧
      PermListAt w y.mem f (H.map (comb i xv)) (y.regs frontier) ∧
      OrbitListAt w y.mem (y.regs orb) (H.map (comb i xv))
        (orbitTransversal (H.map (comb i xv)) (pt i xv xv)) (y.regs frontier) ∧
      (match search i xv yv a H with
        | none => y.regs found = 0
        | some e => y.regs found = 1 ∧ y.regs pnt = (e.1 : ℕ) ∧
            SLPAt y.mem (y.regs prog) e.2 (y.regs frontier) ∧
            PermAt w y.mem (y.regs perm) (SLP.eval (H.map (comb i xv)) e.2) (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc dim L H.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs ph = x.regs ph ∧ y.regs px = x.regs px ∧ y.regs py = x.regs py ∧
      y.regs pa = x.regs pa ∧ y.regs ii = i := by
  have hal : alloc dim L H.length = CombListW.alloc dim L H.length +
      OrbitTransversalW.alloc (3 ^ dim + 2 ^ dim) + MatVecW.alloc dim L L +
      LiftIdxW.alloc dim (2 * L + dim) := rfl
  have h3pos : 0 < 3 ^ dim := by positivity
  have h2pos : 0 < 2 ^ dim := by positivity
  have hOT : 3 ^ dim + 2 ^ dim ≤ OrbitTransversalW.alloc (3 ^ dim + 2 ^ dim) := by
    rw [OrbitTransversalW.alloc_eq]; omega
  have hN : Fits w (3 ^ dim + 2 ^ dim) := hfit.of_le (by omega)
  have hxf := hx.1
  have hxd := hx.2.1
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hPX] at hxf hxd hx
  have h1 : Fits w 1 := hN.of_le (by omega)
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  -- `init`
  unfold program init orbCode tgtCode scanCode
  wram_exec [hPX, hxd]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hP₁ : PowInv dim x.mem (y₁.regs k) y₁ := by
    rw [hk₁]
    subst hy₁
    exact ⟨by wram_simp [hxd], by wram_simp, by wram_simp, by wram_simp, by wram_simp [pow_zero],
      by wram_simp [pow_zero]⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, hm₂, hp3, hp2⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := dd) (body := powBody) (PowInv dim x.mem) (fun y hy => hy.1) (pow_step hN)
    (by omega) hP₁
  rw [hk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have y₂reg : ∀ q : Fin 137, q ∈ [ph, px, py, pa, ii, beta, half, frontier, one, zero, three] →
      y₂.regs q = y₁.regs q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hy₂.regs_eq (by decide)
  have y₂ph : y₂.regs ph = x.regs ph := by rw [y₂reg ph (by simp)]; subst hy₁; wram_simp
  have y₂px : y₂.regs px = PX := by rw [y₂reg px (by simp)]; subst hy₁; wram_simp [hPX]
  have y₂ii : y₂.regs ii = i := by rw [y₂reg ii (by simp)]; subst hy₁; wram_simp [hi]
  have y₂beta : y₂.regs beta = radix w := by
    rw [y₂reg beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [y₂reg half (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₂fr : y₂.regs frontier = f := by
    rw [y₂reg frontier (by simp)]; subst hy₁; wram_simp [hf]
  wram_exec [hp3, hp2, y₂ph, y₂px, y₂ii, y₂beta, y₂half, y₂fr]
  refine WP.name fun y₃ hy₃ => ?_
  -- `CombListW`: the combined generators
  have em₃ : y₃.mem = x.mem := by subst hy₃; exact hm₂
  have c₁ : y₃.regs cBeta = radix w := by subst hy₃; wram_simp
  have c₂ : y₃.regs cHalf = w / 2 := by subst hy₃; wram_simp
  have c₃ : y₃.regs cFr = f := by subst hy₃; wram_simp
  have c₄ : y₃.regs cIi = i := by subst hy₃; wram_simp
  have c₅ : TupleTransporterW.GLListAt w y₃.mem (y₃.regs cPh) H f := by
    rw [em₃, show y₃.regs cPh = x.regs ph by subst hy₃; wram_simp]; exact hH
  have c₆ : IntVecAt w y₃.mem (y₃.regs cPx) xv f := by
    rw [em₃, show y₃.regs cPx = PX by subst hy₃; wram_simp]; exact hx
  wram_call (CombListW.exec hw (y₃.comap (natBank (k := 108) (n := 137) (by norm_num)))
      (dim := dim) (i := i) (L := L) (f := f) (H := H) (xv := xv) c₁ c₂ c₃ c₄ hfi c₅ c₆ hLH hLx
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hS₄, hhi₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₄.regs cFr = F' := ⟨_, rfl⟩
  have hres₄' : y₄.regs cRes = f := hres₄
  have hS₄' : PermListAt w y₄.mem f (H.map (comb i xv)) F₁ := by rw [← hF₁]; exact hS₄
  have hhi₄' : F₁ ≤ f + CombListW.alloc dim L H.length := by rw [← hF₁]; exact hhi₄
  have hlo₄ : f + 1 + H.length ≤ F₁ := by
    have := hS₄'.1
    rw [List.length_map] at this
    exact this
  have k₄ : ∀ q : Fin 137, 108 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  have em₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have y₄nn : y₄.regs nn = 3 ^ dim + 2 ^ dim := by
    rw [k₄ nn (by decide)]; subst hy₃; wram_simp
  have y₄p3 : y₄.regs p3 = 3 ^ dim := by rw [k₄ p3 (by decide)]; subst hy₃; wram_simp [hp3]
  -- `OrbitTransversalW`: the orbit of `[x]_{i+1}`
  wram_exec [hF₁, hres₄', y₄nn, y₄p3]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have o₁ : y₅.regs oFr = F₁ := by subst hy₅; wram_simp
  have o₂ : y₅.regs oNn = 3 ^ dim + 2 ^ dim := by subst hy₅; wram_simp
  have o₃ : y₅.regs oBp = ((pt i xv xv : Fin (3 ^ dim + 2 ^ dim)) : ℕ) := by
    subst hy₅; wram_simp; exact (LiftW.pt_self_val i xv).symm
  have o₄ : PermListAt w y₅.mem (y₅.regs oPg) (H.map (comb i xv)) F₁ := by
    rw [em₅, show y₅.regs oPg = f by subst hy₅; wram_simp]; exact hS₄'
  wram_call (OrbitTransversalW.exec (y₅.comap (natBank (k := 47) (n := 137) (by norm_num)))
      (N := 3 ^ dim + 2 ^ dim) (S := H.map (comb i xv)) (β := pt i xv xv) (f := F₁) o₁ o₂ o₃ o₄
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hO₆, -, hlo₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₆.regs oFr = F' := ⟨_, rfl⟩
  have hres₆' : y₆.regs oRes = F₁ := hres₆
  have hO₆' : OrbitListAt w y₆.mem F₁ (H.map (comb i xv))
      (orbitTransversal (H.map (comb i xv)) (pt i xv xv)) F₂ := by rw [← hF₂]; exact hO₆
  have hlo₆' : F₁ + 1 + 4 * (3 ^ dim + 2 ^ dim) ≤ F₂ := by rw [← hF₂]; exact hlo₆
  have hhi₆' : F₂ ≤ F₁ + OrbitTransversalW.alloc (3 ^ dim + 2 ^ dim) := by
    rw [← hF₂]; exact hhi₆
  have k₆ : ∀ q : Fin 137, 47 ≤ q.val → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q (natBank_ne _ hq)
  have em₆ : ∀ c < F₁, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  have y₆reg : ∀ q : Fin 137, 108 ≤ q.val → q ≠ frontier → q ≠ gens → y₆.regs q = y₃.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ oPg := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oPg.val < 108) hq)
    have n₂ : q ≠ oNn := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oNn.val < 108) hq)
    have n₃ : q ≠ oBp := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oBp.val < 108) hq)
    have n₄ : q ≠ oFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oFr.val < 108) hq)
    rw [k₆ q (by omega)]
    subst hy₅
    wram_simp
    exact k₄ q hq
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at ha
  obtain ⟨hap, -, haI⟩ := ha
  have y₆pa : y₆.regs pa = PA := by
    rw [y₆reg pa (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [y₂reg pa (by simp)]; subst hy₁; wram_simp [hPA]
  have y₆py : y₆.regs py = x.regs py := by
    rw [y₆reg py (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [y₂reg py (by simp)]; subst hy₁; wram_simp
  have y₆beta : y₆.regs beta = radix w := by
    rw [y₆reg beta (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂beta]
  have y₆half : y₆.regs half = w / 2 := by
    rw [y₆reg half (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂half]
  have y₆ii : y₆.regs ii = i := by
    rw [y₆reg ii (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂ii]
  have y₆px : y₆.regs px = PX := by
    rw [y₆reg px (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂px]
  have y₆one : y₆.regs one = 1 := by
    rw [y₆reg one (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [y₂reg one (by simp)]; subst hy₁; wram_simp
  have hmPA : y₆.mem (PA + 1) = x.mem (PA + 1) := by
    rw [em₆ _ (by omega), em₄ _ (by omega)]
  have hfPA : Fits w (PA + 1) := hfit.of_le (by omega)
  -- `MatVecW`: the vector `a⁻¹ y`
  wram_exec [hF₂, hres₆', y₆pa, y₆one, hmPA, y₆py, y₆beta]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have hF₁f : f ≤ F₁ := by omega
  have em₇x : ∀ c < f, y₇.mem c = x.mem c := fun c hc => by
    rw [em₇, em₆ c (by omega), em₄ c hc]
  have m₁ : y₇.regs mBeta = radix w := by subst hy₇; wram_simp
  have m₂ : y₇.regs mFr = F₂ := by subst hy₇; wram_simp
  have m₃ : IntMatTableAt w y₇.mem (y₇.regs mPa) a⁻¹.1 F₂ := by
    rw [show y₇.regs mPa = x.mem (PA + 1) by subst hy₇; wram_simp]
    exact (haI.mono_mem em₇x).mono (by omega)
  have m₄ : IntVecAt w y₇.mem (y₇.regs mPv) yv F₂ := by
    rw [show y₇.regs mPv = x.regs py by subst hy₇; wram_simp]
    exact (hy.mono_mem em₇x).mono (by omega)
  wram_call (MatVecW.exec hw (y₇.comap (natBank (k := 62) (n := 137) (by norm_num)))
      (dim := dim) (L₁ := L) (L₂ := L) (f := F₂) (A := a⁻¹.1) (v := yv) m₁ m₂ m₃ m₄ hLa hLy
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₈ ⟨⟨hres₈, hU₈, hhi₈, hmem₈, -, -, -⟩, hout₈⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₈.regs mFr = F' := ⟨_, rfl⟩
  have hres₈' : y₈.regs mRes = F₂ := hres₈
  have hU₈' : IntVecAt w y₈.mem F₂ ((a⁻¹.1).mulVec yv) F₃ := by rw [← hF₃]; exact hU₈
  have hhi₈' : F₃ ≤ F₂ + MatVecW.alloc dim L L := by rw [← hF₃]; exact hhi₈
  have hlo₈ : F₂ + 1 + dim ≤ F₃ := hU₈'.1
  have k₈ : ∀ q : Fin 137, 62 ≤ q.val → y₈.regs q = y₇.regs q :=
    fun q hq => hout₈ q (natBank_ne _ hq)
  have em₈ : ∀ c < F₂, y₈.mem c = y₆.mem c := fun c hc => by rw [hmem₈ c hc, em₇]
  have y₈reg : ∀ q : Fin 137, 108 ≤ q.val → q ≠ frontier → q ≠ orb → q ≠ t →
      y₈.regs q = y₆.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ mPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mPa.val < 108) hq)
    have n₂ : q ≠ mPv := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mPv.val < 108) hq)
    have n₃ : q ≠ mBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mBeta.val < 108) hq)
    have n₄ : q ≠ mFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mFr.val < 108) hq)
    rw [k₈ q (by omega)]
    subst hy₇
    wram_simp
  have y₈px : y₈.regs px = PX := by
    rw [y₈reg px (by decide) (by decide) (by decide) (by decide), y₆px]
  have y₈ii : y₈.regs ii = i := by
    rw [y₈reg ii (by decide) (by decide) (by decide) (by decide), y₆ii]
  have y₈beta : y₈.regs beta = radix w := by
    rw [y₈reg beta (by decide) (by decide) (by decide) (by decide), y₆beta]
  have y₈half : y₈.regs half = w / 2 := by
    rw [y₈reg half (by decide) (by decide) (by decide) (by decide), y₆half]
  -- `LiftIdxW`: the target point
  wram_exec [hF₃, hres₈', y₈px, y₈ii, y₈beta, y₈half]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have l₁ : y₉.regs lBeta = radix w := by subst hy₉; wram_simp
  have l₂ : y₉.regs lHalf = w / 2 := by subst hy₉; wram_simp
  have l₃ : y₉.regs lFr = F₃ := by subst hy₉; wram_simp
  have l₄ : y₉.regs lIi = i := by subst hy₉; wram_simp
  have l₅ : IntVecAt w y₉.mem (y₉.regs lPv) ((a⁻¹.1).mulVec yv) F₃ := by
    rw [em₉, show y₉.regs lPv = F₂ by subst hy₉; wram_simp]; exact hU₈'
  have em₉x : ∀ c < f, y₉.mem c = x.mem c := fun c hc => by
    rw [em₉, em₈ c (by omega), em₆ c (by omega), em₄ c hc]
  have l₆ : IntVecAt w y₉.mem (y₉.regs lPx) xv F₃ := by
    rw [show y₉.regs lPx = PX by subst hy₉; wram_simp]
    exact (hx.mono_mem em₉x).mono (by omega)
  have hav : ∀ r, digitLen w ((a⁻¹.1).mulVec yv r).natAbs ≤ 2 * L + dim := fun r =>
    (LiftPermW.digitLen_mulVec_le hw hLa hLy r).trans (by omega)
  wram_call (LiftIdxW.exec hw (y₉.comap (natBank (k := 48) (n := 137) (by norm_num)))
      (dim := dim) (i := i) (L := 2 * L + dim) (f := F₃) (v := (a⁻¹.1).mulVec yv) (xv := xv)
      l₁ l₂ l₃ l₄ hfi l₅ l₆ hav (fun j => (hLx j).trans (by omega))
      (hN.of_le (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁₀ ⟨⟨hres₁₀, -, hmem₁₀, -, -, -, -, -⟩, hout₁₀⟩
  have hres₁₀' : y₁₀.regs lRes = (res2Equiv dim (idx i xv ((a⁻¹.1).mulVec yv)) : ℕ) := hres₁₀
  have k₁₀ : ∀ q : Fin 137, 48 ≤ q.val → y₁₀.regs q = y₉.regs q :=
    fun q hq => hout₁₀ q (natBank_ne _ hq)
  have em₁₀ : ∀ c < F₃, y₁₀.mem c = y₈.mem c := fun c hc => by rw [hmem₁₀ c hc, em₉]
  have y₁₀reg : ∀ q : Fin 137, 108 ≤ q.val → q ≠ frontier → q ≠ t → y₁₀.regs q = y₈.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ lPv := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lPv.val < 108) hq)
    have n₂ : q ≠ lPx := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lPx.val < 108) hq)
    have n₃ : q ≠ lIi := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lIi.val < 108) hq)
    have n₄ : q ≠ lBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lBeta.val < 108) hq)
    have n₅ : q ≠ lHalf := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lHalf.val < 108) hq)
    have n₆ : q ≠ lFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : lFr.val < 108) hq)
    rw [k₁₀ q (by omega)]
    subst hy₉
    wram_simp
  set Lo := orbitTransversal (H.map (comb i xv)) (pt i xv xv) with hLo
  have hLoN : Lo.length ≤ 3 ^ dim + 2 ^ dim := length_orbitTransversal_le _ _
  obtain ⟨hOq, hOlen, hOe⟩ := hO₆'
  have y₁₀p3 : y₁₀.regs p3 = 3 ^ dim := by
    rw [y₁₀reg p3 (by decide) (by decide) (by decide),
      y₈reg p3 (by decide) (by decide) (by decide) (by decide),
      y₆reg p3 (by decide) (by decide) (by decide)]
    subst hy₃; wram_simp [hp3]
  have y₁₀orb : y₁₀.regs orb = F₁ := by
    rw [y₁₀reg orb (by decide) (by decide) (by decide), k₈ orb (by decide)]
    subst hy₇; wram_simp [hres₆']
  have hm₁₀F : ∀ c < F₂, y₁₀.mem c = y₆.mem c := fun c hc => by
    rw [em₁₀ c (by omega), em₈ c hc]
  have y₁₀len : y₁₀.mem F₁ = Lo.length := by rw [hm₁₀F F₁ (by omega), hOlen]
  have hnum := (res2Equiv dim (idx i xv ((a⁻¹.1).mulVec yv))).2
  have hfT : Fits w ((res2Equiv dim (idx i xv ((a⁻¹.1).mulVec yv)) : ℕ) + 3 ^ dim) :=
    hN.of_le (by omega)
  have hfR : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have y₁₀one : y₁₀.regs one = 1 := by
    rw [y₁₀reg one (by decide) (by decide) (by decide),
      y₈reg one (by decide) (by decide) (by decide) (by decide), y₆one]
  wram_exec [hres₁₀', y₁₀p3, y₁₀orb, y₁₀len, y₁₀one]
  refine WP.name fun y₁₁ hy₁₁ => ?_
  have hk₁₁ : y₁₁.regs k = 0 := by subst hy₁₁; wram_simp
  have em₁₁ : y₁₁.mem = y₁₀.mem := by subst hy₁₁; rfl
  set T := (res2Equiv dim (idx i xv ((a⁻¹.1).mulVec yv)) : ℕ) + 3 ^ dim with hT
  have hI₁₁ : ScanInv y₁₁.mem (F₁ + 1) T Lo.length (fun e => y₁₁.mem (F₁ + 1 + e * 3))
      (y₁₁.regs k) y₁₁ := by
    rw [hk₁₁]
    have z₁ : y₁₀.regs zero = 0 := by
      rw [y₁₀reg zero (by decide) (by decide) (by decide),
        y₈reg zero (by decide) (by decide) (by decide) (by decide),
        y₆reg zero (by decide) (by decide) (by decide)]
      subst hy₃; wram_simp; rw [y₂reg zero (by simp)]; subst hy₁; wram_simp
    have z₃ : y₁₀.regs three = 3 := by
      rw [y₁₀reg three (by decide) (by decide) (by decide),
        y₈reg three (by decide) (by decide) (by decide) (by decide),
        y₆reg three (by decide) (by decide) (by decide)]
      subst hy₃; wram_simp; rw [y₂reg three (by simp)]; subst hy₁; wram_simp
    have z₂ : y₁₀.regs one = 1 := by
      rw [y₁₀reg one (by decide) (by decide) (by decide),
        y₈reg one (by decide) (by decide) (by decide) (by decide), y₆one]
    subst hy₁₁
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [z₁], by wram_simp [z₂],
      by wram_simp [z₃], Or.inl ⟨by wram_simp, by wram_simp,
        fun e he => absurd he (Nat.not_lt_zero e)⟩⟩
  obtain ⟨y₁₂, hy₁₂, hI₁₂, -⟩ := ExecWithin.loop_count (index := k) (limit := len)
    (body := scanBody) (ScanInv y₁₁.mem (F₁ + 1) T Lo.length (fun e => y₁₁.mem (F₁ + 1 + e * 3)))
    (fun y hy => hy.2.2.2.1) (scan_step (fun e _ => rfl) (hfit.of_le (by omega))) (by omega) hI₁₁
  rw [hk₁₁, Nat.sub_zero] at hy₁₂
  refine WP.of_execWithin hy₁₂ ?_
  obtain ⟨hm₁₂, hR₁₂, -, -, -, ho₁₂, h3₁₂, hcase⟩ := hI₁₂
  -- the final memory
  have hfin : ∀ c < F₂, y₁₂.mem c = y₆.mem c := fun c hc => by
    rw [hm₁₂, em₁₁, hm₁₀F c hc]
  have hpts : ∀ e (he : e < Lo.length), y₁₁.mem (F₁ + 1 + e * 3) = (Lo[e].1 : ℕ) := by
    intro e he
    rw [em₁₁, hm₁₀F _ (by omega), Nat.mul_comm]
    exact (hOe e he).1
  have hentry : ∀ e (he : e < Lo.length),
      SLPAt y₁₂.mem (y₁₂.mem (F₁ + 2 + 3 * e)) Lo[e].2 F₂ ∧
        PermAt w y₁₂.mem (y₁₂.mem (F₁ + 3 + 3 * e)) (SLP.eval (H.map (comb i xv)) Lo[e].2) F₂ := by
    intro e he
    obtain ⟨-, h2, h3⟩ := hOe e he
    rw [hfin _ (by omega), hfin _ (by omega)]
    exact ⟨h2.mono_mem hfin, h3.mono_mem hfin⟩
  have y₁₂reg : ∀ q : Fin 137, q ∈ [ph, px, py, pa, ii, beta, half, frontier, gens, orb, p3] →
      y₁₂.regs q = y₁₁.regs q := fun q hq => hy₁₂.regs_eq (scanLoop_preserves q hq)
  have hFfin : y₁₂.regs frontier = F₃ := by
    rw [y₁₂reg frontier (by simp)]; subst hy₁₁; wram_simp
    rw [k₁₀ frontier (by decide)]; subst hy₉; wram_simp
  have hsl : (H.map (comb i xv)).length = H.length := List.length_map _
  have hLo1 : 1 ≤ Lo.length := by
    obtain ⟨l, hl⟩ := orbitTransversal_eq_cons (H.map (comb i xv)) (pt i xv xv)
    rw [hLo, hl, List.length_cons]; omega
  -- the registers at the end
  have y₆ph : y₆.regs ph = x.regs ph := by
    rw [y₆reg ph (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂ph]
  have y₈ph : y₈.regs ph = x.regs ph := by
    rw [y₈reg ph (by decide) (by decide) (by decide) (by decide), y₆ph]
  have y₈py : y₈.regs py = x.regs py := by
    rw [y₈reg py (by decide) (by decide) (by decide) (by decide), y₆py]
  have y₈pa : y₈.regs pa = PA := by
    rw [y₈reg pa (by decide) (by decide) (by decide) (by decide), y₆pa]
  have hpre : ∀ q : Fin 137, q ∈ [ph, px, py, pa, ii, beta, half] → y₁₂.regs q = y₈.regs q := by
    intro q hq
    have hq' : q ∈ [ph, px, py, pa, ii, beta, half, frontier, gens, orb, p3] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h | h | h | h <;> simp [h]
    have h108 : 108 ≤ q.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₁ : q ≠ frontier := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₂ : q ≠ t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₃ : q ≠ tgt := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₄ : q ≠ len := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₅ : q ≠ rec1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₆ : q ≠ found := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₇ : q ≠ kf := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne₈ : q ≠ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [y₁₂reg q hq']
    subst hy₁₁
    wram_simp
    exact y₁₀reg q h108 hne₁ hne₂
  have hS_fin : PermListAt w y₁₂.mem f (H.map (comb i xv)) F₃ :=
    (hS₄'.mono_mem fun c hc => by rw [hfin c (by omega), em₆ c hc]).mono (by omega)
  have hO_fin : OrbitListAt w y₁₂.mem F₁ (H.map (comb i xv)) Lo F₃ :=
    ((show OrbitListAt w y₆.mem F₁ (H.map (comb i xv)) Lo F₂ from ⟨hOq, hOlen, hOe⟩).mono_mem
      hfin).mono (by omega)
  have hmem_fin : ∀ c < f, y₁₂.mem c = x.mem c := fun c hc => by
    rw [hfin c (by omega), em₆ c (by omega), em₄ c hc]
  have hgens : y₁₂.regs gens = f := by
    rw [y₁₂reg gens (by simp)]; subst hy₁₁; wram_simp
    rw [y₁₀reg gens (by decide) (by decide) (by decide),
      y₈reg gens (by decide) (by decide) (by decide) (by decide), k₆ gens (by decide)]
    subst hy₅; wram_simp [hres₄']
  have horb : y₁₂.regs orb = F₁ := by
    rw [y₁₂reg orb (by simp)]; subst hy₁₁; wram_simp [y₁₀orb]
  have htime : ∀ T₀ : ℕ, T₀ = 5 * dim + 10 + (CombListW.time dim L H.length +
      OrbitTransversalW.time (3 ^ dim + 2 ^ dim) H.length + 14) +
      (MatVecW.time dim L L + LiftIdxW.time dim (2 * L + dim) + 16) +
      (Lo.length * (8 + 2) + 2 + 12) → T₀ ≤ time dim L H.length := by
    intro T₀ hT₀
    unfold time
    omega
  rcases hcase with ⟨hf0, hkf0, hnone⟩ | ⟨hf1, hkf, hpt, hfirst⟩
  · have hfa : Fits w (0 * 3) := hfit.of_le (by omega)
    have hfb : Fits w (F₁ + 1 + 0 * 3) := hfit.of_le (by omega)
    have hfc : Fits w (F₁ + 1 + 0 * 3 + 1) := hfit.of_le (by omega)
    have hfd : Fits w (F₁ + 1 + 0 * 3 + 1 + 1) := hfit.of_le (by omega)
    have hsearch : search i xv yv a H = none := by
      rw [search_eq]
      refine find?_eq_none_of_forall fun e he => ?_
      have h₁ : y₁₁.mem (F₁ + 1 + e * 3) ≠ T := hnone e he
      rw [hpts e he] at h₁
      exact decide_eq_false fun h => h₁ (h.trans (Nat.add_comm _ _))
    wram_exec [h3₁₂, hR₁₂, hkf0, ho₁₂]
    rw [hsearch]
    refine ⟨htime _ (by rw [hsl]; omega), by wram_simp [hgens], by wram_simp [hFfin]; exact hS_fin,
      by wram_simp [horb, hFfin]; exact hO_fin, by wram_simp [hf0], by wram_simp [hFfin]; omega,
      by wram_simp [hFfin]; omega, fun c hc => by wram_simp; exact hmem_fin c hc, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · wram_simp; rw [hpre beta (by simp), y₈beta]
    · wram_simp; rw [hpre half (by simp), y₈half]
    · wram_simp; rw [hpre ph (by simp), y₈ph]
    · wram_simp; rw [hpre px (by simp), y₈px, hPX]
    · wram_simp; rw [hpre py (by simp), y₈py]
    · wram_simp; rw [hpre pa (by simp), y₈pa, hPA]
    · wram_simp; rw [hpre ii (by simp), y₈ii]
  · obtain ⟨K, hK⟩ : ∃ K, y₁₂.regs kf = K := ⟨_, rfl⟩
    rw [hK] at hkf hpt hfirst
    have hfa : Fits w (K * 3) := hfit.of_le (by omega)
    have hfb : Fits w (F₁ + 1 + K * 3) := hfit.of_le (by omega)
    have hfc : Fits w (F₁ + 1 + K * 3 + 1) := hfit.of_le (by omega)
    have hfd : Fits w (F₁ + 1 + K * 3 + 1 + 1) := hfit.of_le (by omega)
    have hsearch : search i xv yv a H = some Lo[K] := by
      rw [search_eq]
      refine find?_eq_some_of_first hkf ?_ fun e he => ?_
      · have h₁ : y₁₁.mem (F₁ + 1 + K * 3) = T := hpt
        rw [hpts K hkf] at h₁
        exact decide_eq_true (h₁.trans (Nat.add_comm _ _))
      · have h₁ : y₁₁.mem (F₁ + 1 + e * 3) ≠ T := hfirst e he
        rw [hpts e (by omega)] at h₁
        exact decide_eq_false fun h => h₁ (h.trans (Nat.add_comm _ _))
    obtain ⟨hE₁, hE₂⟩ := hentry K hkf
    have hpK := hpts K hkf
    rw [← hm₁₂] at hpK
    wram_exec [h3₁₂, hR₁₂, hK, ho₁₂]
    rw [hsearch]
    refine ⟨htime _ (by rw [hsl]; omega), by wram_simp [hgens], by wram_simp [hFfin]; exact hS_fin,
      by wram_simp [horb, hFfin]; exact hO_fin, ⟨by wram_simp [hf1], by wram_simp [hpK], ?_, ?_⟩,
      by wram_simp [hFfin]; omega, by wram_simp [hFfin]; omega,
      fun c hc => by wram_simp; exact hmem_fin c hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hFfin]
      rw [show F₁ + 1 + K * 3 + 1 = F₁ + 2 + 3 * K by omega]
      exact hE₁.mono (by omega)
    · wram_simp [hFfin]
      rw [show F₁ + 1 + K * 3 + 1 + 1 = F₁ + 3 + 3 * K by omega]
      exact hE₂.mono (by omega)
    · wram_simp; rw [hpre beta (by simp), y₈beta]
    · wram_simp; rw [hpre half (by simp), y₈half]
    · wram_simp; rw [hpre ph (by simp), y₈ph]
    · wram_simp; rw [hpre px (by simp), y₈px, hPX]
    · wram_simp; rw [hpre py (by simp), y₈py]
    · wram_simp; rw [hpre pa (by simp), y₈pa, hPA]
    · wram_simp; rw [hpre ii (by simp), y₈ii]

/-- **The orbit search on renamed registers.** `SearchW.exec` for the program run on the
registers chosen by an injective `gr`; the registers outside the image of `gr` keep their
contents. -/
theorem exec_rename {r w : ℕ} (gr : Fin 137 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim i L f : ℕ} {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    {a : GL (Fin dim) ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hi : x.regs (gr ii) = i) (hfi : Fits w i)
    (hH : TupleTransporterW.GLListAt w x.mem (x.regs (gr ph)) H f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f) (hy : IntVecAt w x.mem (x.regs (gr py)) yv f)
    (ha : TupleTransporterW.GLPairAt w x.mem (x.regs (gr pa)) a f)
    (hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hLa : ∀ r c, digitLen w (a⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L H.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L H.length) ∧ y.regs (gr gens) = f ∧
      PermListAt w y.mem f (H.map (comb i xv)) (y.regs (gr frontier)) ∧
      OrbitListAt w y.mem (y.regs (gr orb)) (H.map (comb i xv))
        (orbitTransversal (H.map (comb i xv)) (pt i xv xv)) (y.regs (gr frontier)) ∧
      (match search i xv yv a H with
        | none => y.regs (gr found) = 0
        | some e => y.regs (gr found) = 1 ∧ y.regs (gr pnt) = (e.1 : ℕ) ∧
            SLPAt y.mem (y.regs (gr prog)) e.2 (y.regs (gr frontier)) ∧
            PermAt w y.mem (y.regs (gr perm)) (SLP.eval (H.map (comb i xv)) e.2)
              (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc dim L H.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr ph) = x.regs (gr ph) ∧ y.regs (gr px) = x.regs (gr px) ∧
      y.regs (gr py) = x.regs (gr py) ∧ y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr ii) = i ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec hw (x.comap gr) hbeta hhalf hf hi hfi hH hx hy ha hLH hLx hLy hLa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, hframe⟩

end SearchW

end SingleExponentialLIP.WordRAM
