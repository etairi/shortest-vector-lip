import SingleExponentialLIP.Shell.SubspaceDichotomy

/-!
# The greedy chain of Step 5 (Eqs. (15) and (34))

This file formalizes the greedy construction in Step 5 (*Spanning stars*) of the procedure
`Shell_D` of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*, together with the bound (34) on its length.

Let `V` be a vector space of dimension `d` over a field `K` and let `(U_i)_{i ∈ ι}` be a finite
nonempty indexed family of subspaces, with `m = |ι|` and `R = Σ_i dim U_i` (`totalRank`).
Eq. (15) builds a chain `T₀ = 0`, `T_{j+1} = T_j + U_{z_{j+1}}`, where `z_{j+1}` maximizes
`dim (T_j + U_z)`, until `dim T_j ≥ d/2`; `k` is the stopping index. If the objective of Lemma 7
has maximum `δ = 0` (the case in which Step 5 runs), the second alternative of Lemma 7
(`exists_le_finrank_sup_sub`) shows that every step before termination raises the dimension by
at least `R / (2m)`. When `R > 0` the chain therefore terminates, its indices are distinct, and
`k ≤ ⌈d m / R⌉` (Eq. (34)).

## Main definitions

* `SingleExponentialLIP.greedyChoice`: a maximizer of `dim (T ⊔ U i)` over the indices `i`.
* `SingleExponentialLIP.greedySpan`: the chain `T_j` of Eq. (15).
* `SingleExponentialLIP.greedyIndex`: the index chosen at step `j`, so that
  `T_{j+1} = T_j ⊔ U (greedyIndex U j)` (the paper's `z_{j+1}`).
* `SingleExponentialLIP.greedyStop`: the stopping index `k`, the least `j` with `d ≤ 2 dim T_j`.

## Main results

* `greedySpan_zero`, `greedySpan_succ`, `greedySpan_eq_iSup`: `T₀ = 0`,
  `T_{j+1} = T_j ⊔ U_{z_{j+1}}`, and `T_j` is the sum of the members chosen before step `j`.
* `le_finrank_greedySpan_succ_sub`: Lemma 7 along the chain; if `δ = 0` and `2 dim T_j < d`,
  then `dim T_{j+1} − dim T_j ≥ R / (2m)`.
* `exists_greedy_stop`, `greedyStop_eq_find`, `greedyStop_spec`, `lt_of_lt_greedyStop`,
  `greedyStop_le`: if `δ = 0` and `R > 0` the chain terminates, and `k` is the least index with
  `d ≤ 2 dim T_k`.
* `greedyStop_sub_one_mul_lt`, `greedyStop_le_ceil`: Eq. (34), in the forms `(k − 1) R < d m`
  and `k ≤ ⌈d m / R⌉`.
* `greedyIndex_injOn`: the chosen indices `z₁, …, z_k` are distinct; hence `greedyStop_le_card`,
  `k ≤ m`. Also `one_le_greedyStop`: `k ≥ 1` when `d > 0`.
* `map_iSup_eq`, `finrank_iSup_eq_of_map_eq`, `map_greedySpan_eq`,
  `finrank_iSup_greedyIndex_eq`: an isomorphism of indexed families carries the sum of the
  members indexed by a tuple onto the sum of the members indexed by the image tuple, so the two
  sums have equal dimension.

## Scope

Eq. (15) breaks ties by taking the first maximizer in input order. Here `greedyChoice` is an
arbitrary maximizer, chosen with `Classical.choose`; every result uses only its maximizing
property `finrank_sup_le_finrank_sup_greedyChoice`. The paper notes that Step 5 computes the full
transporter however ties are broken, since it tries every target tuple; accordingly the transport
statements concern arbitrary tuples, not the greedy choices. The second half of Eq. (34),
`k log A = O(d)`, rests on Lemma 6 and is not formalized here.
-/

noncomputable section

namespace SingleExponentialLIP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### The greedy chain -/

/-- A maximizer of `dim (T ⊔ U i)` over the indices `i`: the choice rule of Eq. (15). -/
noncomputable def greedyChoice (U : ι → Submodule K V) (T : Submodule K V) : ι :=
  Classical.choose (Finite.exists_max fun i => Module.finrank K ↥(T ⊔ U i))

/-- The chosen index maximizes `dim (T ⊔ U i)`. -/
theorem finrank_sup_le_finrank_sup_greedyChoice (U : ι → Submodule K V) (T : Submodule K V)
    (i : ι) :
    Module.finrank K ↥(T ⊔ U i) ≤ Module.finrank K ↥(T ⊔ U (greedyChoice U T)) :=
  Classical.choose_spec (Finite.exists_max fun i => Module.finrank K ↥(T ⊔ U i)) i

/-- The greedy chain `T_j` of Step 5 (Eq. (15)): `T₀ = ⊥` and `T_{j+1} = T_j ⊔ U_{z_{j+1}}`,
where `z_{j+1} = greedyChoice U T_j` maximizes `dim (T_j ⊔ U z)`. -/
noncomputable def greedySpan (U : ι → Submodule K V) : ℕ → Submodule K V
  | 0 => ⊥
  | j + 1 => greedySpan U j ⊔ U (greedyChoice U (greedySpan U j))

/-- The index chosen at step `j`, so that `T_{j+1} = T_j ⊔ U (greedyIndex U j)`; in the paper's
numbering it is `z_{j+1}`. -/
noncomputable def greedyIndex (U : ι → Submodule K V) (j : ℕ) : ι :=
  greedyChoice U (greedySpan U j)

/-- The stopping index `k` of Step 5: the least `j` with `dim V ≤ 2 dim T_j`, defined as the
infimum of these `j` in `ℕ` (which is `0` if there is none). If `δ = 0` and `R > 0` such a `j`
exists (`exists_greedy_stop`), and `greedyStop U` is its `Nat.find` (`greedyStop_eq_find`). -/
noncomputable def greedyStop (U : ι → Submodule K V) : ℕ :=
  sInf {j | Module.finrank K V ≤ 2 * Module.finrank K ↥(greedySpan U j)}

/-- `T₀ = 0`. -/
theorem greedySpan_zero (U : ι → Submodule K V) : greedySpan U 0 = ⊥ := rfl

/-- `T_{j+1} = T_j ⊔ U_{z_{j+1}}`. -/
theorem greedySpan_succ (U : ι → Submodule K V) (j : ℕ) :
    greedySpan U (j + 1) = greedySpan U j ⊔ U (greedyIndex U j) := rfl

/-- The index chosen at step `j` maximizes `dim (T_j ⊔ U i)`. -/
theorem finrank_sup_le_finrank_greedySpan_succ (U : ι → Submodule K V) (j : ℕ) (i : ι) :
    Module.finrank K ↥(greedySpan U j ⊔ U i) ≤ Module.finrank K ↥(greedySpan U (j + 1)) := by
  rw [greedySpan_succ]
  exact finrank_sup_le_finrank_sup_greedyChoice U (greedySpan U j) i

/-- The greedy chain is increasing. -/
theorem greedySpan_mono (U : ι → Submodule K V) : Monotone (greedySpan U) :=
  monotone_nat_of_le_succ fun j => by
    rw [greedySpan_succ]
    exact le_sup_left

/-- A member chosen at a step `i < j` lies in `T_j`. -/
theorem le_greedySpan_of_lt (U : ι → Submodule K V) {i j : ℕ} (hij : i < j) :
    U (greedyIndex U i) ≤ greedySpan U j := by
  have h : U (greedyIndex U i) ≤ greedySpan U (i + 1) := by
    rw [greedySpan_succ]
    exact le_sup_right
  exact h.trans (greedySpan_mono U (by omega : i + 1 ≤ j))

/-- Splitting off the last term of a supremum over `Fin (n + 1)`. -/
theorem iSup_fin_succ_eq_sup {α : Type*} [CompleteLattice α] (f : ℕ → α) (n : ℕ) :
    ⨆ i : Fin (n + 1), f i = (⨆ i : Fin n, f i) ⊔ f n := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) < n
    · exact le_sup_of_le_left (le_iSup_of_le (⟨i, h⟩ : Fin n) le_rfl)
    · have hi : (i : ℕ) = n := by
        have := i.isLt
        omega
      rw [hi]
      exact le_sup_right
  · exact sup_le (iSup_le fun i => le_iSup_of_le (Fin.castSucc i) le_rfl)
      (le_iSup_of_le (Fin.last n) le_rfl)

/-- `T_j` is the sum of the members chosen at the steps before `j`:
`T_j = Σ_{i < j} U_{z_{i+1}}`. -/
theorem greedySpan_eq_iSup (U : ι → Submodule K V) (j : ℕ) :
    greedySpan U j = ⨆ i : Fin j, U (greedyIndex U i) := by
  induction j with
  | zero => rw [greedySpan_zero, iSup_of_empty]
  | succ j ih =>
    rw [greedySpan_succ, ih]
    exact (iSup_fin_succ_eq_sup (fun i => U (greedyIndex U i)) j).symm

/-! ### The stopping index -/

/-- Before the stopping index the stopping condition fails: `2 dim T_j < dim V` for `j < k`. -/
theorem lt_of_lt_greedyStop (U : ι → Submodule K V) {j : ℕ} (hj : j < greedyStop U) :
    2 * Module.finrank K ↥(greedySpan U j) < Module.finrank K V :=
  not_le.mp (Nat.notMem_of_lt_sInf hj)

/-- The stopping index is at most every index at which the stopping condition holds. -/
theorem greedyStop_le (U : ι → Submodule K V) {j : ℕ}
    (hj : Module.finrank K V ≤ 2 * Module.finrank K ↥(greedySpan U j)) : greedyStop U ≤ j :=
  Nat.sInf_le hj

/-- `R / (2m) > 0` when `R > 0`. -/
theorem totalRank_div_pos (U : ι → Submodule K V) (hR : 0 < totalRank U) :
    (0 : ℚ) < (totalRank U : ℚ) / (2 * Fintype.card ι) := by
  have hm : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hRq : (0 : ℚ) < totalRank U := by exact_mod_cast hR
  exact div_pos hRq (mul_pos two_pos hm)

section Increments

variable [FiniteDimensional K V]

/-! ### Increments along the chain (Lemma 7) -/

/-- **Lemma 7 along the greedy chain.** If the objective of Lemma 7 has maximum `δ = 0` and
`2 dim T_j < dim V`, the greedy step raises the dimension by at least `R / (2m)`: the chosen
index is a maximizer, so it does at least as well as the index provided by the second alternative
of Lemma 7 (`exists_le_finrank_sup_sub`). -/
theorem le_finrank_greedySpan_succ_sub (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    {j : ℕ} (hj : 2 * Module.finrank K ↥(greedySpan U j) < Module.finrank K V) :
    (totalRank U : ℚ) / (2 * Fintype.card ι) ≤
      (Module.finrank K ↥(greedySpan U (j + 1)) : ℚ) - Module.finrank K ↥(greedySpan U j) := by
  obtain ⟨i₀, hi₀⟩ := exists_le_finrank_sup_sub U h0 (greedySpan U j) hj
  have hle : (Module.finrank K ↥(greedySpan U j ⊔ U i₀) : ℚ) ≤
      Module.finrank K ↥(greedySpan U (j + 1)) := by
    exact_mod_cast finrank_sup_le_finrank_greedySpan_succ U j i₀
  linarith

/-- **Positive increments.** If `δ = 0` and `R > 0`, the dimension of the greedy chain strictly
increases at every step at which the stopping condition fails. -/
theorem finrank_greedySpan_lt_succ (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) {j : ℕ}
    (hj : 2 * Module.finrank K ↥(greedySpan U j) < Module.finrank K V) :
    Module.finrank K ↥(greedySpan U j) < Module.finrank K ↥(greedySpan U (j + 1)) := by
  have h1 := le_finrank_greedySpan_succ_sub U h0 hj
  have h2 := totalRank_div_pos U hR
  have h3 : (Module.finrank K ↥(greedySpan U j) : ℚ) <
      Module.finrank K ↥(greedySpan U (j + 1)) := by linarith
  exact_mod_cast h3

/-- An increment in natural numbers: if `δ = 0` and `2 dim T_j < dim V`, then
`R + 2m dim T_j ≤ 2m dim T_{j+1}`. -/
theorem totalRank_add_le_finrank_greedySpan_succ (U : ι → Submodule K V)
    (h0 : dichotomyMax U = 0) {j : ℕ}
    (hj : 2 * Module.finrank K ↥(greedySpan U j) < Module.finrank K V) :
    totalRank U + 2 * Fintype.card ι * Module.finrank K ↥(greedySpan U j) ≤
      2 * Fintype.card ι * Module.finrank K ↥(greedySpan U (j + 1)) := by
  have h := le_finrank_greedySpan_succ_sub U h0 hj
  have hm : (0 : ℚ) < 2 * Fintype.card ι := by
    have : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith
  rw [div_le_iff₀ hm] at h
  have hexp : ((Module.finrank K ↥(greedySpan U (j + 1)) : ℚ) -
      Module.finrank K ↥(greedySpan U j)) * (2 * Fintype.card ι) =
      2 * Fintype.card ι * (Module.finrank K ↥(greedySpan U (j + 1)) : ℚ) -
        2 * Fintype.card ι * (Module.finrank K ↥(greedySpan U j) : ℚ) := by ring
  have h' : (totalRank U : ℚ) + 2 * Fintype.card ι * Module.finrank K ↥(greedySpan U j) ≤
      2 * Fintype.card ι * Module.finrank K ↥(greedySpan U (j + 1)) := by
    linarith
  exact_mod_cast h'

/-! ### Termination and the stopping index -/

/-- **Termination.** If `δ = 0` and `R > 0`, the stopping condition `dim V ≤ 2 dim T_j` holds for
some `j`: otherwise every step raises the dimension, so `dim T_d ≥ d`. -/
theorem exists_greedy_stop (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) :
    ∃ j, Module.finrank K V ≤ 2 * Module.finrank K ↥(greedySpan U j) := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  have key : ∀ j, j ≤ Module.finrank K ↥(greedySpan U j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := finrank_greedySpan_lt_succ U h0 hR (hne j)
      omega
  have h1 := key (Module.finrank K V)
  have h2 := hne (Module.finrank K V)
  omega

/-- The stopping condition holds at the stopping index: `dim V ≤ 2 dim T_k`. -/
theorem greedyStop_spec (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) :
    Module.finrank K V ≤ 2 * Module.finrank K ↥(greedySpan U (greedyStop U)) :=
  Nat.sInf_mem (s := {j | Module.finrank K V ≤ 2 * Module.finrank K ↥(greedySpan U j)})
    (exists_greedy_stop U h0 hR)

/-- The stopping index is the least `j` with `dim V ≤ 2 dim T_j`, i.e. `Nat.find` applied to
`exists_greedy_stop`. -/
theorem greedyStop_eq_find (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) : greedyStop U = Nat.find (exists_greedy_stop U h0 hR) :=
  le_antisymm (greedyStop_le U (Nat.find_spec (exists_greedy_stop U h0 hR)))
    (Nat.find_min' _ (greedyStop_spec U h0 hR))

/-- `k ≥ 1` when `dim V > 0`: the stopping condition fails at `T₀ = 0`. -/
theorem one_le_greedyStop (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) (hd : 0 < Module.finrank K V) : 1 ≤ greedyStop U := by
  rcases Nat.eq_zero_or_pos (greedyStop U) with hk | hk
  · have h1 := greedyStop_spec U h0 hR
    rw [hk, greedySpan_zero, finrank_bot] at h1
    omega
  · omega

/-! ### The bound (34) -/

/-- **Summing the increments.** If `δ = 0`, then `j R ≤ 2m dim T_j` for every `j ≤ k`. -/
theorem mul_totalRank_le_finrank_greedySpan (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    {j : ℕ} (hj : j ≤ greedyStop U) :
    j * totalRank U ≤ 2 * Fintype.card ι * Module.finrank K ↥(greedySpan U j) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | succ j ih =>
    have hjk : j < greedyStop U := by omega
    have h1 := ih hjk.le
    have h2 := totalRank_add_le_finrank_greedySpan_succ U h0 (lt_of_lt_greedyStop U hjk)
    rw [add_one_mul]
    omega

/-- **Eq. (34), product form.** If `δ = 0` and `dim V > 0`, the stopping index satisfies
`(k − 1) R < d m`: summing the increments gives `(k − 1) R / (2m) ≤ dim T_{k−1} < d / 2`. -/
theorem greedyStop_sub_one_mul_lt (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hd : 0 < Module.finrank K V) :
    (greedyStop U - 1) * totalRank U < Module.finrank K V * Fintype.card ι := by
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  rcases Nat.eq_zero_or_pos (greedyStop U) with hk | hk
  · rw [hk, Nat.zero_sub, Nat.zero_mul]
    exact Nat.mul_pos hd hm
  · have hlt : greedyStop U - 1 < greedyStop U := Nat.sub_lt hk Nat.one_pos
    have h1 := mul_totalRank_le_finrank_greedySpan U h0 hlt.le
    have h2 := lt_of_lt_greedyStop U hlt
    calc (greedyStop U - 1) * totalRank U
        ≤ 2 * Fintype.card ι * Module.finrank K ↥(greedySpan U (greedyStop U - 1)) := h1
      _ = Fintype.card ι * (2 * Module.finrank K ↥(greedySpan U (greedyStop U - 1))) := by ring
      _ < Fintype.card ι * Module.finrank K V := mul_lt_mul_of_pos_left h2 hm
      _ = Module.finrank K V * Fintype.card ι := Nat.mul_comm _ _

/-- **Eq. (34).** If `δ = 0` and `R > 0`, the stopping index satisfies `k ≤ ⌈d m / R⌉`. -/
theorem greedyStop_le_ceil (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) :
    greedyStop U ≤ ⌈(Module.finrank K V * Fintype.card ι : ℚ) / totalRank U⌉₊ := by
  rcases Nat.eq_zero_or_pos (greedyStop U) with hk | hk
  · rw [hk]
    exact Nat.zero_le _
  · have hd : 0 < Module.finrank K V := by
      have := lt_of_lt_greedyStop U (Nat.sub_lt hk Nat.one_pos)
      omega
    have h := greedyStop_sub_one_mul_lt U h0 hd
    have hRq : (0 : ℚ) < totalRank U := by exact_mod_cast hR
    have hlt : ((greedyStop U - 1 : ℕ) : ℚ) <
        (Module.finrank K V * Fintype.card ι : ℚ) / totalRank U := by
      rw [lt_div_iff₀ hRq]
      exact_mod_cast h
    have := Nat.lt_ceil.mpr hlt
    omega

/-! ### Distinct pivots -/

/-- **Distinct pivots.** If `δ = 0` and `R > 0`, the indices chosen before the stopping index are
pairwise distinct: an index chosen a second time adds nothing to the span, whereas every step
before termination raises the dimension. -/
theorem greedyIndex_injOn (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) : Set.InjOn (greedyIndex U) (Set.Iio (greedyStop U)) := by
  have key : ∀ {j j' : ℕ}, j < j' → j' < greedyStop U → greedyIndex U j ≠ greedyIndex U j' := by
    intro j j' hjj' hj' heq
    have hle : U (greedyIndex U j') ≤ greedySpan U j' := by
      rw [← heq]
      exact le_greedySpan_of_lt U hjj'
    have hstall : greedySpan U (j' + 1) = greedySpan U j' := by
      rw [greedySpan_succ]
      exact sup_eq_left.mpr hle
    have hlt := finrank_greedySpan_lt_succ U h0 hR (lt_of_lt_greedyStop U hj')
    rw [hstall] at hlt
    exact lt_irrefl _ hlt
  intro j hj j' hj' heq
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd heq (key h hj')
  · exact h
  · exact absurd heq.symm (key h hj)

/-- `k ≤ m`: the stopping index is at most the number of indices, since the chosen indices are
distinct. -/
theorem greedyStop_le_card (U : ι → Submodule K V) (h0 : dichotomyMax U = 0)
    (hR : 0 < totalRank U) : greedyStop U ≤ Fintype.card ι := by
  have hinj : ((Finset.range (greedyStop U) : Finset ℕ) : Set ℕ).InjOn (greedyIndex U) := by
    rw [Finset.coe_range]
    exact greedyIndex_injOn U h0 hR
  have h := Finset.card_le_card_of_injOn (s := Finset.range (greedyStop U))
    (t := (Finset.univ : Finset ι)) (greedyIndex U) (by intro j _; simp) hinj
  rwa [Finset.card_range, Finset.card_univ] at h

end Increments

/-! ### Transport along isomorphisms of indexed families -/

section Transport

variable {V' : Type*} [AddCommGroup V'] [Module K V'] {ι' : Type*}

omit [Fintype ι] [Nonempty ι] in
/-- **Transport of tuple spans.** Let a linear equivalence `e : V ≃ V'` and a reindexing
`σ : ι ≃ ι'` carry the family `U` to `U'`, i.e. `e (U i) = U' (σ i)` for all `i`. Then for every
tuple `w = (w₁, …, w_k)` of indices, `e` carries `Σᵢ U_{wᵢ}` onto `Σᵢ U'_{σ wᵢ}`. -/
theorem map_iSup_eq (U : ι → Submodule K V) (U' : ι' → Submodule K V') (e : V ≃ₗ[K] V')
    (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) {k : ℕ} (w : Fin k → ι) :
    (⨆ i, U (w i)).map (e : V →ₗ[K] V') = ⨆ i, U' (σ (w i)) := by
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => hU (w i)

omit [Fintype ι] [Nonempty ι] in
/-- Under the hypotheses of `map_iSup_eq`, the sums over corresponding tuples have equal
dimension. -/
theorem finrank_iSup_eq_of_map_eq (U : ι → Submodule K V) (U' : ι' → Submodule K V')
    (e : V ≃ₗ[K] V') (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) {k : ℕ}
    (w : Fin k → ι) :
    Module.finrank K ↥(⨆ i, U' (σ (w i))) = Module.finrank K ↥(⨆ i, U (w i)) := by
  rw [← map_iSup_eq U U' e σ hU w, LinearEquiv.finrank_map_eq]

/-- Under the hypotheses of `map_iSup_eq`, the greedy span `T_j` is carried onto the sum of the
target members indexed by the images `σ z₁, …, σ z_j` of the chosen indices. -/
theorem map_greedySpan_eq (U : ι → Submodule K V) (U' : ι' → Submodule K V') (e : V ≃ₗ[K] V')
    (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) (j : ℕ) :
    (greedySpan U j).map (e : V →ₗ[K] V') = ⨆ i : Fin j, U' (σ (greedyIndex U i)) := by
  rw [greedySpan_eq_iSup]
  exact map_iSup_eq U U' e σ hU fun i : Fin j => greedyIndex U i

/-- Under the hypotheses of `map_iSup_eq`, the target sum indexed by the images of the chosen
indices has the dimension of `T_j`. -/
theorem finrank_iSup_greedyIndex_eq (U : ι → Submodule K V) (U' : ι' → Submodule K V')
    (e : V ≃ₗ[K] V') (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) (j : ℕ) :
    Module.finrank K ↥(⨆ i : Fin j, U' (σ (greedyIndex U i))) =
      Module.finrank K ↥(greedySpan U j) := by
  rw [← map_greedySpan_eq U U' e σ hU j, LinearEquiv.finrank_map_eq]

end Transport

end SingleExponentialLIP

end
