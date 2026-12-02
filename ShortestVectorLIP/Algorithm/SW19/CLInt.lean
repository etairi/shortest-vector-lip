import ShortestVectorLIP.Algorithm.SW19.CLDiag

/-!
# [SW19, Lemma 8]: CL_Int, canonical labelings of pairs of labeling cosets (M9, F4)

The canonical labeling of a pair `(Θτ, Δρ)` of labeling cosets ([SW19], arXiv:1806.07466v2,
Problem 6 and Lemma 8, pp. 10–11), by reduction to CL_Match on the diagonal matching:

"Let `Ṽ := {ṽ₁, …, ṽ_{|V|}}` be a set of size `|V|` disjoint from `V`. [...] Define `U := Ṽ ⊔ V`.
Let `Δ_Uρ_U ≤ Label(U)` be the labeling coset on `U` obtained by `Θτ` acting on `Ṽ` and `Δρ` acting
on `V`. [...] Define a matching `M := {(ṽᵢ, vᵢ) | i ∈ {1, …, |V|}}` by pairing corresponding
vertices. Define `Λ_U := CL_Match(M, Δ_Uρ_U)`. We claim that `Λ := Λ_U↓V` defines a canonical
labeling for `(Θτ, Δρ)` where `↓` denotes the induced labeling coset."

In Lean (`Algorithm/SW19/Basic.lean`): `U = Fin (N + N)`, `V` the first block (`Fin.castAdd`), `Ṽ`
the second (`Fin.natAdd`); `Δ_Uρ_U` is `double T D` (`DoubleSpec`, stage F1:
`{sumPerm (λ, γ) | λ ∈ Δρ, γ ∈ Θτ}`); `M = diag(V)` is `diagEmb Finset.univ`.

## The induced labeling coset

For a labeling coset `Δρ` of `U` whose group stabilizes `V`, [SW19, Sec. 3] defines
`(Δρ)↓V := (Δρ)|_V κ` with `κ` the order-preserving bijection from `ρ(V)` onto `{1, …, |V|}`.
Here `induceV σ` is the permutation `a ↦ rank of σ(v_a) in σ(V)` of `Fin N` (for every
`σ : Perm (Fin (N + N))`; computable, the inverse by search, `Fintype.bijInv`), and
`inducedV C = (induceV C.1, C.2.map induceV)`. On permutations preserving `V` (`blockStab N`),
`induceV` is the restriction to `V` and a homomorphism (`induceV_mul_of_mem`), and
`induceV (u * τ) = induceV u * induceV τ` for every `u` (`κ` depends only on the image `u(V)`).
Hence `inducedV C` is exactly `{induceV u | u ∈ C}` (`mem_inducedV_iff`).

## Main definitions

* `clInt double N diagF T D = inducedV (diagF Finset.univ (double T D))`: CL_Int on `Fin N`, with
  one call of CL_Diag on `Fin (N + N)` (`intCalls`).

## Main results

* `intStepSpec_clInt`: **Lemma 8**, `IntStepSpec (clInt double)` from `DoubleSpec double`.
* `mem_clInt_iff`: `CL_Int(Θτ, Δρ) = {u↓V | u ∈ CL_Diag(V, Δ_Uρ_U)}` for a correct CL_Diag.
* `mem_group_double_iff`, `mem_aut_double_iff`: the group of `Δ_Uρ_U` is `sumPerm (Δ × Θ)`, and the
  automorphisms of `(M, Δ_Uρ_U)` are the `sumPerm (δ, δ)` with `δ ∈ Θ ∩ Δ` ([SW19]'s
  `(Aut(M) ∩ Δ_U)|_V = Θ ∩ Δ`).
* `clInt_congr`, `intCalls_valid`, `length_intCalls`, `intCalls_measure_le`: CL_Int reads CL_Diag
  only at `(V, Δ_Uρ_U)`, a valid request of measure at most `2^{6N} (N + 1)²`;
  `length_clInt_gens`: the output has as many generators as the answer of CL_Diag.

## Notes on [SW19]

(CL1) holds because relabeling `(Θτ, Δρ)` by `φ` relabels `(M, Δ_Uρ_U)` by `φ_U = sumPerm (φ, φ)`
(`isoBy_pair_double`), and `induceV (u φ_U⁻¹) = induceV u φ⁻¹`. (CL2) is [SW19]'s argument: an
automorphism `sumPerm (δ, θ)` of `M` has `θ = δ`. No gap was found.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLInt

/-! ### Ranks -/

section Rank

variable {M : ℕ}

/-- The rank of `y` in `Y`: the number of elements of `Y` below `y`. On `Y` it is the
order-preserving bijection `Y → {0, …, |Y| - 1}` ([SW19, Sec. 3]'s `κ`). -/
def rankIn (Y : Finset (Fin M)) (y : Fin M) : ℕ :=
  (Y.filter (· < y)).card

/-- The rank of an element of `Y` is below `|Y|`. -/
theorem rankIn_lt_card {Y : Finset (Fin M)} {y : Fin M} (hy : y ∈ Y) : rankIn Y y < Y.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨y, hy, lt_irrefl y⟩)

/-- The rank is strictly monotone on `Y`. -/
theorem rankIn_lt_rankIn {Y : Finset (Fin M)} {y y' : Fin M} (hy : y ∈ Y) (h : y < y') :
    rankIn Y y < rankIn Y y' := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun e => ?_⟩)
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩
  · have hmem : y ∈ Y.filter (· < y') := Finset.mem_filter.2 ⟨hy, h⟩
    rw [← e, Finset.mem_filter] at hmem
    exact lt_irrefl y hmem.2

/-- The rank is injective on `Y`. -/
theorem eq_of_rankIn_eq {Y : Finset (Fin M)} {y y' : Fin M} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h : rankIn Y y = rankIn Y y') : y = y' := by
  rcases lt_trichotomy y y' with hlt | heq | hgt
  · exact absurd h (rankIn_lt_rankIn hy hlt).ne
  · exact heq
  · exact absurd h (rankIn_lt_rankIn hy' hgt).ne'

end Rank

/-! ### The induced labeling `σ↓V` -/

section Induce

variable {N : ℕ}

/-- `v_a` lies in the first block. -/
theorem castAdd_mem_blockV (a : Fin N) : Fin.castAdd N a ∈ liftV (Finset.univ : Finset (Fin N)) :=
  CLDiag.castAdd_mem_liftV.2 (Finset.mem_univ a)

/-- The first block has `N` points. -/
theorem card_blockV : (liftV (Finset.univ : Finset (Fin N))).card = N := by
  rw [CLDiag.card_liftV, Finset.card_univ, Fintype.card_fin]

/-- `σ(v_a)` lies in `σ(V)`. -/
theorem apply_castAdd_mem_map (σ : Perm (Fin (N + N))) (a : Fin N) :
    σ (Fin.castAdd N a) ∈ (liftV (Finset.univ : Finset (Fin N))).map σ.toEmbedding := by
  rw [mem_map_perm, perm_inv_apply_apply]
  exact castAdd_mem_blockV a

/-- The rank of `v_b` in the first block is `b`. -/
theorem rankIn_blockV (b : Fin N) :
    rankIn (liftV (Finset.univ : Finset (Fin N))) (Fin.castAdd N b) = b := by
  unfold rankIn liftV
  rw [Finset.filter_map, Finset.card_map]
  have e : Finset.univ.filter ((· < Fin.castAdd N b) ∘ Fin.castAddEmb N) = Finset.Iio b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Fin.castAddEmb_apply, Finset.mem_Iio]
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
  rw [e, Fin.card_Iio]

/-- The function underlying `induceV σ`: `a ↦` the rank of `σ(v_a)` in `σ(V)`. -/
def induceFun (σ : Perm (Fin (N + N))) (a : Fin N) : Fin N :=
  ⟨rankIn ((liftV Finset.univ).map σ.toEmbedding) (σ (Fin.castAdd N a)), by
    have h := rankIn_lt_card (apply_castAdd_mem_map σ a)
    rwa [Finset.card_map, card_blockV] at h⟩

/-- The induced labeling is injective. -/
theorem induceFun_injective (σ : Perm (Fin (N + N))) : Function.Injective (induceFun σ) := by
  intro a b h
  have h' : rankIn ((liftV Finset.univ).map σ.toEmbedding) (σ (Fin.castAdd N a)) =
      rankIn ((liftV Finset.univ).map σ.toEmbedding) (σ (Fin.castAdd N b)) :=
    congrArg Fin.val h
  exact Fin.castAdd_inj.1 (σ.injective (eq_of_rankIn_eq (apply_castAdd_mem_map σ a)
    (apply_castAdd_mem_map σ b) h'))

/-- The induced labeling is bijective. -/
theorem induceFun_bijective (σ : Perm (Fin (N + N))) : Function.Bijective (induceFun σ) :=
  ⟨induceFun_injective σ, Finite.injective_iff_surjective.1 (induceFun_injective σ)⟩

/-- **The induced labeling** `σ↓V` ([SW19, Sec. 3]: `(Δρ)↓A = (Δρ)|_A κ`): the permutation
`a ↦ rank of σ(v_a) in σ(V)` of `Fin N` (the inverse by search). -/
def induceV (σ : Perm (Fin (N + N))) : Perm (Fin N) where
  toFun := induceFun σ
  invFun := Fintype.bijInv (induceFun_bijective σ)
  left_inv := Fintype.leftInverse_bijInv (induceFun_bijective σ)
  right_inv := Fintype.rightInverse_bijInv (induceFun_bijective σ)

/-- The value of the induced labeling: the rank of `σ(v_a)` in `σ(V)`. -/
theorem val_induceV_apply (σ : Perm (Fin (N + N))) (a : Fin N) :
    (induceV σ a : ℕ) = rankIn ((liftV Finset.univ).map σ.toEmbedding) (σ (Fin.castAdd N a)) :=
  rfl

/-- The permutations of `Fin (N + N)` mapping the first block `V` onto itself. -/
def blockStab (N : ℕ) : Subgroup (Perm (Fin (N + N))) where
  carrier := {τ | (liftV (Finset.univ : Finset (Fin N))).map τ.toEmbedding = liftV Finset.univ}
  mul_mem' {σ τ} hσ hτ := by
    have hσ' : (liftV (Finset.univ : Finset (Fin N))).map σ.toEmbedding = liftV Finset.univ := hσ
    have hτ' : (liftV (Finset.univ : Finset (Fin N))).map τ.toEmbedding = liftV Finset.univ := hτ
    show (liftV (Finset.univ : Finset (Fin N))).map (σ * τ).toEmbedding = liftV Finset.univ
    rw [map_perm_mul, hτ', hσ']
  one_mem' := map_perm_one _
  inv_mem' {σ} hσ := map_perm_inv_of_map_eq hσ

/-- Membership in the stabilizer of the first block. -/
theorem mem_blockStab {τ : Perm (Fin (N + N))} :
    τ ∈ blockStab N ↔
      (liftV (Finset.univ : Finset (Fin N))).map τ.toEmbedding = liftV Finset.univ :=
  Iff.rfl

/-- On a permutation preserving `V`, `induceV` is the restriction to `V`. -/
theorem castAdd_induceV {τ : Perm (Fin (N + N))} (hτ : τ ∈ blockStab N) (a : Fin N) :
    Fin.castAdd N (induceV τ a) = τ (Fin.castAdd N a) := by
  have hmem : τ (Fin.castAdd N a) ∈ liftV (Finset.univ : Finset (Fin N)) := by
    rw [← mem_blockStab.1 hτ]
    exact apply_castAdd_mem_map τ a
  obtain ⟨b, -, hb⟩ := CLDiag.mem_liftV.1 hmem
  have hval : (induceV τ a : ℕ) = b := by
    rw [val_induceV_apply, ← hb, mem_blockStab.1 hτ, rankIn_blockV]
  rw [← hb, Fin.castAdd_inj]
  exact Fin.ext hval

/-- **`κ` depends only on the image of `V`**: composing with a permutation preserving `V` on the
right composes the induced labelings. -/
theorem induceV_mul_of_mem (σ : Perm (Fin (N + N))) {τ : Perm (Fin (N + N))}
    (hτ : τ ∈ blockStab N) : induceV (σ * τ) = induceV σ * induceV τ := by
  refine Equiv.ext fun a => Fin.ext ?_
  rw [Perm.mul_apply, val_induceV_apply, val_induceV_apply, map_perm_mul, mem_blockStab.1 hτ,
    Perm.mul_apply, ← castAdd_induceV hτ a]

/-- The identity induces the identity. -/
theorem induceV_one : induceV (1 : Perm (Fin (N + N))) = 1 := by
  refine Equiv.ext fun a => ?_
  have h := castAdd_induceV (one_mem (blockStab N)) a
  rw [Perm.one_apply] at h ⊢
  exact Fin.castAdd_inj.1 h

/-- On the stabilizer of `V`, `induceV` commutes with inverses. -/
theorem induceV_inv_of_mem {τ : Perm (Fin (N + N))} (hτ : τ ∈ blockStab N) :
    induceV τ⁻¹ = (induceV τ)⁻¹ := by
  have h := induceV_mul_of_mem τ⁻¹ hτ
  rw [inv_mul_cancel, induceV_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- Block permutations preserve the first block. -/
theorem sumPerm_mem_blockStab (x : Perm (Fin N) × Perm (Fin N)) :
    PermGroup.sumPerm N N x ∈ blockStab N := by
  rw [mem_blockStab]
  refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [Finset.card_map])
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
  obtain ⟨a, -, rfl⟩ := CLDiag.mem_liftV.1 hv
  rw [Equiv.toEmbedding_apply, PermGroup.sumPerm_castAdd]
  exact castAdd_mem_blockV _

/-- `induceV` of a block permutation is its first component. -/
theorem induceV_sumPerm (δ θ : Perm (Fin N)) : induceV (PermGroup.sumPerm N N (δ, θ)) = δ := by
  refine Equiv.ext fun a => ?_
  have h := castAdd_induceV (sumPerm_mem_blockStab (δ, θ)) a
  rw [PermGroup.sumPerm_castAdd] at h
  exact Fin.castAdd_inj.1 h

/-- **Generators**: for generators preserving `V`, the induced generators generate the image under
`induceV` of the generated group. -/
theorem mem_closureList_map_induceV {gs : List (Perm (Fin (N + N)))}
    (hgs : ∀ g ∈ gs, g ∈ blockStab N) {x : Perm (Fin N)} :
    x ∈ closureList (gs.map induceV) ↔ ∃ g ∈ closureList gs, induceV g = x := by
  have hle : closureList gs ≤ blockStab N := (Subgroup.closure_le _).2 fun g hg => hgs g hg
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact ⟨g, Subgroup.subset_closure hg, rfl⟩
    | one => exact ⟨1, one_mem _, induceV_one⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨g, hg, rfl⟩ := ihx
      obtain ⟨h, hh, rfl⟩ := ihy
      exact ⟨g * h, mul_mem hg hh, induceV_mul_of_mem g (hle hh)⟩
    | inv x _ ihx =>
      obtain ⟨g, hg, rfl⟩ := ihx
      exact ⟨g⁻¹, inv_mem hg, induceV_inv_of_mem (hle hg)⟩
  · rintro ⟨g, hg, rfl⟩
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact Subgroup.subset_closure (List.mem_map.2 ⟨g, hg, rfl⟩)
    | one => rw [induceV_one]; exact one_mem _
    | mul g h _ hh ihg ihh => rw [induceV_mul_of_mem g (hle hh)]; exact mul_mem ihg ihh
    | inv g hg ihg => rw [induceV_inv_of_mem (hle hg)]; exact inv_mem ihg

/-- **The induced labeling coset** `Λ↓V`: the induced representative and the induced generators. -/
def inducedV (C : LCoset (N + N)) : LCoset N :=
  (induceV C.1, C.2.map induceV)

/-- **`Λ↓V = {u↓V | u ∈ Λ}`** for a labeling coset whose generators preserve `V`. -/
theorem mem_inducedV_iff {C : LCoset (N + N)} (hC : ∀ g ∈ C.2, g ∈ blockStab N)
    (ℓ : Perm (Fin N)) : ℓ ∈ (inducedV C).carrier ↔ ∃ u ∈ C.carrier, induceV u = ℓ := by
  have hle : C.group ≤ blockStab N := (Subgroup.closure_le _).2 fun g hg => hC g hg
  show (induceV C.1)⁻¹ * ℓ ∈ closureList (C.2.map induceV) ↔ _
  rw [mem_closureList_map_induceV hC]
  constructor
  · rintro ⟨g, hg, hgl⟩
    refine ⟨C.1 * g, LCoset.mul_mem_carrier (LCoset.rep_mem C) hg, ?_⟩
    rw [induceV_mul_of_mem C.1 (hle hg), hgl, mul_inv_cancel_left]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨C.1⁻¹ * u, hu, ?_⟩
    have e : induceV u = induceV C.1 * induceV (C.1⁻¹ * u) := by
      rw [← induceV_mul_of_mem C.1 (hle hu), mul_inv_cancel_left]
    rw [e, inv_mul_cancel_left]

end Induce

/-! ### The doubled coset `Δ_Uρ_U` -/

section Double

variable {double : ∀ {N : ℕ}, LCoset N → LCoset N → LCoset (N + N)} {N : ℕ}

/-- The group of `Δ_Uρ_U` is `sumPerm (Δ × Θ)`. -/
theorem mem_group_double_iff (hdouble : DoubleSpec double) {T D : LCoset N}
    {σ : Perm (Fin (N + N))} :
    σ ∈ (double T D).group ↔ ∃ δ ∈ D.group, ∃ θ ∈ T.group, σ = PermGroup.sumPerm N N (δ, θ) := by
  obtain ⟨ℓ₀, hℓ₀, γ₀, hγ₀, h₀⟩ := (hdouble N T D (double T D).1).1 (LCoset.rep_mem _)
  constructor
  · intro hσ
    obtain ⟨ℓ, hℓ, γ, hγ, h⟩ := (hdouble N T D ((double T D).1 * σ)).1
      (LCoset.mul_mem_carrier (LCoset.rep_mem _) hσ)
    refine ⟨ℓ₀⁻¹ * ℓ, LCoset.inv_mul_mem_group hℓ₀ hℓ, γ₀⁻¹ * γ,
      LCoset.inv_mul_mem_group hγ₀ hγ, ?_⟩
    calc σ = (double T D).1⁻¹ * ((double T D).1 * σ) := by group
      _ = (PermGroup.sumPerm N N (ℓ₀, γ₀))⁻¹ * PermGroup.sumPerm N N (ℓ, γ) := by rw [h, ← h₀]
      _ = PermGroup.sumPerm N N (ℓ₀⁻¹ * ℓ, γ₀⁻¹ * γ) := by rw [← map_inv, ← map_mul]; rfl
  · rintro ⟨δ, hδ, θ, hθ, rfl⟩
    have hmem : (double T D).1 * PermGroup.sumPerm N N (δ, θ) ∈ (double T D).carrier := by
      refine (hdouble N T D _).2 ⟨ℓ₀ * δ, LCoset.mul_mem_carrier hℓ₀ hδ, γ₀ * θ,
        LCoset.mul_mem_carrier hγ₀ hθ, ?_⟩
      rw [h₀, ← map_mul]
      rfl
    have := LCoset.inv_mul_mem_group (LCoset.rep_mem _) hmem
    rwa [inv_mul_cancel_left] at this

/-- `(V, Δ_Uρ_U)` is a valid instance of CL_Diag: the group stabilizes both blocks. -/
theorem diagValid_double_of_spec (hdouble : DoubleSpec double) (T D : LCoset N) :
    diagValid Finset.univ (double T D) := by
  constructor
  · intro σ hσ b hb
    obtain ⟨δ, -, θ, -, rfl⟩ := (mem_group_double_iff hdouble).1 hσ
    rw [tildeV, Finset.mem_map] at hb ⊢
    obtain ⟨j, -, rfl⟩ := hb
    refine ⟨θ j, Finset.mem_univ _, ?_⟩
    rw [Fin.natAddEmb_apply, Fin.natAddEmb_apply, PermGroup.sumPerm_natAdd]
  · intro σ hσ b hb
    obtain ⟨δ, -, θ, -, rfl⟩ := (mem_group_double_iff hdouble).1 hσ
    obtain ⟨a, -, rfl⟩ := CLDiag.mem_liftV.1 hb
    rw [PermGroup.sumPerm_castAdd]
    exact castAdd_mem_blockV _

/-- **The automorphisms of `(M, Δ_Uρ_U)`** ([SW19, Lemma 8, (CL2)]): the `sumPerm (δ, δ)` with
`δ ∈ Θ ∩ Δ`. -/
theorem mem_aut_double_iff (hdouble : DoubleSpec double) {T D : LCoset N}
    (σ : Perm (Fin (N + N))) :
    σ ∈ HFObj.aut (HFObj.pair (diagEmb Finset.univ) (double T D).1 (double T D).2) ↔
      ∃ δ, δ ∈ T.group ∧ δ ∈ D.group ∧ σ = PermGroup.sumPerm N N (δ, δ) := by
  rw [mem_aut_pair_iff, mem_group_double_iff hdouble, CLDiag.isoBy_diagEmb_iff]
  constructor
  · rintro ⟨⟨-, hmatch⟩, δ, hδ, θ, hθ, rfl⟩
    have hθδ : θ = δ := by
      refine Equiv.ext fun a => ?_
      have h := hmatch a (Finset.mem_univ a) (δ a) (PermGroup.sumPerm_castAdd (δ, θ) a)
      rw [PermGroup.sumPerm_natAdd] at h
      exact (Fin.natAdd_inj N).1 h
    refine ⟨δ, hθδ ▸ hθ, hδ, ?_⟩
    rw [hθδ]
  · rintro ⟨δ, hδT, hδD, rfl⟩
    refine ⟨⟨mem_blockStab.1 (sumPerm_mem_blockStab _), fun a _ a' e => ?_⟩, δ, hδD, δ, hδT, rfl⟩
    rw [PermGroup.sumPerm_castAdd, Fin.castAdd_inj] at e
    rw [PermGroup.sumPerm_natAdd, ← e]

/-- **Relabeling the doubled coset**: if `Θ'τ' = (Θτ)^φ` and `Δ'ρ' = (Δρ)^φ`, then
`Δ'_Uρ'_U = (Δ_Uρ_U)^{φ_U}` with `φ_U = sumPerm (φ, φ)`. -/
theorem isoBy_double (hdouble : DoubleSpec double) {T T' D D' : LCoset N} {φ : Perm (Fin N)}
    (hT : HFObj.IsoBy φ T.obj T'.obj) (hD : HFObj.IsoBy φ D.obj D'.obj) :
    HFObj.IsoBy (PermGroup.sumPerm N N (φ, φ)) (double T D).obj (double T' D').obj := by
  rw [LCoset.isoBy_obj_iff] at hT hD
  refine LCoset.isoBy_obj_iff.2 fun u => ⟨fun hu => ?_, fun hu => ?_⟩
  · obtain ⟨ℓ, hℓ, γ, hγ, rfl⟩ := (hdouble N T' D' u).1 hu
    refine (hdouble N T D _).2 ⟨ℓ * φ, (hD ℓ).1 hℓ, γ * φ, (hT γ).1 hγ, ?_⟩
    rw [← map_mul]
    rfl
  · obtain ⟨ℓ, hℓ, γ, hγ, e⟩ := (hdouble N T D _).1 hu
    refine (hdouble N T' D' u).2 ⟨ℓ * φ⁻¹, (hD _).2 (by rwa [inv_mul_cancel_right]),
      γ * φ⁻¹, (hT _).2 (by rwa [inv_mul_cancel_right]), ?_⟩
    calc u = u * PermGroup.sumPerm N N (φ, φ) * (PermGroup.sumPerm N N (φ, φ))⁻¹ := by group
      _ = PermGroup.sumPerm N N (ℓ, γ) * (PermGroup.sumPerm N N (φ, φ))⁻¹ := by rw [e]
      _ = PermGroup.sumPerm N N (ℓ * φ⁻¹, γ * φ⁻¹) := by rw [← map_inv, ← map_mul]; rfl

/-- Relabeling `(Θτ, Δρ)` by `φ` relabels `(M, Δ_Uρ_U)` by `φ_U = sumPerm (φ, φ)` ([SW19]:
"we obtain `M^{φ_U}` instead of `M` and `φ_U⁻¹ Δ_Uρ_U` instead of `Δ_Uρ_U` for some `φ_U` with
`φ_U|_V = φ`"). -/
theorem isoBy_pair_double (hdouble : DoubleSpec double) {T T' D D' : LCoset N} {φ : Perm (Fin N)}
    (hT : HFObj.IsoBy φ T.obj T'.obj) (hD : HFObj.IsoBy φ D.obj D'.obj) :
    HFObj.IsoBy (PermGroup.sumPerm N N (φ, φ))
      (HFObj.pair (diagEmb Finset.univ) (double T D).1 (double T D).2)
      (HFObj.pair (diagEmb Finset.univ) (double T' D').1 (double T' D').2) := by
  refine isoBy_pair_iff.2 ⟨CLDiag.isoBy_diagEmb_iff.2
    ⟨mem_blockStab.1 (sumPerm_mem_blockStab _), fun a _ a' e => ?_⟩, isoBy_double hdouble hT hD⟩
  rw [PermGroup.sumPerm_castAdd, Fin.castAdd_inj] at e
  rw [PermGroup.sumPerm_natAdd, ← e]

end Double

end CLInt

/-! ### CL_Int -/

section Step

variable (double : ∀ {N : ℕ}, LCoset N → LCoset N → LCoset (N + N))

/-- **CL_Int** ([SW19, Lemma 8]) on `Fin N`: `Λ_U = CL_Diag(V, Δ_Uρ_U)` on `Fin (N + N)` with
`Δ_Uρ_U = double T D`, and `Λ = Λ_U↓V`. -/
def clInt (N : ℕ) (diagF : DiagFn N) (T D : LCoset N) : LCoset N :=
  CLInt.inducedV (diagF Finset.univ (double T D))

/-- **The call of CL_Diag** made by CL_Int at `(Θτ, Δρ)`: `(V, Δ_Uρ_U)`. -/
def intCalls (N : ℕ) (T D : LCoset N) : List (Finset (Fin N) × LCoset (N + N)) :=
  [(Finset.univ, double T D)]

end Step

section Correctness

variable {double : ∀ {N : ℕ}, LCoset N → LCoset N → LCoset (N + N)} {N : ℕ}

open CLInt in
/-- **The output of CL_Int, semantically**: if `diagF` canonizes the diagonal matchings, then
`CL_Int(Θτ, Δρ) = {u↓V | u ∈ CL_Diag(V, Δ_Uρ_U)}`. -/
theorem mem_clInt_iff (hdouble : DoubleSpec double) {diagF : DiagFn N}
    (hg : IsCL diagEmb diagValid diagF) (T D : LCoset N) (ℓ : Perm (Fin N)) :
    ℓ ∈ (clInt double N diagF T D).carrier ↔
      ∃ u ∈ (diagF Finset.univ (double T D)).carrier, induceV u = ℓ := by
  refine mem_inducedV_iff (fun g hg' => ?_) ℓ
  have hgrp : g ∈ (diagF Finset.univ (double T D)).group := Subgroup.subset_closure hg'
  rw [hg.group_eq (diagValid_double_of_spec hdouble T D), mem_aut_double_iff hdouble] at hgrp
  obtain ⟨δ, -, -, rfl⟩ := hgrp
  exact sumPerm_mem_blockStab _

open CLInt in
/-- **[SW19, Lemma 8]**: from a canonical labeling of the diagonal matchings over `Fin (N + N)`,
CL_Int is a canonical labeling of the pairs `(Θτ, Δρ)` (`CL_Int(Θτ, Δρ) = (Θ ∩ Δ) π`). Proved from
`DoubleSpec` alone. -/
theorem intStepSpec_clInt (hdouble : DoubleSpec double) : IntStepSpec (clInt double) := by
  intro N diagF hg
  have hval : ∀ T D : LCoset N, diagValid Finset.univ (double T D) :=
    diagValid_double_of_spec hdouble
  refine ⟨fun φ T T' D D' _ _ h ℓ => ?_, fun T D _ => ?_⟩
  · obtain ⟨hT, hD⟩ := isoBy_pair_iff.1 h
    have hU := hg.iso_invariant _ _ _ _ _ (hval T D) (hval T' D')
      (isoBy_pair_double hdouble hT hD)
    rw [mem_clInt_iff hdouble hg, mem_clInt_iff hdouble hg]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u * (PermGroup.sumPerm N N (φ, φ))⁻¹, (hU u).1 hu, ?_⟩
      rw [induceV_mul_of_mem u (inv_mem (sumPerm_mem_blockStab _)),
        induceV_inv_of_mem (sumPerm_mem_blockStab _), induceV_sumPerm]
    · rintro ⟨u, hu, hul⟩
      refine ⟨u * PermGroup.sumPerm N N (φ, φ), (hU _).2 (by rwa [mul_inv_cancel_right]), ?_⟩
      rw [induceV_mul_of_mem u (sumPerm_mem_blockStab _), hul, induceV_sumPerm,
        inv_mul_cancel_right]
  · obtain ⟨π, hπ, hπ'⟩ := hg.aut_coset _ _ (hval T D)
    refine ⟨induceV π, (mem_clInt_iff hdouble hg T D _).2 ⟨π, hπ, rfl⟩, fun ℓ => ?_⟩
    rw [mem_clInt_iff hdouble hg, mem_aut_pair_iff, intEmb, LCoset.isoBy_obj_self_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨δ, hδT, hδD, e⟩ := (mem_aut_double_iff hdouble _).1 ((hπ' u).1 hu)
      have hu' : u = π * PermGroup.sumPerm N N (δ, δ) := by
        rw [← e, mul_inv_cancel_left]
      rw [hu', induceV_mul_of_mem π (sumPerm_mem_blockStab _), induceV_sumPerm,
        inv_mul_cancel_left]
      exact ⟨hδT, hδD⟩
    · rintro ⟨hT', hD'⟩
      refine ⟨π * PermGroup.sumPerm N N ((induceV π)⁻¹ * ℓ, (induceV π)⁻¹ * ℓ),
        (hπ' _).2 ?_, ?_⟩
      · rw [inv_mul_cancel_left]
        exact (mem_aut_double_iff hdouble _).2 ⟨_, hT', hD', rfl⟩
      · rw [induceV_mul_of_mem π (sumPerm_mem_blockStab _), induceV_sumPerm,
          mul_inv_cancel_left]

/-! ### The call of CL_Diag (for stages F7, F8) -/

/-- **CL_Int reads CL_Diag only at its request** `(V, Δ_Uρ_U)` (the obligation `hguard` of
`fuelRec_eq_of_fix`). -/
theorem clInt_congr {diagF diagF' : DiagFn N} {T D : LCoset N}
    (h : ∀ r ∈ intCalls double N T D, diagF r.1 r.2 = diagF' r.1 r.2) :
    clInt double N diagF T D = clInt double N diagF' T D := by
  have h₁ := h (Finset.univ, double T D) List.mem_cons_self
  dsimp only at h₁
  rw [clInt, clInt, h₁]

/-- **The generators of CL_Int** are the induced generators of the answer of CL_Diag (for stage F8;
no new group is computed). -/
theorem length_clInt_gens (diagF : DiagFn N) (T D : LCoset N) :
    (clInt double N diagF T D).2.length = (diagF Finset.univ (double T D)).2.length := by
  show ((diagF Finset.univ (double T D)).2.map CLInt.induceV).length = _
  rw [List.length_map]

/-- **One call of CL_Diag** per step of CL_Int. -/
theorem length_intCalls (T D : LCoset N) : (intCalls double N T D).length = 1 :=
  rfl

/-- The request of CL_Int is a valid request of CL_Diag. -/
theorem intCalls_valid (hdouble : DoubleSpec double) (T D : LCoset N) :
    ∀ r ∈ intCalls double N T D, diagValid r.1 r.2 := by
  intro r hr
  rw [intCalls, List.mem_singleton] at hr
  subst hr
  exact CLInt.diagValid_double_of_spec hdouble T D

/-- The request of CL_Int has measure at most `2^{6N} (N + 1)²`. -/
theorem intCalls_measure_le (hdouble : DoubleSpec double) (T D : LCoset N) :
    ∀ r ∈ intCalls double N T D, diagMeasure N r.1 r.2 ≤ 2 ^ (6 * N) * (N + 1) ^ 2 := by
  intro r hr
  have h := diagMeasure_le_of_valid (intCalls_valid hdouble T D r hr)
  rw [intCalls, List.mem_singleton] at hr
  subst hr
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end Correctness

end ShortestVectorLIP.Algorithm.SW19
