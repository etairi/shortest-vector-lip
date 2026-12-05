import ShortestVectorLIP.Groups.Degree.HeisenbergCover

/-!
# Torus elements for the twisted groups: root groups and the Heisenberg lemma with a torus
normalizing only the center (M10 data plan §4, work package D3)

Classification-free tools for the degree bounds of the twisted groups of Lie type
(`docs/notes/M10-data-plan.md`, §4, rows `²A_r`, `²D_r`, `³D₄`, `²E₆`, `²B₂`, `²G₂`, `²F₄`).

* **(R) from one torus element** (`orderOf_le_finrank_of_root_conj_of_cover`): if `g` scales an
  additive family `z : F → X` of `p`-elements by a unit `κ` (`g * z t * g⁻¹ = z (κ * t)`) and
  `z t₀ ≠ 1`, then every faithful representation of every central extension of `X` whose kernel
  has order prime to `p` has dimension at least `orderOf κ`; the powers of `g` are the torus
  elements of `card_le_finrank_of_root_torus_of_cover` (`Groups/Degree/HeisenbergCover.lean`).
* **The Heisenberg lemma with a torus normalizing only the center**
  (`card_mul_prod_card_le_finrank_of_heisenberg_center_torus`, and `…_of_cover` for central
  extensions of order prime to `p`). The torus option of the toolkit's Heisenberg lemma
  (`card_mul_prod_card_le_finrank_of_heisenberg_torus`, T2) needs the torus elements to normalize
  the abelian group `⟨z, x⟩`. For the unitary groups in odd dimension this fails for odd `q`: the
  middle root group is a Heisenberg group `q^{1+2}` cut by an `F_q`-line, and no diagonal torus
  element scaling the center by a non-square preserves that line. Here the torus elements need only
  scale the center `z`: the vectors `ρ (h l) (ρ (y b) v)` lie in the joint eigenspaces of the
  `z t` for the characters `t ↦ ψ (c l * t)`, which are independent for distinct `l`
  (`card_mul_card_le_finrank_of_eigen`), and for fixed `l` they are independent by the Heisenberg
  argument (`exists_linearIndependent_eigen_of_heisenberg_pairs`).

The pairs are indexed by an arbitrary finite type `ι` (the toolkit uses `Fin n`), so that pairs
of different types (for the unitary groups: root groups over `F_{q²}` and the middle pair over
`F_q`) can be combined.

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T1, T2), §4.
-/

namespace ShortestVectorLIP.Degree

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-! ## Root groups scaled by one element -/

section RootGroup

variable {G F : Type*} [Group G] [Field F]

/-- Powers of an element scaling an additive family: if `g * z t * g⁻¹ = z (κ * t)`, then
`g ^ k * z t * (g ^ k)⁻¹ = z (κ ^ k * t)`. -/
theorem pow_mul_mul_inv_pow_eq_of_conj {z : F → G} {g : G} {κ : Fˣ}
    (hg : ∀ t, g * z t * g⁻¹ = z (κ * t)) (k : ℕ) (t : F) :
    g ^ k * z t * (g ^ k)⁻¹ = z (((κ ^ k : Fˣ) : F) * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show g ^ (k + 1) * z t * (g ^ (k + 1))⁻¹ = g * (g ^ k * z t * (g ^ k)⁻¹) * g⁻¹ by
      group, ih, hg, pow_succ', Units.val_mul, mul_assoc]

/-- An element moved by a conjugation is not central. -/
theorem not_mem_center_of_conj_ne {g u v : G} (hg : g * u * g⁻¹ = v) (hne : v ≠ u) :
    u ∉ Subgroup.center G := by
  intro hu
  apply hne
  rw [← hg, Subgroup.mem_center_iff.mp hu g, mul_inv_cancel_right]

end RootGroup

/-- **The root-group-and-torus bound from one torus element** (plan §4, configuration (R)): let
`π : L →* X` be a central extension of a finite group with kernel of order prime to `p`, and
`ρ` a faithful representation of `L`. If `z : F → X` is an additive family of `p`-elements with
`z t₀ ≠ 1` and `g * z t * g⁻¹ = z (κ * t)` for a unit `κ`, then `orderOf κ ≤ dim W`. -/
theorem orderOf_le_finrank_of_root_conj_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F : Type*} [Field F] (z : F → X) (hzp : ∀ t, IsPElement p (z t))
    (hz : ∀ s t, z (s + t) = z s * z t) {g : X} {κ : Fˣ}
    (hg : ∀ t, g * z t * g⁻¹ = z (κ * t)) {t₀ : F} (hz₀ : z t₀ ≠ 1) :
    orderOf κ ≤ finrank K W := by
  have key := card_le_finrank_of_root_torus_of_cover hπ ρ hρ z
    (fun k : Fin (orderOf κ) => (g ^ (k : ℕ))⁻¹) (fun k => ((κ ^ (k : ℕ) : Fˣ) : F)) hzp hz
    (fun i j hij => Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (Units.ext hij)))
    (fun _ => Units.ne_zero _)
    (fun k t => by rw [inv_inv]; exact pow_mul_mul_inv_pow_eq_of_conj hg k t) hz₀
  simpa using key

/-! ## Independent joint eigenspaces -/

/-- **Families of common eigenvectors with distinct eigenvalue functions.** Let `f : A → End(W)`
be a commuting family, and for each `l : Λ` let `w l : N → W` be a linearly independent family of
common eigenvectors of the `f a` with eigenvalues `e l a`, where `l ↦ e l` is injective. Then
`|Λ| · |N| ≤ dim W`: the joint (generalized) eigenspaces of the `e l` are independent. -/
theorem card_mul_card_le_finrank_of_eigen [FiniteDimensional K W] {A Λ N : Type*} [Finite Λ]
    [Finite N] (f : A → Module.End K W) (hcomm : ∀ a b, Commute (f a) (f b))
    (e : Λ → A → K) (he : Function.Injective e) (w : Λ → N → W)
    (hw : ∀ l, LinearIndependent K (w l)) (hwe : ∀ l b a, f a (w l b) = e l a • w l b) :
    Nat.card Λ * Nat.card N ≤ finrank K W := by
  classical
  have := Fintype.ofFinite Λ
  set E : Λ → Submodule K W := fun l => ⨅ a, (f a).maxGenEigenspace (e l a) with hE
  have hind : iSupIndep E :=
    (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)).comp he
  have hmem : ∀ l b, w l b ∈ E l := fun l b =>
    (Submodule.mem_iInf _).mpr fun a => Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.mpr (hwe l b a))
  have hle : ∀ l, Nat.card N ≤ finrank K (E l) := fun l =>
    natCard_le_finrank_of_linearIndependent
      (LinearIndependent.of_comp (E l).subtype (v := fun b => (⟨w l b, hmem l b⟩ : E l)) (hw l))
  calc Nat.card Λ * Nat.card N = ∑ _l : Λ, Nat.card N := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ l : Λ, finrank K (E l) := Finset.sum_le_sum fun l _ => hle l
    _ ≤ finrank K W := sum_finrank_le_of_iSupIndep hind Finset.univ

/-! ## The Heisenberg family of eigenvectors -/

section Heisenberg

variable {L : Type*} [Group L]

/-- **The Heisenberg family of eigenvectors** (toolkit T2 without torus, in the form of a family
of vectors). With `z`, `x`, `y`, `β` as in `card_le_finrank_of_heisenberg` and `ρ (z t₀) ≠ 1`,
there are a nowhere vanishing `ψ : F → K` with `ψ (s + t) = ψ s * ψ t` and `ψ t₀ ≠ 1`, and a
linearly independent family `w : N → W` of common eigenvectors of the `ρ (z t)` with eigenvalues
`ψ t`. -/
theorem exists_linearIndependent_eigen_of_heisenberg [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Finite L] (ρ : L →* (W ≃ₗ[K] W))
    {F M N : Type*} [Field F] [AddCommGroup N]
    (z : F → L) (x : M → L) (y : N → L) (β : M → N →+ F)
    (hz : ∀ s t, z (s + t) = z s * z t)
    (hzx : ∀ t a, z t * x a = x a * z t) (hxx : ∀ a a', x a * x a' = x a' * x a)
    (hyz : ∀ b t, y b * z t = z t * y b)
    (hyx : ∀ b a, y b * x a * (y b)⁻¹ = x a * z (β a b))
    (hβ : ∀ b, b ≠ 0 → Function.Surjective fun a => β a b)
    {t₀ : F} (hρz : ρ (z t₀) ≠ 1) :
    ∃ (ψ : F → K) (w : N → W), LinearIndependent K w ∧ (∀ s t, ψ (s + t) = ψ s * ψ t) ∧
      (∀ t, ψ t ≠ 0) ∧ ψ t₀ ≠ 1 ∧ ∀ b t, ρ (z t) (w b) = ψ t • w b := by
  set S : Set L := Set.range z ∪ Set.range x with hS
  set U := Subgroup.closure S with hU
  have hz0 : z 0 = 1 := by
    have h1 := hz 0 0
    rw [add_zero] at h1
    exact left_eq_mul.mp h1
  have hzneg : ∀ t, z (-t) = (z t)⁻¹ := fun t => by
    rw [eq_inv_iff_mul_eq_one, ← hz, neg_add_cancel, hz0]
  have hzU : ∀ t, z t ∈ U := fun t => Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have hxU : ∀ a, x a ∈ U := fun a => Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  have hScomm : S.Pairwise Commute := by
    rintro _ (⟨s, rfl⟩ | ⟨a, rfl⟩) _ (⟨t, rfl⟩ | ⟨a', rfl⟩) _
    · change z s * z t = z t * z s
      rw [← hz, ← hz, add_comm]
    · exact hzx s a'
    · exact (hzx t a).symm
    · exact hxx a a'
  have hUcomm : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a := by
    have := Subgroup.isMulCommutative_closure hScomm
    intro a ha b hb
    exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : U) ⟨b, hb⟩)
  obtain ⟨χ, v, hv0, hv, hχ⟩ := exists_weight_ne_one ρ (U := (U : Set L)) hUcomm
    (fun u _ => isOfFinOrder_of_finite u) (hzU t₀) hρz
  have hv' : ∀ u ∈ U, ρ u v = χ u • v := hv
  have hmul : ∀ a ∈ U, ∀ b ∈ U, χ (a * b) = χ a * χ b := fun a ha b hb =>
    weight_mul ρ hv0 (hv' a ha) (hv' b hb) (hv' _ (U.mul_mem ha hb))
  have hne0 : ∀ u ∈ U, χ u ≠ 0 := fun u hu => weight_ne_zero ρ hv0 (hv' u hu)
  have hψadd : ∀ s t, χ (z (s + t)) = χ (z s) * χ (z t) := fun s t => by
    rw [hz]
    exact hmul _ (hzU s) _ (hzU t)
  have hyz' : ∀ b t, (y b)⁻¹ * z t * y b = z t := fun b t => by
    rw [mul_assoc, ← hyz, inv_mul_cancel_left]
  have hyx' : ∀ b a, (y b)⁻¹ * x a * y b = x a * z (-(β a b)) := by
    intro b a
    have h3 : (y b)⁻¹ * x a * y b * z (β a b) = x a := by
      calc (y b)⁻¹ * x a * y b * z (β a b) = (y b)⁻¹ * x a * (y b * z (β a b)) := by group
        _ = (y b)⁻¹ * x a * (z (β a b) * y b) := by rw [hyz]
        _ = (y b)⁻¹ * (x a * z (β a b)) * y b := by group
        _ = (y b)⁻¹ * (y b * x a * (y b)⁻¹) * y b := by rw [hyx]
        _ = x a := by group
    rw [hzneg, eq_mul_inv_iff_mul_eq]
    exact h3
  have hyU : ∀ b, ∀ u ∈ U, (y b)⁻¹ * u * y b ∈ U := by
    intro b u hu
    refine conj_mem_closure_of_forall (fun w hw => ?_) hu
    rcases hw with ⟨t, rfl⟩ | ⟨a, rfl⟩
    · rw [hyz']
      exact hzU t
    · rw [hyx']
      exact U.mul_mem (hxU a) (hzU _)
  refine ⟨fun t => χ (z t), fun b => ρ (y b) v, ?_, hψadd, fun t => hne0 _ (hzU t), hχ,
    fun b t => ?_⟩
  · refine linearIndependent_of_forall_eigen (fun u : U => repEnd ρ u) (fun b => ρ (y b) v)
      (fun b u => χ ((y b)⁻¹ * u * y b)) ?_
      (fun b h0 => hv0 ((LinearEquiv.map_eq_zero_iff (ρ (y b))).mp h0))
      (fun b u => rep_apply_conj_eigen ρ hv (hyU b u u.2))
    intro b b' hw
    by_contra hne
    have hbb : b - b' ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨a, ha⟩ := hβ (b - b') hbb (-t₀)
    have h1 : χ ((y b)⁻¹ * x a * y b) = χ ((y b')⁻¹ * x a * y b') := congrFun hw ⟨x a, hxU a⟩
    rw [hyx', hyx', hmul _ (hxU a) _ (hzU _), hmul _ (hxU a) _ (hzU _)] at h1
    have h2 := mul_left_cancel₀ (hne0 _ (hxU a)) h1
    have e : -(β a b) = -(β a b') + t₀ := by
      have hab : β a b = β a b' + β a (b - b') := by rw [map_sub]; ring
      simp only at ha
      rw [hab, ha]
      ring
    rw [e, hψadd] at h2
    apply hχ
    exact (mul_eq_left₀ (hne0 _ (hzU _))).mp h2
  · change ρ (z t) (ρ (y b) v) = χ (z t) • ρ (y b) v
    rw [rep_apply_conj_eigen ρ hv (s := y b) (u := z t) (by rw [hyz']; exact hzU t), hyz']

/-- **The Heisenberg family of eigenvectors for several pairs**, indexed by a finite type `ι`:
families `x i : M i → L`, `y i : N i → L` with `z` and all `x i` pairwise commuting, `y i`
commuting with `z` and with `x j` for `j ≠ i`, and
`y i b * x i a * (y i b)⁻¹ = x i a * z (β i a b)` with `a ↦ β i a b` surjective for `b ≠ 0`.
The conclusion of `exists_linearIndependent_eigen_of_heisenberg`, for the family indexed by
`∀ i, N i`. -/
theorem exists_linearIndependent_eigen_of_heisenberg_pairs [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Finite L] (ρ : L →* (W ≃ₗ[K] W))
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {M N : ι → Type*}
    [∀ i, AddCommGroup (N i)]
    (z : F → L) (x : ∀ i, M i → L) (y : ∀ i, N i → L) (β : ∀ i, M i → N i →+ F)
    (hz : ∀ s t, z (s + t) = z s * z t)
    (hzx : ∀ t i a, z t * x i a = x i a * z t)
    (hxx : ∀ i j a a', x i a * x j a' = x j a' * x i a)
    (hyz : ∀ i b t, y i b * z t = z t * y i b)
    (hyx : ∀ i j b a, j ≠ i → y j b * x i a = x i a * y j b)
    (hyxi : ∀ i b a, y i b * x i a * (y i b)⁻¹ = x i a * z (β i a b))
    (hβ : ∀ i b, b ≠ 0 → Function.Surjective fun a => β i a b)
    {t₀ : F} (hρz : ρ (z t₀) ≠ 1) :
    ∃ (ψ : F → K) (w : (∀ i, N i) → W), LinearIndependent K w ∧
      (∀ s t, ψ (s + t) = ψ s * ψ t) ∧ (∀ t, ψ t ≠ 0) ∧ ψ t₀ ≠ 1 ∧
      ∀ b t, ρ (z t) (w b) = ψ t • w b := by
  have hz0 : z 0 = 1 := by
    have h1 := hz 0 0
    rw [add_zero] at h1
    exact left_eq_mul.mp h1
  let x' : (Σ i, M i) → L := fun p => x p.1 p.2
  let y' : (∀ i, N i) → L := fun b => ((Finset.univ.toList).map fun j => y j (b j)).prod
  let β' : (Σ i, M i) → (∀ i, N i) →+ F :=
    fun p => (β p.1 p.2).comp (Pi.evalAddMonoidHom N p.1)
  have hy'z : ∀ b t, y' b * z t = z t * y' b := by
    intro b t
    refine (Commute.list_prod_left _ _ fun g hg => ?_).eq
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact hyz j (b j) t
  have hy'x : ∀ b p, y' b * x' p * (y' b)⁻¹ = x' p * z (β' p b) := by
    rintro b ⟨i, a⟩
    have h1 := list_prod_conj_eq z hz hz0 (x i a) (fun j => y j (b j))
      (fun j => if j = i then β i a (b i) else 0) (Finset.univ.toList)
      fun j _ => ⟨?_, hyz j (b j)⟩
    · change ((Finset.univ.toList).map fun j => y j (b j)).prod * x i a *
        (((Finset.univ.toList).map fun j => y j (b j)).prod)⁻¹ = x i a * z (β i a (b i))
      rw [h1, Finset.sum_map_toList]
      simp
    · by_cases hji : j = i
      · subst hji
        rw [ite_eq_left (rfl : j = j)]
        exact hyxi j (b j) a
      · rw [ite_eq_right hji, hz0, mul_one, hyx i j (b j) a hji, mul_inv_cancel_right]
  have hβ' : ∀ b, b ≠ 0 → Function.Surjective fun p => β' p b := by
    intro b hb t
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    obtain ⟨a, ha⟩ := hβ i (b i) hi t
    exact ⟨⟨i, a⟩, ha⟩
  exact exists_linearIndependent_eigen_of_heisenberg ρ z x' y' β' hz
    (fun t p => hzx t p.1 p.2) (fun p p' => hxx p.1 p'.1 p.2 p'.2) hy'z hy'x hβ' hρz

/-- **The Heisenberg lemma with a torus normalizing only the center.** Families `z`, `x i`,
`y i`, `β i` (`i` in a finite type `ι`, `N i` finite additive groups) as in
`exists_linearIndependent_eigen_of_heisenberg_pairs`, and elements `h l` (`l ∈ Λ`) with
`(h l)⁻¹ * z t * h l = z (c l * t)`, `c` injective. If `ρ (z t₀) ≠ 1`, then
`|Λ| · ∏ |N i| ≤ dim W`. Unlike the toolkit's torus option, the `h l` need not normalize the
`x i`. -/
theorem card_mul_prod_card_le_finrank_of_heisenberg_center_torus [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Finite L] (ρ : L →* (W ≃ₗ[K] W))
    {F Λ ι : Type*} [Field F] [Finite Λ] [Fintype ι] [DecidableEq ι] {M N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Finite (N i)]
    (z : F → L) (x : ∀ i, M i → L) (y : ∀ i, N i → L) (β : ∀ i, M i → N i →+ F)
    (h : Λ → L) (c : Λ → F)
    (hz : ∀ s t, z (s + t) = z s * z t)
    (hzx : ∀ t i a, z t * x i a = x i a * z t)
    (hxx : ∀ i j a a', x i a * x j a' = x j a' * x i a)
    (hyz : ∀ i b t, y i b * z t = z t * y i b)
    (hyx : ∀ i j b a, j ≠ i → y j b * x i a = x i a * y j b)
    (hyxi : ∀ i b a, y i b * x i a * (y i b)⁻¹ = x i a * z (β i a b))
    (hβ : ∀ i b, b ≠ 0 → Function.Surjective fun a => β i a b)
    (hc : Function.Injective c) (hhz : ∀ l t, (h l)⁻¹ * z t * h l = z (c l * t))
    {t₀ : F} (hρz : ρ (z t₀) ≠ 1) :
    Nat.card Λ * ∏ i, Nat.card (N i) ≤ finrank K W := by
  obtain ⟨ψ, w, hw, hψ, hψ0, hψ₀, hwz⟩ := exists_linearIndependent_eigen_of_heisenberg_pairs ρ z
    x y β hz hzx hxx hyz hyx hyxi hβ hρz
  have key := card_mul_card_le_finrank_of_eigen (fun t => repEnd ρ (z t))
    (fun s t => by
      change repEnd ρ (z s) * repEnd ρ (z t) = repEnd ρ (z t) * repEnd ρ (z s)
      rw [← map_mul, ← map_mul, ← hz, ← hz, add_comm])
    (fun l t => ψ (c l * t)) ?_ (fun l b => ρ (h l) (w b))
    (fun l => hw.map' (ρ (h l)).toLinearMap (LinearEquiv.ker _)) ?_
  · rwa [Nat.card_pi] at key
  · intro l l' hll
    by_contra hne
    have hcc : c l - c l' ≠ 0 := sub_ne_zero.mpr fun h' => hne (hc h')
    have h1 := congrFun hll ((c l - c l')⁻¹ * t₀)
    simp only at h1
    have e : c l * ((c l - c l')⁻¹ * t₀) = c l' * ((c l - c l')⁻¹ * t₀) + t₀ := by
      field_simp
      ring
    rw [e, hψ] at h1
    exact hψ₀ ((mul_eq_left₀ (hψ0 _)).mp h1)
  · intro l b t
    change ρ (z t) (ρ (h l) (w b)) = ψ (c l * t) • ρ (h l) (w b)
    rw [rep_apply_apply, show z t * h l = h l * ((h l)⁻¹ * z t * h l) by group,
      ← rep_apply_apply, hhz, hwz, map_smul]

end Heisenberg

/-- **The Heisenberg lemma with a torus normalizing only the center, on covers** (toolkit T0 +
`card_mul_prod_card_le_finrank_of_heisenberg_center_torus`): let `π : L →* X` be a central
extension of a finite group whose kernel has order prime to `p`, and `ρ` a faithful
representation of `L`. Data in `X`: `z`, `x i`, `y i` families of `p`-elements as in
`card_mul_prod_card_le_finrank_of_heisenberg_center_torus`, and `h l ∈ X` with
`(h l)⁻¹ * z t * h l = z (c l * t)`, `c` injective. If `z t₀ ≠ 1`, then
`|Λ| · ∏ |N i| ≤ dim W`. -/
theorem card_mul_prod_card_le_finrank_of_heisenberg_center_torus_of_cover [IsAlgClosed K]
    [CharZero K] [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L]
    {π : L →* X} {p : ℕ} (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W))
    (hρ : Function.Injective ρ) {F Λ ι : Type*} [Field F] [Finite Λ] [Fintype ι] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Finite (N i)]
    (z : F → X) (x : ∀ i, M i → X) (y : ∀ i, N i → X) (β : ∀ i, M i → N i →+ F)
    (h : Λ → X) (c : Λ → F)
    (hzp : ∀ t, IsPElement p (z t)) (hxp : ∀ i a, IsPElement p (x i a))
    (hyp : ∀ i b, IsPElement p (y i b))
    (hz : ∀ s t, z (s + t) = z s * z t)
    (hzx : ∀ t i a, z t * x i a = x i a * z t)
    (hxx : ∀ i j a a', x i a * x j a' = x j a' * x i a)
    (hyz : ∀ i b t, y i b * z t = z t * y i b)
    (hyx : ∀ i j b a, j ≠ i → y j b * x i a = x i a * y j b)
    (hyxi : ∀ i b a, y i b * x i a * (y i b)⁻¹ = x i a * z (β i a b))
    (hβ : ∀ i b, b ≠ 0 → Function.Surjective fun a => β i a b)
    (hc : Function.Injective c) (hhz : ∀ l t, (h l)⁻¹ * z t * h l = z (c l * t))
    {t₀ : F} (hz₀ : z t₀ ≠ 1) :
    Nat.card Λ * ∏ i, Nat.card (N i) ≤ finrank K W := by
  choose g hg using fun l => hπ.surjective (h l)
  refine card_mul_prod_card_le_finrank_of_heisenberg_center_torus ρ (fun t => pLift π p (z t))
    (fun i a => pLift π p (x i a)) (fun i b => pLift π p (y i b)) β g c
    (fun s t => pLift_add hπ z hz hzp s t)
    (fun t i a => (commute_pLift hπ (hzp t) (hxp i a) (hzx t i a)).eq)
    (fun i j a a' => (commute_pLift hπ (hxp i a) (hxp j a') (hxx i j a a')).eq)
    (fun i b t => (commute_pLift hπ (hyp i b) (hzp t) (hyz i b t)).eq)
    (fun i j b a hji => (commute_pLift hπ (hyp j b) (hxp i a) (hyx i j b a hji)).eq)
    (fun i b a => (pLift_conj_eq_mul hπ (hxp i a) (hyp i b) (hyxi i b a)
      (hzx (β i a b) i a).symm).2)
    hβ hc (fun l t => ?_) (t₀ := t₀) ?_
  · rw [inv_mul_pLift_mul_eq hπ (hzp t) (hg l), hhz]
  · intro h1
    exact pLift_ne_one hπ (hzp t₀) hz₀ (hρ (h1.trans (map_one ρ).symm))

end ShortestVectorLIP.Degree
