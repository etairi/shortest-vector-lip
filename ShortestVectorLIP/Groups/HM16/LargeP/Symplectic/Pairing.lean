import ShortestVectorLIP.Groups.HM16.Structure.GroupLemmas

/-!
# The commutator pairing of a group of symplectic type (M5, WS5)

Let `Z` be a central subgroup of a finite group `Γ`, with an injective homomorphism `ι : Z →* L`
into a finite field (for `Γ = GL(V)` and `Z` the scalars, `ι` reads off the scalar). For
subgroups `A`, `B` whose commutators `⁅a, b⁆` lie in `Z`, the map `a ↦ (b ↦ ι ⁅a, b⁆)` is a
homomorphism into the characters of `B / C_B(A)`, with kernel `C_A(B)`. Dedekind's independence
of characters bounds the number of characters, which gives
`|A| · |C_B(A)| ≤ |B| · |C_A(B)|` (`pairing_card_le`).

For a subgroup `N` with commutators in `Z` and center `Z` (a group of symplectic type,
[HP16, Definition 5.1]), applying this twice gives the **perp formula**
`|H| · |C_N(H)| = |N| · |Z|` for every `Z ≤ H ≤ N` (`perp_card_eq`), the counting form of
`dim U + dim U^⊥ = dim (N/Z)` for the symplectic `𝔽_r`-space `N/Z`, and the double centralizer
property `C_N(C_N(H)) = H` (`perp_perp_eq`). This replaces the symplectic linear algebra used
in [HP16, Theorem 5.4] (`docs/notes/M5-WS5-review.md`, §B.1–B.2).

## Main results

* `pairing_card_le`: `|A| · |C_B(A)| ≤ |B| · |C_A(B)|`.
* `perp_card_eq`, `perp_perp_eq`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

section Commutators

variable {Γ : Type*} [Group Γ]

/-- If `⁅a, b'⁆` commutes with `b`, then `⁅a, b b'⁆ = ⁅a, b⁆ ⁅a, b'⁆`. -/
theorem symp_commutator_mul_right {a b b' : Γ} (h : b * ⁅a, b'⁆ = ⁅a, b'⁆ * b) :
    ⁅a, b * b'⁆ = ⁅a, b⁆ * ⁅a, b'⁆ := by
  have e : ⁅a, b * b'⁆ = ⁅a, b⁆ * (b * ⁅a, b'⁆ * b⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [e, h, mul_inv_cancel_right]

/-- If `⁅a', b⁆` commutes with `a`, then `⁅a a', b⁆ = ⁅a', b⁆ ⁅a, b⁆`. -/
theorem symp_commutator_mul_left {a a' b : Γ} (h : a * ⁅a', b⁆ = ⁅a', b⁆ * a) :
    ⁅a * a', b⁆ = ⁅a', b⁆ * ⁅a, b⁆ := by
  have e : ⁅a * a', b⁆ = (a * ⁅a', b⁆ * a⁻¹) * ⁅a, b⁆ := by
    simp only [commutatorElement_def]
    group
  rw [e, h, mul_inv_cancel_right]

end Commutators

section Pairing

variable {Γ : Type*} [Group Γ] [Finite Γ] {L : Type*} [Field L] [Finite L] {Z : Subgroup Γ}
  {ι : Z →* L}

/-- **The pairing bound.** If `Z` is central, `ι : Z →* L` is injective and all commutators of
`A` with `B` lie in `Z`, then `|A| · |C_B(A)| ≤ |B| · |C_A(B)|`. -/
theorem pairing_card_le (hZ : ∀ z ∈ Z, ∀ g : Γ, g * z = z * g) (hι : Function.Injective ι)
    {A B : Subgroup Γ} (hAB : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ Z) :
    Nat.card A * Nat.card ↥(B ⊓ Subgroup.centralizer (A : Set Γ)) ≤
      Nat.card B * Nat.card ↥(A ⊓ Subgroup.centralizer (B : Set Γ)) := by
  classical
  set KB := B ⊓ Subgroup.centralizer (A : Set Γ) with hKB
  set KA := A ⊓ Subgroup.centralizer (B : Set Γ) with hKA
  have hcz : ∀ a ∈ A, ∀ b ∈ B, ∀ g : Γ, g * ⁅a, b⁆ = ⁅a, b⁆ * g :=
    fun a ha b hb g => hZ _ (hAB a ha b hb) g
  -- the characters `χ a : B →* L`
  let χ : A → (B →* L) := fun a =>
    { toFun := fun b => ι ⟨⁅(a : Γ), (b : Γ)⁆, hAB a a.2 b b.2⟩
      map_one' := by
        have : (⟨⁅(a : Γ), ((1 : B) : Γ)⁆, hAB a a.2 _ (1 : B).2⟩ : Z) = 1 := by
          ext
          simp
        simp only [this, map_one]
      map_mul' := fun b b' => by
        rw [← map_mul]
        congr 1
        ext
        exact symp_commutator_mul_right (hcz a a.2 b' b'.2 b) }
  have hχ : ∀ a b, χ a b = ι ⟨⁅(a : Γ), (b : Γ)⁆, hAB a a.2 b b.2⟩ := fun _ _ => rfl
  -- the subgroup `C_B(A)` of `B` is normal and killed by every `χ a`
  let K : Subgroup B := KB.subgroupOf B
  have hKn : K.Normal := by
    constructor
    intro k hk b
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hk ⊢
    refine ⟨(b * k * b⁻¹ : B).2, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have hk' : a * (k : Γ) = (k : Γ) * a := Subgroup.mem_centralizer_iff.mp hk.2 a ha
    have hz := hcz a ha b b.2
    have e1 : a * (b : Γ) * a⁻¹ = ⁅a, (b : Γ)⁆ * b := by
      simp only [commutatorElement_def]
      group
    have e2 : a * (k : Γ) * a⁻¹ = k := by rw [hk', mul_inv_cancel_right]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc a * ((b : Γ) * (k : Γ) * (b : Γ)⁻¹)
        = (a * (b : Γ) * a⁻¹) * (a * (k : Γ) * a⁻¹) * (a * (b : Γ) * a⁻¹)⁻¹ * a := by group
      _ = (⁅a, (b : Γ)⁆ * b) * (k : Γ) * (⁅a, (b : Γ)⁆ * b)⁻¹ * a := by rw [e1, e2]
      _ = ⁅a, (b : Γ)⁆ * ((b : Γ) * (k : Γ) * (b : Γ)⁻¹) * ⁅a, (b : Γ)⁆⁻¹ * a := by group
      _ = (b : Γ) * (k : Γ) * (b : Γ)⁻¹ * a := by
          rw [← hz ((b : Γ) * (k : Γ) * (b : Γ)⁻¹)]
          group
  have hχK : ∀ a : A, K ≤ (χ a).ker := by
    intro a k hk
    rw [MonoidHom.mem_ker, hχ]
    have hk' := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_subgroupOf.mp hk).2 a a.2
    have : (⟨⁅(a : Γ), (k : Γ)⁆, hAB a a.2 k k.2⟩ : Z) = 1 := by
      ext
      simp only [commutatorElement_def, OneMemClass.coe_one]
      rw [hk']
      group
    rw [this, map_one]
  let Φ : A → (B ⧸ K →* L) := fun a => QuotientGroup.lift K (χ a) (hχK a)
  -- the fibres of `Φ` are cosets of `C_A(B)`
  have hfib : ∀ a a' : A, Φ a = Φ a' → ((a : Γ)⁻¹ * a') ∈ KA := by
    intro a a' h
    refine ⟨A.mul_mem (A.inv_mem a.2) a'.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro b hb
    have h1 : χ a ⟨b, hb⟩ = χ a' ⟨b, hb⟩ := by
      have := congrArg (fun φ : B ⧸ K →* L => φ (QuotientGroup.mk ⟨b, hb⟩)) h
      simpa [Φ] using this
    rw [hχ, hχ] at h1
    have h2 := congrArg Subtype.val (hι h1)
    simp only [commutatorElement_def] at h2
    -- `a b a⁻¹ = a' b a'⁻¹`
    have h3 : (a : Γ) * b * (a : Γ)⁻¹ = (a' : Γ) * b * (a' : Γ)⁻¹ := by
      have := congrArg (· * b) h2
      simpa using this
    calc b * ((a : Γ)⁻¹ * a') = (a : Γ)⁻¹ * ((a : Γ) * b * (a : Γ)⁻¹) * a' := by group
      _ = (a : Γ)⁻¹ * ((a' : Γ) * b * (a' : Γ)⁻¹) * a' := by rw [h3]
      _ = (a : Γ)⁻¹ * a' * b := by group
  -- counting
  have : Fintype A := Fintype.ofFinite _
  have : Fintype KA := Fintype.ofFinite _
  have : Finite (B ⧸ K →* L) :=
    Finite.of_injective (fun φ : B ⧸ K →* L => (φ : B ⧸ K → L)) DFunLike.coe_injective
  have : Fintype (B ⧸ K →* L) := Fintype.ofFinite _
  have hA : Nat.card A ≤ Nat.card KA * Nat.card (B ⧸ K →* L) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Finset.card_univ]
    refine (Finset.card_le_mul_card_image (f := Φ) Finset.univ (Fintype.card KA) ?_).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
    intro y hy
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hy
    have hcard : (Finset.univ.map (Function.Embedding.subtype (· ∈ KA))).card =
        Fintype.card KA := by
      rw [Finset.card_map, Finset.card_univ]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun a : A => (a₀ : Γ)⁻¹ * a) ?_ ?_
    · intro a ha
      have ha' : Φ a = Φ a₀ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_map.mpr ⟨⟨_, hfib a₀ a ha'.symm⟩, Finset.mem_univ _, rfl⟩
    · intro a _ a' _ h
      exact Subtype.ext (mul_left_cancel h)
  have hQ := natCard_monoidHom_le (B ⧸ K) L
  have hB : Nat.card B = Nat.card (B ⧸ K) * Nat.card K :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hK : Nat.card K = Nat.card KB :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [hB, hK]
  calc Nat.card A * Nat.card KB ≤ Nat.card KA * Nat.card (B ⧸ K) * Nat.card KB :=
        Nat.mul_le_mul_right _ (hA.trans (Nat.mul_le_mul_left _ hQ))
    _ = Nat.card (B ⧸ K) * Nat.card KB * Nat.card KA := by ring

omit [Finite Γ] [Finite L] in
/-- If `Z ≤ H ≤ N` and the center of `N` is `Z`, then `C_H(N) = Z`. -/
theorem symp_inf_centralizer_eq (hZ : ∀ z ∈ Z, ∀ g : Γ, g * z = z * g) {N H : Subgroup Γ}
    (hcenter : ∀ x ∈ N, (∀ y ∈ N, x * y = y * x) → x ∈ Z) (hZH : Z ≤ H) (hHN : H ≤ N) :
    H ⊓ Subgroup.centralizer (N : Set Γ) = Z := by
  refine le_antisymm (fun x hx => ?_) (fun z hz => ⟨hZH hz, ?_⟩)
  · obtain ⟨hxH, hxC⟩ := Subgroup.mem_inf.mp hx
    exact hcenter x (hHN hxH) fun y hy => (Subgroup.mem_centralizer_iff.mp hxC y hy).symm
  · exact Subgroup.mem_centralizer_iff.mpr fun g _ => hZ z hz g

/-- **The perp formula** (the counting form of `dim U + dim U^⊥ = dim (N/Z)`): if all
commutators of `N` lie in the central subgroup `Z`, the center of `N` is `Z`, and
`Z ≤ H ≤ N`, then `|H| · |C_N(H)| = |N| · |Z|`. -/
theorem perp_card_eq (hZ : ∀ z ∈ Z, ∀ g : Γ, g * z = z * g) (hι : Function.Injective ι)
    {N H : Subgroup Γ} (hcomm : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ Z)
    (hcenter : ∀ x ∈ N, (∀ y ∈ N, x * y = y * x) → x ∈ Z) (hZH : Z ≤ H) (hHN : H ≤ N) :
    Nat.card H * Nat.card ↥(N ⊓ Subgroup.centralizer (H : Set Γ)) =
      Nat.card N * Nat.card Z := by
  have h1 := pairing_card_le hZ hι (A := N) (B := H) fun x hx y hy => hcomm x hx y (hHN hy)
  have h2 := pairing_card_le hZ hι (A := H) (B := N) fun x hx y hy => hcomm x (hHN hx) y hy
  rw [symp_inf_centralizer_eq hZ hcenter hZH hHN] at h1 h2
  exact le_antisymm h2 (by rw [mul_comm (Nat.card N)]; linarith)

/-- **The double centralizer** `C_N(C_N(H)) = H` for `Z ≤ H ≤ N` (hypotheses as in
`perp_card_eq`). -/
theorem perp_perp_eq (hZ : ∀ z ∈ Z, ∀ g : Γ, g * z = z * g) (hι : Function.Injective ι)
    {N H : Subgroup Γ} (hcomm : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ Z)
    (hcenter : ∀ x ∈ N, (∀ y ∈ N, x * y = y * x) → x ∈ Z) (hZH : Z ≤ H) (hHN : H ≤ N) :
    N ⊓ Subgroup.centralizer ((N ⊓ Subgroup.centralizer (H : Set Γ) : Subgroup Γ) : Set Γ) =
      H := by
  set C := N ⊓ Subgroup.centralizer (H : Set Γ)
  have hZC : Z ≤ C := fun z hz =>
    ⟨hZH.trans hHN hz, Subgroup.mem_centralizer_iff.mpr fun g _ => hZ z hz g⟩
  have hle : H ≤ N ⊓ Subgroup.centralizer (C : Set Γ) := fun h hh =>
    ⟨hHN hh, Subgroup.mem_centralizer_iff.mpr fun c hc =>
      (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hc).2 h hh).symm⟩
  have e1 := perp_card_eq hZ hι hcomm hcenter hZH hHN
  have e2 := perp_card_eq hZ hι hcomm hcenter hZC inf_le_left
  have hpos : 0 < Nat.card C := Nat.card_pos
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  have : Nat.card ↥(N ⊓ Subgroup.centralizer (C : Set Γ)) * Nat.card C =
      Nat.card H * Nat.card C := by
    rw [mul_comm, e2, ← e1]
  exact (Nat.eq_of_mul_eq_mul_right hpos this).le

end Pairing

end ShortestVectorLIP.HM16
