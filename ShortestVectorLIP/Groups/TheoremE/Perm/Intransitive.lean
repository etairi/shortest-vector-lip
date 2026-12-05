import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.Fitting.CompositionFactors

/-!
# Theorem E, (B): restrictions of permutation groups and the intransitive case (M10, WP C)

This file proves `permIntransitiveCase_holds : PermIntransitiveCase`, the intransitive case of
(B) in `docs/notes/M10-study.md`, §5.2: "intransitive (`t = t₁ + t₂`): `H ↪ H^{Ω₁} × H^{Ω₂}`
(quotients)", and the tools on restrictions shared with the imprimitive case
(`Groups/TheoremE/Perm/Imprimitive.lean`).

For `ρ : G →* Sym(X)` and a `ρ(G)`-invariant set `s ⊆ X`, `permRestrictTE ρ s` is the
homomorphism `G →* Sym(s)`. If invariant sets `S i` cover `X` and `ρ` is injective, `G` embeds
into the product of the images of the restrictions (`card_le_prod_card_range_permRestrictTE`).
Each image is a quotient of `G`, so it stays in the class `CompositionFactorsSatisfy · P`, and it
acts faithfully on `S i`; (B) in degree `|S i|` bounds it (`card_range_le_of_permBound`). Hence
`|G| ≤ ∏ᵢ c |S i|` (`card_le_prod_of_permBound`).

In the intransitive case, `X` is split into an orbit `O` and its complement.

## Main results

* `permRestrictTE`, `card_le_prod_card_range_permRestrictTE`: restriction to invariant sets and
  the embedding into the product.
* `card_range_le_of_permBound`, `card_le_prod_of_permBound`: the bounds from (B).
* `permIntransitiveCase_holds`: the interface `PermIntransitiveCase`.
-/

namespace ShortestVectorLIP.TheoremE

open MulAction

/-! ## Restriction to invariant sets -/

section Restrict

variable {G X : Type*} [Group G]

/-- **The permutation group induced on an invariant set.** For `ρ : G →* Sym(X)` and a set `s`
with `ρ g x ∈ s` for all `g` and `x ∈ s`, the homomorphism `G →* Sym(s)`, `g ↦ ρ g|_s`. -/
def permRestrictTE (ρ : G →* Equiv.Perm X) (s : Set X) (hs : ∀ g x, x ∈ s → ρ g x ∈ s) :
    G →* Equiv.Perm s where
  toFun g := (ρ g).subtypePerm fun x => ⟨fun h => by simpa using hs g⁻¹ _ h, hs g x⟩
  map_one' := by
    ext x
    change ρ 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl

@[simp]
theorem permRestrictTE_apply (ρ : G →* Equiv.Perm X) (s : Set X)
    (hs : ∀ g x, x ∈ s → ρ g x ∈ s) (g : G) (x : s) :
    ((permRestrictTE ρ s hs g x : s) : X) = ρ g x :=
  rfl

/-- **Embedding into the product of the restrictions.** If the sets `S i` are invariant under
`ρ` and cover `X`, and `ρ` is injective, then `G` embeds into the product of the groups it
induces on the `S i`: `|G| ≤ ∏ᵢ |im(G → Sym(S i))|`. -/
theorem card_le_prod_card_range_permRestrictTE [Finite X] {ι : Type*} [Fintype ι]
    (ρ : G →* Equiv.Perm X) (hρ : Function.Injective ρ) (S : ι → Set X)
    (hS : ∀ i g x, x ∈ S i → ρ g x ∈ S i) (hcover : ∀ x, ∃ i, x ∈ S i) :
    Nat.card G ≤ ∏ i, Nat.card (permRestrictTE ρ (S i) (hS i)).range := by
  let φ : G → ∀ i, (permRestrictTE ρ (S i) (hS i)).range := fun g i => ⟨_, g, rfl⟩
  have hφ : Function.Injective φ := by
    intro g g' h
    apply hρ
    refine Equiv.ext fun x => ?_
    obtain ⟨i, hi⟩ := hcover x
    have := congrArg (fun f : ∀ i, (permRestrictTE ρ (S i) (hS i)).range =>
      (((f i : Equiv.Perm (S i)) ⟨x, hi⟩ : S i) : X)) h
    exact this
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective φ hφ

end Restrict

/-! ## Bounds from (B) -/

section Bounds

variable {P : ∀ (Q : Type) [Group Q], Prop}

/-- **(B) for the image of a homomorphism.** If `G` lies in the class and `φ : G →* Sym(Y)` with
`|Y| = s`, then the image of `φ` (a quotient of `G`, acting faithfully on `Y`) has at most `k`
elements, given (B) in degree `s` with bound `k`. -/
theorem card_range_le_of_permBound (hP : IsIsoInvariant P) {G : Type} [Group G]
    (hG : CompositionFactorsSatisfy G P) {Y : Type} [Finite Y] {s k : ℕ}
    (hB : PermBound P s k) (hY : Nat.card Y = s) (φ : G →* Equiv.Perm Y) :
    Nat.card φ.range ≤ k :=
  hB φ.range (hG.of_surjective hP φ.rangeRestrict φ.rangeRestrict_surjective) Y hY
    φ.range.subtype φ.range.subtype_injective

/-- **The product bound.** If `G` lies in the class, acts faithfully on `X` through `ρ`, and the
`ρ(G)`-invariant sets `S i` cover `X`, then `|G| ≤ ∏ᵢ c |S i|`, given (B) in each degree `|S i|`
with bound `c |S i|`. -/
theorem card_le_prod_of_permBound (hP : IsIsoInvariant P) {G X : Type} [Group G] [Finite X]
    {ι : Type*} [Fintype ι] (hG : CompositionFactorsSatisfy G P) (c : ℕ → ℕ)
    (ρ : G →* Equiv.Perm X) (hρ : Function.Injective ρ) (S : ι → Set X)
    (hS : ∀ i g x, x ∈ S i → ρ g x ∈ S i) (hcover : ∀ x, ∃ i, x ∈ S i)
    (hB : ∀ i, PermBound P (Nat.card (S i)) (c (Nat.card (S i)))) :
    Nat.card G ≤ ∏ i, c (Nat.card (S i)) :=
  (card_le_prod_card_range_permRestrictTE ρ hρ S hS hcover).trans
    (Finset.prod_le_prod fun i _ => card_range_le_of_permBound hP hG (hB i) rfl _)

end Bounds

/-! ## The intransitive case -/

/-- **(B), intransitive case** (`docs/notes/M10-study.md`, §5.2). If `H ≤ Sym(X)` in the class is
not transitive, `X` is the union of an orbit `O` and its complement, both nonempty and
`H`-invariant; `H` embeds into the product of the groups it induces on them, quotients of `H`
acting faithfully on `|O| < t` and `|X ∖ O| < t` points. -/
theorem permIntransitiveCase_holds : PermIntransitiveCase := by
  intro P hP t c ht hB X _ hX H hH hntr
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y : X, ∀ g : H, g • x ≠ y := by
    by_contra h
    push Not at h
    exact hntr ⟨fun x y => h x y⟩
  set O : Set X := orbit H x with hO
  have hOinv : ∀ (g : H) (z : X), z ∈ O → H.subtype g z ∈ O := by
    rintro g _ ⟨h, rfl⟩
    refine ⟨g * h, ?_⟩
    change (g * h) • x = H.subtype g (h • x)
    rw [mul_smul]
    rfl
  have hOcinv : ∀ (g : H) (z : X), z ∈ Oᶜ → H.subtype g z ∈ Oᶜ := by
    intro g z hz hgz
    apply hz
    have := hOinv g⁻¹ _ hgz
    simpa using this
  let S : Bool → Set X := fun b => cond b O Oᶜ
  have hS : ∀ b g z, z ∈ S b → H.subtype g z ∈ S b := by
    intro b
    cases b
    · exact hOcinv
    · exact hOinv
  have hcover : ∀ z, ∃ b, z ∈ S b := fun z => by
    by_cases hz : z ∈ O
    · exact ⟨true, hz⟩
    · exact ⟨false, hz⟩
  have hx : x ∈ O := mem_orbit_self x
  have hy : y ∈ Oᶜ := fun ⟨g, hg⟩ => hxy g hg
  have h1 : 1 ≤ O.ncard := (Set.ncard_pos (s := O)).mpr ⟨x, hx⟩
  have h2 : 1 ≤ Oᶜ.ncard := (Set.ncard_pos (s := Oᶜ)).mpr ⟨y, hy⟩
  have hsum : O.ncard + Oᶜ.ncard = t := by
    rw [Set.ncard_add_ncard_compl, hX]
  have hlt : ∀ b, Nat.card (S b) < t := by
    intro b
    cases b
    · change Oᶜ.ncard < t
      omega
    · change O.ncard < t
      omega
  refine ⟨O.ncard, Oᶜ.ncard, h1, h2, hsum, ?_⟩
  have key := card_le_prod_of_permBound hP hH c H.subtype H.subtype_injective S hS hcover
    fun b => hB _ (hlt b)
  rw [Fintype.prod_bool] at key
  exact key

end ShortestVectorLIP.TheoremE
