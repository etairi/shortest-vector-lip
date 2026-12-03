import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomialMono
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Assembly

/-!
# `r = 2`, `-1` a non-square: complements and the monomial sub-case (M5, WS5)

Let `Z ≤ N ≤ GL(V)` be in the symplectic setting with `r = 2` over a finite field `F` of
characteristic at least `5` in which `-1` is not a square (`q ≡ 3 mod 4`). Then every coset
`xZ` (`x ∈ N`) contains an element with `x² = ±1`, but not necessarily one with `x² = 1`
([HP16, Definition 5.2]: `N` may be non-monomial).

* `SympSetting.mem_mul_of_comm` (abstract groups): for a self-centralizing abelian
  `Z ≤ A ≤ N` and `S ≤ N` with `S ∩ A = 1`, an element commuting with `S` and with `C_A(S)`
  lies in `S A`. (Counting: `H = S · C_A(S)` is abelian of order `|A|`, so by the perp formula
  `C_N(H) = H`.)
* `symp_two_exists_complement`: if `A` is self-centralizing and every coset `aZ ⊆ A` contains an
  involution, `A` has a complement `S` in `N` (`|S| |A| = |N|`, `S ∩ A = 1`). An element `x` with
  `x² = -1` is replaced by `x s₀` with `s₀ ∈ A` an involution anticommuting with `x`
  (the "ℓ-trick").
* `sympTwo_base_of_selfCentralizing`: **the monomial sub-case.** If `S₀ ≤ N`, `S₀ ∩ Z = 1`, and
  `S₀ Z` is self-centralizing in `N`, then `N` is conjugate to `monoN F 𝔽₂^k`, and every group
  normalizing `N` has a base of size two (`monoBaseTwo_nonsquare`).

See `docs/notes/M5-WS5-review.md`, §B.1, and `docs/notes/M5-WS5d-handoff.md`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

section Lagrangian

variable {Γ : Type*} [Group Γ] [Finite Γ] {L : Type*} [Field L] [Finite L] {Z N : Subgroup Γ}
  {r : ℕ} {ι : Z →* L}

/-- **Elements commuting with `S` and `C_A(S)` lie in `S A`**, for a self-centralizing abelian
`Z ≤ A ≤ N` and `S ≤ N` with `S ∩ A = 1`. -/
theorem SympSetting.mem_mul_of_comm (h : SympSetting Z N r) (hι : Function.Injective ι)
    {A S : Subgroup Γ} (hZA : Z ≤ A) (hAN : A ≤ N) (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hself : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A) (hSN : S ≤ N) (hSA : S ⊓ A = ⊥)
    {x : Γ} (hx : x ∈ N) (hxS : ∀ s ∈ S, s * x = x * s)
    (hxC : ∀ l ∈ A, (∀ s ∈ S, s * l = l * s) → l * x = x * l) :
    ∃ s ∈ S, ∃ a ∈ A, x = s * a := by
  set CA := A ⊓ Subgroup.centralizer (S : Set Γ) with hCA
  have hmemCA : ∀ c, c ∈ CA ↔ c ∈ A ∧ ∀ s ∈ S, s * c = c * s := fun c => by
    rw [hCA, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    rfl
  have hn : ∀ s ∈ S, ∀ c ∈ CA, s * c * s⁻¹ ∈ CA := by
    intro s hs c hc
    rw [((hmemCA c).mp hc).2 s hs, mul_inv_cancel_right]
    exact hc
  set H := sympProd S CA hn
  have hSZ : S ⊓ Z = ⊥ := eq_bot_iff.mpr fun y hy => by
    rw [← hSA]
    exact ⟨hy.1, hZA hy.2⟩
  have hSCA : S ⊓ CA = ⊥ := eq_bot_iff.mpr fun y hy => by
    rw [← hSA]
    exact ⟨hy.1, ((hmemCA y).mp hy.2).1⟩
  have hcardH : Nat.card H = Nat.card S * Nat.card CA := card_sympProd hSCA
  -- `|S| |C_A(S)| = |A|`
  have hSCA' : S ⊓ Subgroup.centralizer (A : Set Γ) = ⊥ := eq_bot_iff.mpr fun y hy => by
    rw [← hSA]
    exact ⟨hy.1, hself y (hSN hy.1) fun a ha => Subgroup.mem_centralizer_iff.mp hy.2 a ha⟩
  have p1 := pairing_card_le h.central hι (A := S) (B := A) fun s hs a ha =>
    h.comm s (hSN hs) a (hAN ha)
  have p2 := pairing_card_le h.central hι (A := A) (B := S) fun a ha s hs =>
    h.comm a (hAN ha) s (hSN hs)
  rw [hSCA', Subgroup.card_bot, mul_one] at p1 p2
  have hHA : Nat.card H = Nat.card A := by
    rw [hcardH]
    exact le_antisymm p1 p2
  -- the perp formula for `H` and for `A`
  have hZH : Z ≤ H := fun z hz => le_sympProd_right hn ((hmemCA z).mpr
    ⟨hZA hz, fun s _ => h.central z hz s⟩)
  have hHN : H ≤ N := sympProd_le hSN (fun c hc => hAN ((hmemCA c).mp hc).1)
  have e1 := perp_card_eq h.central hι h.comm h.center hZH hHN
  have e2 := perp_card_eq h.central hι h.comm h.center hZA hAN
  have hCAeq : N ⊓ Subgroup.centralizer (A : Set Γ) = A := by
    refine le_antisymm (fun y hy => hself y hy.1 fun a ha =>
      Subgroup.mem_centralizer_iff.mp hy.2 a ha) fun a ha =>
        ⟨hAN ha, Subgroup.mem_centralizer_iff.mpr fun b hb => hAab b hb a ha⟩
  rw [hCAeq] at e2
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hCH : Nat.card ↥(N ⊓ Subgroup.centralizer (H : Set Γ)) = Nat.card H := by
    rw [hHA]
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e2, ← hHA]
    exact e1
  -- `H` is abelian, so `H = C_N(H)`
  have hHab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    rintro _ ⟨s, hs, c, hc, rfl⟩ _ ⟨t, ht, d, hd, rfl⟩
    have hst := h.comm_of_inf_eq_bot hSN hSZ hs ht
    have hcd := hAab c ((hmemCA c).mp hc).1 d ((hmemCA d).mp hd).1
    have htc := ((hmemCA c).mp hc).2 t ht
    have hsd := ((hmemCA d).mp hd).2 s hs
    calc s * c * (t * d) = s * (c * t) * d := by group
      _ = s * (t * c) * d := by rw [htc]
      _ = t * s * (c * d) := by rw [← mul_assoc s t, hst]; group
      _ = t * s * (d * c) := by rw [hcd]
      _ = t * (s * d) * c := by group
      _ = t * (d * s) * c := by rw [hsd]
      _ = t * d * (s * c) := by group
  have hle : H ≤ N ⊓ Subgroup.centralizer (H : Set Γ) := fun y hy =>
    ⟨hHN hy, Subgroup.mem_centralizer_iff.mpr fun b hb => hHab b hb y hy⟩
  have heq := Subgroup.eq_of_le_of_card_ge hle hCH.le
  have hxH : x ∈ N ⊓ Subgroup.centralizer (H : Set Γ) := by
    refine ⟨hx, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨s, hs, c, hc, rfl⟩
    have hcx := hxC c ((hmemCA c).mp hc).1 ((hmemCA c).mp hc).2
    rw [mul_assoc, hcx, ← mul_assoc, hxS s hs, mul_assoc]
  rw [← heq] at hxH
  obtain ⟨s, hs, c, hc, rfl⟩ := hxH
  exact ⟨s, hs, c, ((hmemCA c).mp hc).1, rfl⟩

end Lagrangian

section Complement

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [Fintype F] [FiniteDimensional F V] in
/-- For `r = 2`, two elements of `N` that do not commute anticommute. -/
theorem symp_two_anticomm [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)}
    (hset : SympSetting (scalarSubgroup F V) N 2) {s₀ x : V ≃ₗ[F] V} (hs₀ : s₀ ∈ N)
    (hx : x ∈ N) (hne : s₀ * x ≠ x * s₀) : ∀ v, s₀ (x v) = -x (s₀ v) := by
  have hc := hset.comm s₀ hs₀ x hx
  have hc2 : ⁅s₀, x⁆ ^ 2 = 1 := by
    rw [← commutator_pow_left_eq (hset.central _ hc s₀) 2,
      commutatorElement_eq_one_iff_mul_comm]
    exact (hset.central _ (hset.pow s₀ hs₀) x).symm
  rcases symp_sq_eq_one hc hc2 with h1 | hm
  · exact absurd (commutatorElement_eq_one_iff_mul_comm.mp h1) hne
  · intro v
    have e : s₀ * x = ⁅s₀, x⁆ * (x * s₀) := by
      rw [commutatorElement_def]
      group
    have := congrArg (fun g : V ≃ₗ[F] V => g v) e
    change s₀ (x v) = ⁅s₀, x⁆ (x (s₀ v)) at this
    rw [this, hm]

/-- **Complements of a Lagrangian for `r = 2`, `-1` a non-square**: if `Z ≤ A ≤ N` is abelian
and self-centralizing in `N`, and every coset `aZ ⊆ A` contains an involution, then some `S ≤ N`
has `S ∩ A = 1` and `|S| |A| = |N|`. -/
theorem symp_two_exists_complement [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)}
    (hset : SympSetting (scalarSubgroup F V) N 2) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    {A : Subgroup (V ≃ₗ[F] V)} (hZA : scalarSubgroup F V ≤ A) (hAN : A ≤ N)
    (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hself : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A)
    (hgood : ∀ a ∈ A, ∃ z ∈ scalarSubgroup F V, (z * a) ^ 2 = 1) :
    ∃ S : Subgroup (V ≃ₗ[F] V), S ≤ N ∧ S ⊓ A = ⊥ ∧ Nat.card S * Nat.card A = Nat.card N := by
  set Z := scalarSubgroup F V with hZdef
  refine hset.exists_complement scalarHom_injective hZA hAN hself ?_
  intro S hSN hSA x hx hxS hxA
  obtain ⟨z, hz, hcase⟩ := exists_sq_eq_one_or_neg hset hsq hx
  have hX : z * x ∈ N := N.mul_mem (hset.le hz) hx
  have hzx_S : ∀ s ∈ S, s * (z * x) = (z * x) * s := fun s hs => by
    rw [← mul_assoc, hset.central z hz s, mul_assoc, hxS s hs, mul_assoc]
  have hzx_A : ∀ s ∈ S, ∀ a ∈ A, z * x ≠ s * a := by
    intro s hs a ha he
    apply hxA s hs (z⁻¹ * a) (A.mul_mem (hZA (Z.inv_mem hz)) ha)
    rw [← mul_assoc, hset.central z⁻¹ (Z.inv_mem hz) s, mul_assoc, ← he, inv_mul_cancel_left]
  rcases hcase with h1 | hneg
  · exact ⟨z * x, hX, hzx_S, hzx_A, h1⟩
  -- the ℓ-trick: an element of `A` commuting with `S` but not with `x`
  obtain ⟨l, hlA, hlS, hlx⟩ : ∃ l ∈ A, (∀ s ∈ S, s * l = l * s) ∧ l * x ≠ x * l := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, a, ha, he⟩ := hset.mem_mul_of_comm scalarHom_injective hZA hAN hAab hself
      hSN hSA hx hxS hcon
    exact hxA s hs a ha he
  obtain ⟨z', hz', hl2⟩ := hgood l hlA
  set s₀ := z' * l with hs₀def
  have hs₀A : s₀ ∈ A := A.mul_mem (hZA hz') hlA
  have hs₀S : ∀ s ∈ S, s * s₀ = s₀ * s := fun s hs => by
    rw [hs₀def, ← mul_assoc, hset.central z' hz' s, mul_assoc, hlS s hs, mul_assoc]
  have hs₀x : s₀ * (z * x) ≠ (z * x) * s₀ := by
    intro h
    apply hlx
    have e1 : s₀ * (z * x) = z * z' * (l * x) := by
      calc z' * l * (z * x) = z' * (l * z * x) := by group
        _ = z' * (z * l * x) := by rw [hset.central z hz l]
        _ = z' * z * (l * x) := by group
        _ = z * z' * (l * x) := by rw [hset.central z hz z']
    have e2 : (z * x) * s₀ = z * z' * (x * l) := by
      calc z * x * (z' * l) = z * (x * z') * l := by group
        _ = z * (z' * x) * l := by rw [hset.central z' hz' x]
        _ = z * z' * (x * l) := by group
    rw [e1, e2] at h
    exact mul_left_cancel h
  have hanti := symp_two_anticomm hset (hAN hs₀A) hX hs₀x
  have hs₀sq : ∀ v, s₀ (s₀ v) = v := fun v => by
    have := congrArg (fun g : V ≃ₗ[F] V => g v) hl2
    simpa [pow_two] using this
  refine ⟨z * x * s₀, N.mul_mem hX (hAN hs₀A), fun s hs => ?_, fun s hs a ha he => ?_, ?_⟩
  · calc s * (z * x * s₀) = (s * (z * x)) * s₀ := by group
      _ = (z * x * s) * s₀ := by rw [hzx_S s hs]
      _ = z * x * (s * s₀) := by group
      _ = z * x * (s₀ * s) := by rw [hs₀S s hs]
      _ = z * x * s₀ * s := by group
  · apply hzx_A s hs (a * s₀⁻¹) (A.mul_mem ha (A.inv_mem hs₀A))
    rw [← mul_assoc, ← he, mul_inv_cancel_right]
  · refine LinearEquiv.ext fun v => ?_
    have h1 : (z * x) ((z * x) v) = -v := by
      have := hneg v
      rwa [pow_two] at this
    change (z * x) (s₀ ((z * x) (s₀ v))) = v
    rw [hanti, map_neg, hs₀sq, h1, neg_neg]

end Complement

section MonomialCase

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **The monomial sub-case** for `r = 2`, `-1` a non-square: if `S₀ ≤ N` meets `Z` trivially
and `S₀ Z` is self-centralizing in `N`, then every group `G` normalizing `N` has a base of size
two. -/
theorem sympTwo_base_of_selfCentralizing (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    {G N : Subgroup (V ≃ₗ[F] V)} (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (hirr : IsIrreducibleLin N) (hset : SympSetting (scalarSubgroup F V) N 2)
    {S₀ : Subgroup (V ≃ₗ[F] V)} (hS₀N : S₀ ≤ N) (hS₀Z : S₀ ⊓ scalarSubgroup F V = ⊥)
    (hself : ∀ x ∈ N, (∀ s ∈ S₀, s * x = x * s) →
      ∃ s ∈ S₀, ∃ z ∈ scalarSubgroup F V, x = s * z) :
    ∃ v : Fin 2 → V, IsBaseLin G v := by
  have : Nontrivial V := hirr.1
  set Z := scalarSubgroup F V with hZdef
  have hn : ∀ s ∈ S₀, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z := fun s _ z hz => by
    rw [hset.central z hz s, mul_inv_cancel_right]
    exact hz
  set A := sympProd S₀ Z hn with hAdef
  have hZA : Z ≤ A := le_sympProd_right hn
  have hAN : A ≤ N := sympProd_le hS₀N hset.le
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨s, hs, z, hz, rfl⟩ _ ⟨t, ht, w, hw, rfl⟩
    have hst := hset.comm_of_inf_eq_bot hS₀N hS₀Z hs ht
    calc s * z * (t * w) = s * t * (z * w) := by
          rw [mul_assoc s, ← mul_assoc z, ← hset.central z hz t]; group
      _ = t * s * (w * z) := by rw [hst, hset.central z hz w]
      _ = t * w * (s * z) := by
          have h' : s * w = w * s := hset.central w hw s
          calc t * s * (w * z) = t * (s * w) * z := by group
            _ = t * (w * s) * z := by rw [h']
            _ = t * w * (s * z) := by group
  have hself' : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A := fun x hx hxa => by
    obtain ⟨s, hs, z, hz, rfl⟩ := hself x hx fun s hs => hxa s (le_sympProd_left hn hs)
    exact ⟨s, hs, z, hz, rfl⟩
  have hgood : ∀ a ∈ A, ∃ z ∈ Z, (z * a) ^ 2 = 1 := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    refine ⟨z⁻¹, Z.inv_mem hz, ?_⟩
    rw [← mul_assoc, ← hset.central z⁻¹ (Z.inv_mem hz) s, mul_assoc, inv_mul_cancel, mul_one]
    exact hset.pow_eq_one_of_inf_eq_bot hS₀N hS₀Z hs
  obtain ⟨S, hSN, hSA, hcard⟩ := symp_two_exists_complement hset hsq hZA hAN hAab hself' hgood
  have hζ : IsPrimitiveRoot (-1 : F) 2 := by
    have : CharP F (ringChar F) := ringChar.charP F
    exact IsPrimitiveRoot.neg_one (ringChar F) (by omega)
  obtain ⟨u₁, hu₁, hu⟩ := symp_exists_common_eigen (T := (S₀ : Set (V ≃ₗ[F] V)))
    (fun s hs t ht => hset.comm_of_inf_eq_bot hS₀N hS₀Z hs ht) hζ (by norm_num)
    (fun t ht => hset.pow_eq_one_of_inf_eq_bot hS₀N hS₀Z ht)
  have hAu : ∀ a ∈ A, ∃ c : F, a u₁ = c • u₁ := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    obtain ⟨c, hc⟩ := hu s hs
    obtain ⟨d, hd⟩ := hz
    refine ⟨d * c, ?_⟩
    change s (z u₁) = _
    rw [hd, map_smul, hc, smul_smul]
  obtain ⟨k, e, he⟩ := exists_monoN_conj_of_lagrangian hset hirr hZA hAN hAab hself' hu₁ hAu
    hSN hSA hcard
  exact exists_isBaseLin_of_monoN_conj hnorm e he (monoBaseTwo_nonsquare hp hsq k)

end MonomialCase

end ShortestVectorLIP.HM16
