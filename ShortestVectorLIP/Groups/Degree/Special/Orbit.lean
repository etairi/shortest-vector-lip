import ShortestVectorLIP.Groups.Degree.Special.CoverTools
import ShortestVectorLIP.Groups.Degree.Weights

/-!
# Weight orbits of fixed-point-free families (M10 data plan §5, D5)

A variant of the weight-orbit lemma (toolkit T1) for a **set** of normalizing elements instead of
a cyclic group (toolkit T5, SR): if `s : ι → L` normalize a finite abelian subgroup `U` acting
nontrivially, and for `i ≠ j` the conjugations by `s i` and `s j` agree on no nontrivial element of
`U`, then `|ι| ≤ dim W` (`card_le_finrank_of_fpf`). Typical families: a transversal of `U` in its
normalizer when `U` is self-centralizing of prime order, or a group `Q₈` acting regularly on the
nonzero characters of `3²` (`L₃(4)`, plan §5).

* `card_le_finrank_of_fpf`: the bound in `L`.
* `card_le_finrank_of_fpf_of_cover`: the data given in `X` for a central extension `L → X` of
  order prime to `p`, the subgroup consisting of `p`-elements (lifted with toolkit T0).
* `degreeBound_of_fpf`: `DegreeBound X (min p |ι|)` for every cover (center lemma when `p`
  divides the kernel).
* `degreeBound_of_self_centralizing` (**Sylow certificate**): if `x ∈ X` has prime order `p`,
  `p² ∤ |X|` and the centralizer of `x` is `⟨x⟩`, then `DegreeBound X ((|X| / p) % p)`. The
  index `e` of `⟨x⟩` in its normalizer satisfies `e ≡ |X| / p (mod p)` by Sylow's theorem
  (`n_p = |X : N| ≡ 1`), and a transversal is a fixed-point-free family. For the Tits group
  (`p = 13`) this gives `6` with no computation in the group.

## References

* `docs/notes/M10-data-plan.md`, §2 (T1, T5), §5.
-/

namespace ShortestVectorLIP.Degree

open Module

section FPF

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- **The weight-orbit bound for a fixed-point-free family** (toolkit T1). Let `U ≤ L` be a finite
abelian subgroup with `ρ u₀ ≠ 1` for some `u₀ ∈ U`, and let `s : ι → L` (`ι` finite) normalize
`U` such that for `i ≠ j` no nontrivial `w ∈ U` has `s i⁻¹ w s i = s j⁻¹ w s j`. Then
`|ι| ≤ dim W`. (A weight `χ ≠ 1` of `U` has pairwise distinct conjugates: equal conjugates would
make `χ` trivial on the image of `w ↦ (s i⁻¹ w s i)(s j⁻¹ w s j)⁻¹`, which is all of `U`.) -/
theorem card_le_finrank_of_fpf [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    (ρ : L →* (W ≃ₗ[K] W)) (U : Subgroup L) [Finite U] (hU : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    {u₀ : L} (hu₀ : u₀ ∈ U) (hρu₀ : ρ u₀ ≠ 1) {ι : Type*} [Finite ι] (s : ι → L)
    (hs : ∀ i, ∀ u ∈ U, (s i)⁻¹ * u * s i ∈ U)
    (hfpf : ∀ i j, i ≠ j → ∀ w ∈ U, (s i)⁻¹ * w * s i = (s j)⁻¹ * w * s j → w = 1) :
    Nat.card ι ≤ finrank K W := by
  have hfin : ∀ u ∈ (U : Set L), IsOfFinOrder u := fun u hu =>
    U.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : U))
  obtain ⟨χ, v, hv0, hv, hχ⟩ := exists_weight_ne_one ρ (U := (U : Set L)) hU hfin hu₀ hρu₀
  refine card_le_finrank_of_conj_weight ρ hv0 hv s hs ?_
  intro i j hij
  by_contra hne
  apply hχ
  -- the "difference" of the two conjugations is a bijection of `U`
  let δ : U → U := fun w => ⟨(s i)⁻¹ * w * s i * ((s j)⁻¹ * w * s j)⁻¹,
    U.mul_mem (hs i w w.2) (U.inv_mem (hs j w w.2))⟩
  have hδ : Function.Injective δ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h := congrArg Subtype.val hab
    simp only [δ] at h
    have hxa := hs i a ha
    have hya := hs j a ha
    have hxb := hs i b hb
    have hyb := hs j b hb
    set x := (s i)⁻¹ * a * s i
    set y := (s j)⁻¹ * a * s j
    set z := (s i)⁻¹ * b * s i
    set t := (s j)⁻¹ * b * s j
    have hx : x = z * (t⁻¹ * y) := by
      calc x = (x * y⁻¹) * y := by group
        _ = (z * t⁻¹) * y := by rw [h]
        _ = z * (t⁻¹ * y) := by group
    have hzc : z * (t⁻¹ * y) = (t⁻¹ * y) * z := hU z hxb _ (U.mul_mem (U.inv_mem hyb) hya)
    have hty : t⁻¹ * y = y * t⁻¹ := hU _ (U.inv_mem hyb) y hya
    have key : (s i)⁻¹ * (a * b⁻¹) * s i = (s j)⁻¹ * (a * b⁻¹) * s j := by
      calc (s i)⁻¹ * (a * b⁻¹) * s i = x * z⁻¹ := by simp only [x, z]; group
        _ = y * t⁻¹ := by rw [hx, hzc, mul_inv_cancel_right, hty]
        _ = (s j)⁻¹ * (a * b⁻¹) * s j := by simp only [y, t]; group
    have h1 := hfpf i j hne (a * b⁻¹) (U.mul_mem ha (U.inv_mem hb)) key
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hδ) ⟨u₀, hu₀⟩
  have hw' : u₀ = (s i)⁻¹ * w * s i * ((s j)⁻¹ * w * s j)⁻¹ := (congrArg Subtype.val hw).symm
  have hA := hs i w w.2
  have hB := hs j w w.2
  have hBi := U.inv_mem hB
  have h1 := weight_mul ρ hv0 (hv _ hA) (hv _ hBi) (hv _ (U.mul_mem hA hBi))
  have h2 := weight_inv_mul ρ hv0 (hv _ hB) (hv _ hBi) (hv _ U.one_mem)
  rw [hw', h1, hij w w.2, mul_comm]
  exact h2

end FPF

/-- `t⁻¹ * a * t` is a `p`-element if `a` is. -/
theorem IsPElement.conj' {G : Type*} [Group G] {p : ℕ} {a : G} (ha : IsPElement p a) (t : G) :
    IsPElement p (t⁻¹ * a * t) := by
  simpa using ha.conj t⁻¹

section Cover

variable {L X : Type*} [Group L] [Group X] {π : L →* X} {p : ℕ}

/-- The lift of an abelian subgroup of `p`-elements along a central extension of order prime to
`p`, as a homomorphism (`pLift` is multiplicative on commuting `p`-elements). -/
noncomputable def specialLiftHom (hπ : IsCoprimeCentralExt π p) (E : Subgroup X)
    (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hEp : ∀ a ∈ E, IsPElement p a) : E →* L where
  toFun e := pLift π p e
  map_one' := pLift_one hπ
  map_mul' a b := pLift_mul hπ (hEp a a.2) (hEp b b.2) (hE a a.2 b b.2)

/-- **The fixed-point-free bound on covers.** Data in `X`: an abelian subgroup `E` of
`p`-elements with `e₀ ∈ E`, `e₀ ≠ 1`, and `t : ι → X` normalizing `E` such that for `i ≠ j` no
nontrivial `w ∈ E` has `t i⁻¹ w t i = t j⁻¹ w t j`. For a central extension `π : L →* X` of a
finite group with kernel of order prime to `p` and a faithful `ρ`, `|ι| ≤ dim W`. -/
theorem card_le_finrank_of_fpf_of_cover {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [IsAlgClosed K] [CharZero K] [FiniteDimensional K W] [Finite L]
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    (E : Subgroup X) (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hEp : ∀ a ∈ E, IsPElement p a)
    {e₀ : X} (he₀ : e₀ ∈ E) (he₀1 : e₀ ≠ 1) {ι : Type*} [Finite ι] (t : ι → X)
    (ht : ∀ i, ∀ e ∈ E, (t i)⁻¹ * e * t i ∈ E)
    (hfpf : ∀ i j, i ≠ j → ∀ w ∈ E, (t i)⁻¹ * w * t i = (t j)⁻¹ * w * t j → w = 1) :
    Nat.card ι ≤ finrank K W := by
  set U := (specialLiftHom hπ E hE hEp).range
  have hmemU : ∀ u ∈ U, ∃ a ∈ E, u = pLift π p a := by
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  have hliftU : ∀ a ∈ E, pLift π p a ∈ U := fun a ha => ⟨⟨a, ha⟩, rfl⟩
  have hU : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := hmemU x hx
    obtain ⟨b, hb, rfl⟩ := hmemU y hy
    exact commute_pLift hπ (hEp a ha) (hEp b hb) (hE a ha b hb)
  choose s hs using fun i => hπ.surjective (t i)
  have hconj : ∀ i, ∀ a ∈ E, (s i)⁻¹ * pLift π p a * s i = pLift π p ((t i)⁻¹ * a * t i) := by
    intro i a ha
    have h1 := pLift_conj hπ (hEp a ha) (s i)⁻¹
    rw [map_inv, hs i, inv_inv, inv_inv] at h1
    exact h1.symm
  refine card_le_finrank_of_fpf ρ U hU (hliftU e₀ he₀) (fun h1 => ?_) s ?_ ?_
  · exact pLift_ne_one hπ (hEp e₀ he₀) he₀1 (hρ (h1.trans (map_one ρ).symm))
  · intro i u hu
    obtain ⟨a, ha, rfl⟩ := hmemU u hu
    rw [hconj i a ha]
    exact hliftU _ (ht i a ha)
  · intro i j hij w hw hw'
    obtain ⟨a, ha, rfl⟩ := hmemU w hw
    rw [hconj i a ha, hconj j a ha] at hw'
    have h2 := congrArg π hw'
    rw [map_pLift hπ ((hEp a ha).conj' (t i)), map_pLift hπ ((hEp a ha).conj' (t j))] at h2
    rw [hfpf i j hij a ha h2, pLift_one hπ]

end Cover

/-- **A fixed-point-free family bounds every cover**: with the data of
`card_le_finrank_of_fpf_of_cover` in `X` (`p` prime), every faithful irreducible complex
representation of every finite perfect central extension of `X` has dimension at least
`min p |ι|`. -/
theorem degreeBound_of_fpf {X : Type*} [Group X] {p : ℕ} [hp : Fact p.Prime] (E : Subgroup X)
    (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hEp : ∀ a ∈ E, IsPElement p a) {e₀ : X}
    (he₀ : e₀ ∈ E) (he₀1 : e₀ ≠ 1) {ι : Type*} [Finite ι] (t : ι → X)
    (ht : ∀ i, ∀ e ∈ E, (t i)⁻¹ * e * t i ∈ E)
    (hfpf : ∀ i j, i ≠ j → ∀ w ∈ E, (t i)⁻¹ * w * t i = (t j)⁻¹ * w * t j → w = 1) :
    DegreeBound X (min p (Nat.card ι)) := by
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  by_cases hc : Nat.Coprime p (Nat.card π.ker)
  · exact (min_le_right _ _).trans (card_le_finrank_of_fpf_of_cover ⟨hπ, hker, hc⟩ ρ hρ E hE hEp
      he₀ he₀1 t ht hfpf)
  · have hdvd : p ∣ Nat.card π.ker := (Nat.Prime.dvd_iff_not_coprime hp.out).mpr hc
    exact (min_le_left _ _).trans (le_finrank_of_dvd_natCard_ker hker ρ hρ hirr hdvd)

/-- In a group, an element commuting with a generator `w` of `⟨x⟩` (`x` of prime order `p`,
`w ≠ 1`) commutes with `x`. -/
theorem commute_of_commute_of_mem_zpowers {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
    {x : G} (hx : orderOf x = p) {w : G} (hw : w ∈ Subgroup.zpowers x) (hw1 : w ≠ 1) {g : G}
    (hg : g * w = w * g) : g * x = x * g := by
  have hwx : orderOf w = p := by
    have hdvd : orderOf w ∣ p := hx ▸ orderOf_dvd_of_mem_zpowers hw
    rcases (Nat.dvd_prime hp.out).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hxw : x ∈ Subgroup.zpowers w := by
    have hle : Subgroup.zpowers w ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hw
    have hcard : Nat.card (Subgroup.zpowers x) ≤ Nat.card (Subgroup.zpowers w) := by
      rw [Nat.card_zpowers, Nat.card_zpowers, hx, hwx]
    have : Finite (Subgroup.zpowers x) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [Nat.card_zpowers, hx]
      exact hp.out.ne_zero
    rw [Subgroup.eq_of_le_of_card_ge hle hcard]
    exact Subgroup.mem_zpowers x
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxw
  exact ((Commute.zpow_right hg n)).eq

/-- **The Sylow certificate** (plan §5, row Tits): let `X` be a finite group, `x ∈ X` of prime
order `p` with `p² ∤ |X|`, whose centralizer is `⟨x⟩`. Then every faithful irreducible complex
representation of every finite perfect central extension of `X` has dimension at least
`(|X| / p) % p`. (The normalizer `N` of `P = ⟨x⟩` has `|N : P| ≡ |X| / p (mod p)` by Sylow's
theorem; a transversal of `P` in `N` is a fixed-point-free family on `P`.) -/
theorem degreeBound_of_self_centralizing {X : Type*} [Group X] [Finite X] {p : ℕ}
    [hp : Fact p.Prime] {x : X} (hx : orderOf x = p)
    (hC : ∀ g : X, g * x = x * g → g ∈ Subgroup.zpowers x) (hp2 : ¬ p ^ 2 ∣ Nat.card X) :
    DegreeBound X ((Nat.card X / p) % p) := by
  set P := Subgroup.zpowers x with hPdef
  have hPcard : Nat.card P = p := by rw [Nat.card_zpowers, hx]
  have hpX : p ∣ Nat.card X := by
    rw [← hPcard]
    exact Subgroup.card_subgroup_dvd_card P
  -- `P` is a Sylow subgroup
  have hfact : (Nat.card X).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card X).factorization p :=
      (hp.out.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hpX
    have h2 : (Nat.card X).factorization p < 2 := by
      by_contra h
      exact hp2 ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr (by omega))
    omega
  let S : Sylow p X := Sylow.ofCard P (by rw [hPcard, hfact, pow_one])
  have hSP : (S : Subgroup X) = P := Sylow.coe_ofCard _ _
  set N := Subgroup.normalizer (P : Set X)
  have hindex : N.index ≡ 1 [MOD p] := by
    have h1 := card_sylow_modEq_one p X
    rw [Sylow.card_eq_index_normalizer S] at h1
    have h2 : (Subgroup.normalizer ((S : Subgroup X) : Set X)).index ≡ 1 [MOD p] := h1
    rwa [hSP] at h2
  have hPN : P ≤ N := Subgroup.le_normalizer
  -- `|N| = p * e` with `e = |N : P|`
  set e := (P.subgroupOf N).index
  have hNcard : Nat.card N = p * e := by
    rw [← Subgroup.card_mul_index (P.subgroupOf N),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv, hPcard]
  have hXcard : Nat.card X = p * e * N.index := by
    rw [← hNcard, Subgroup.card_mul_index]
  have hm : Nat.card X / p = e * N.index := by
    rw [hXcard, mul_assoc, Nat.mul_div_cancel_left _ hp.out.pos]
  have he_mod : e % p = (Nat.card X / p) % p := by
    rw [hm, Nat.mul_mod, hindex, Nat.mod_eq_of_lt hp.out.one_lt, mul_one, Nat.mod_mod]
  have he_le : (Nat.card X / p) % p ≤ e := he_mod ▸ Nat.mod_le e p
  -- the transversal
  let ι := N ⧸ P.subgroupOf N
  have hι : Nat.card ι = e := rfl
  let t : ι → X := fun i => ((Quotient.out i : N) : X)
  have htN : ∀ i, t i ∈ N := fun i => (Quotient.out i : N).2
  have hnorm : ∀ g ∈ N, ∀ a ∈ P, g⁻¹ * a * g ∈ P := by
    intro g hg a ha
    have := (Subgroup.mem_normalizer_iff.mp (N.inv_mem hg) a).mp ha
    simpa using this
  have hxp : x ^ p = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hPp : ∀ a ∈ P, IsPElement p a := by
    intro a ha
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact ⟨1, by rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp,
      one_zpow]⟩
  have hPab : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := by
    intro a ha b hb
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ((Commute.refl x).zpow_zpow m n).eq
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    exact hp.out.one_lt.ne hx
  have hfpf : ∀ i j, i ≠ j → ∀ w ∈ P, (t i)⁻¹ * w * t i = (t j)⁻¹ * w * t j → w = 1 := by
    intro i j hij w hw hw'
    by_contra hw1
    apply hij
    have hcomm : (t j * (t i)⁻¹) * w = w * (t j * (t i)⁻¹) := by
      calc t j * (t i)⁻¹ * w = t j * ((t i)⁻¹ * w * t i) * (t i)⁻¹ := by group
        _ = t j * ((t j)⁻¹ * w * t j) * (t i)⁻¹ := by rw [hw']
        _ = w * (t j * (t i)⁻¹) := by group
    have h1 : t j * (t i)⁻¹ ∈ P :=
      hC _ (commute_of_commute_of_mem_zpowers hx hw hw1 hcomm)
    have h2 : (t i)⁻¹ * t j ∈ P := by
      have := hnorm (t i) (htN i) _ h1
      simpa [mul_assoc] using this
    rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa using h2
  have hD := degreeBound_of_fpf P hPab hPp (Subgroup.mem_zpowers x) hx1 t
    (fun i e he => hnorm (t i) (htN i) e he) hfpf
  rw [hι] at hD
  refine hD.mono ?_
  have : (Nat.card X / p) % p < p := Nat.mod_lt _ hp.out.pos
  exact le_min this.le he_le

end ShortestVectorLIP.Degree
