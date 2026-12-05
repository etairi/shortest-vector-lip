import ShortestVectorLIP.Groups.TheoremE.Linear.CommPairing
import ShortestVectorLIP.Groups.HM16.Defs

/-!
# Theorem E: the action on `M / Z` (M10, work package D)

The bound `[G : M C_G(M)] ≤ |GL_{2m}(q)|` of the primitive case with `F(G) > Z(G)` of statement
(A) of Theorem E (`docs/notes/M10-study.md`, §5.2), in group-theoretic form: `Z` is a central
subgroup of a finite group `Γ`, `M ⊇ Z` is normal with `⁅M, M⁆ ⊆ Z`, `Z(M) ≤ Z`, and `M / Z`
has exponent `q`.

## Main results

* `natCard_eq_pow_and_natCard_addAut_le`: a finite `ℤ/q`-vector space of dimension `d` has
  `q^d` elements and at most `|GL_d(q)|` additive automorphisms (they are linear).
* `exists_natCard_eq_pow_and_natCard_mulAut_le`: a finite commutative group `E` of exponent
  dividing a prime `q` has order `q^d` and at most `|GL_d(q)|` automorphisms.
* `conjQuotAut hZ M g`: conjugation by `g` as an automorphism of `M ⧸ Z`.
* `commModSubgroup Z M`: the elements `g` with `⁅g, M⁆ ⊆ Z`, that is, the kernel of the action
  of `Γ` on `M ⧸ Z`; `index_commModSubgroup_le_natCard_mulAut`: its index is at most
  `|Aut(M ⧸ Z)|`.
* `exists_index_sup_centralizer_le_GL`: `[M : Z] = q^d` and `[Γ : M C(M)] ≤ |GL_d(q)|`. With the
  kernel claim `mem_sup_centralizer_of_commutator_mem` (`Linear/CommPairing.lean`), the kernel
  of the action is `M C(M)`.

## References

* `docs/notes/M10-study.md`, §5.2 (primitive case, `F(G) > Z(G)`).
-/

namespace ShortestVectorLIP.TheoremE

open scoped commutatorElement
open Matrix

section ElementaryAbelian

/-- The automorphisms of a finite group form a finite set. -/
theorem finite_mulAut_of_finite (E : Type*) [Group E] [Finite E] : Finite (MulAut E) :=
  Finite.of_injective (fun σ : MulAut E => σ.toEquiv) fun _ _ h =>
    MulEquiv.ext fun x => congrFun (congrArg DFunLike.coe h) x

/-- **Automorphisms of a vector space over `ℤ/q`.** A finite `ℤ/q`-module `A` (`q` prime) of
dimension `d` has `q^d` elements and at most `|GL_d(q)|` additive automorphisms, since these
are `ℤ/q`-linear. -/
theorem natCard_eq_pow_and_natCard_addAut_le {q : ℕ} [Fact q.Prime] {A : Type*}
    [AddCommGroup A] [Module (ZMod q) A] [Finite A] :
    Nat.card A = q ^ Module.finrank (ZMod q) A ∧
      Nat.card (A ≃+ A) ≤ Nat.card (GL (Fin (Module.finrank (ZMod q) A)) (ZMod q)) := by
  set d := Module.finrank (ZMod q) A with hd
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_zmod q]
    exact Module.natCard_eq_pow_finrank
  · let e : A ≃ₗ[ZMod q] (Fin d → ZMod q) :=
      LinearEquiv.ofFinrankEq A _ (Module.finrank_fin_fun (ZMod q)).symm
    let φ : (A ≃+ A) → ((Fin d → ZMod q) ≃ₗ[ZMod q] (Fin d → ZMod q)) := fun σ =>
      HM16.conjEquiv e (σ.toLinearEquiv (ZMod.map_smul σ))
    have hφ : Function.Injective φ := by
      intro σ σ' h
      have h1 := (HM16.conjEquiv e).injective h
      exact AddEquiv.ext fun a => DFunLike.congr_fun h1 a
    have : Finite ((Fin d → ZMod q) ≃ₗ[ZMod q] (Fin d → ZMod q)) :=
      Finite.of_equiv _ (HM16.glEquiv (Fin d) (ZMod q)).toEquiv
    calc Nat.card (A ≃+ A)
        ≤ Nat.card ((Fin d → ZMod q) ≃ₗ[ZMod q] (Fin d → ZMod q)) :=
          Nat.card_le_card_of_injective φ hφ
      _ = Nat.card (GL (Fin d) (ZMod q)) :=
          Nat.card_congr (HM16.glEquiv (Fin d) (ZMod q)).toEquiv.symm

/-- **Automorphisms of an elementary abelian group.** A finite commutative group `E` of exponent
dividing the prime `q` has order `q^d` and at most `|GL_d(q)|` automorphisms: it is a
`d`-dimensional vector space over `ℤ/q` (`natCard_eq_pow_and_natCard_addAut_le`). -/
theorem exists_natCard_eq_pow_and_natCard_mulAut_le {E : Type*} [CommGroup E] [Finite E]
    {q : ℕ} (hq : q.Prime) (hexp : ∀ x : E, x ^ q = 1) :
    ∃ d : ℕ, Nat.card E = q ^ d ∧ Nat.card (MulAut E) ≤ Nat.card (GL (Fin d) (ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h := @natCard_eq_pow_and_natCard_addAut_le q _ (Additive E) _
    (AddCommGroup.zmodModule fun x => by
      change Additive.ofMul (Additive.toMul x ^ q) = Additive.ofMul 1
      rw [hexp])
    (Finite.of_equiv E Additive.ofMul)
  refine ⟨_, (Nat.card_congr Additive.ofMul).trans h.1, ?_⟩
  calc Nat.card (MulAut E) = Nat.card (Additive E ≃+ Additive E) :=
        Nat.card_congr MulEquiv.toAdditive
    _ ≤ _ := h.2

end ElementaryAbelian

section ConjQuot

variable {Γ : Type*} [Group Γ] {Z : Subgroup Γ}

/-- Conjugation fixes the elements of a central subgroup. -/
theorem conjNormal_eq_self_of_mem (hZ : Z ≤ Subgroup.center Γ) {M : Subgroup Γ} [M.Normal]
    (g : Γ) {y : M} (hy : (y : Γ) ∈ Z) : MulAut.conjNormal g y = y :=
  Subtype.ext (by
    rw [MulAut.conjNormal_apply, Subgroup.mem_center_iff.mp (hZ hy) g, mul_inv_cancel_right])

/-- Conjugation by `g` maps `Z ∩ M` onto itself (it fixes it pointwise). -/
theorem map_conjNormal_subgroupOf (hZ : Z ≤ Subgroup.center Γ) (M : Subgroup Γ) [M.Normal]
    (g : Γ) : (Z.subgroupOf M).map (MulAut.conjNormal g : M ≃* M) = Z.subgroupOf M := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (y : Γ) ∈ Z := Subgroup.mem_subgroupOf.mp hy
    change MulAut.conjNormal g y ∈ Z.subgroupOf M
    rwa [conjNormal_eq_self_of_mem hZ g hy']
  · intro hx
    exact ⟨x, hx, conjNormal_eq_self_of_mem hZ g (Subgroup.mem_subgroupOf.mp hx)⟩

variable [Z.Normal]

/-- **Conjugation by `g` on `M ⧸ Z`**, for `M` normal and `Z` central. -/
noncomputable def conjQuotAut (hZ : Z ≤ Subgroup.center Γ) (M : Subgroup Γ) [M.Normal] (g : Γ) :
    MulAut (M ⧸ Z.subgroupOf M) :=
  QuotientGroup.congr (Z.subgroupOf M) (Z.subgroupOf M) (MulAut.conjNormal g)
    (map_conjNormal_subgroupOf hZ M g)

/-- `conjQuotAut hZ M g` maps the coset of `x` to the coset of `g x g⁻¹`. -/
theorem conjQuotAut_mk (hZ : Z ≤ Subgroup.center Γ) (M : Subgroup Γ) [M.Normal] (g : Γ)
    (x : M) :
    conjQuotAut hZ M g (QuotientGroup.mk x) = QuotientGroup.mk (MulAut.conjNormal g x) :=
  rfl

/-- **The kernel of the action on `M ⧸ Z`**: the elements `g` with `⁅g, x⁆ ∈ Z` for all
`x ∈ M`. -/
def commModSubgroup (Z M : Subgroup Γ) [Z.Normal] : Subgroup Γ where
  carrier := {g | ∀ x ∈ M, ⁅g, x⁆ ∈ Z}
  mul_mem' := by
    intro a b ha hb x hx
    rw [HM16.commutator_mul_left_eq]
    exact Z.mul_mem (‹Z.Normal›.conj_mem _ (hb x hx) a) (ha x hx)
  one_mem' := by
    intro x _
    rw [commutatorElement_one_left]
    exact Z.one_mem
  inv_mem' := by
    intro a ha x hx
    rw [HM16.commutator_inv_left_eq]
    have := ‹Z.Normal›.conj_mem _ (Z.inv_mem (ha x hx)) a⁻¹
    rwa [inv_inv] at this

/-- Membership in `commModSubgroup Z M`. -/
theorem mem_commModSubgroup {M : Subgroup Γ} {g : Γ} :
    g ∈ commModSubgroup Z M ↔ ∀ x ∈ M, ⁅g, x⁆ ∈ Z :=
  Iff.rfl

/-- Two elements inducing the same automorphism of `M ⧸ Z` differ by an element of
`commModSubgroup Z M`. -/
theorem inv_mul_mem_commModSubgroup_of_conjQuotAut_eq (hZ : Z ≤ Subgroup.center Γ)
    {M : Subgroup Γ} [M.Normal] {g h : Γ} (hgh : conjQuotAut hZ M g = conjQuotAut hZ M h) :
    g⁻¹ * h ∈ commModSubgroup Z M := by
  intro x hx
  have h1 := congrArg (fun σ : MulAut (M ⧸ Z.subgroupOf M) => σ (QuotientGroup.mk ⟨x, hx⟩)) hgh
  simp only [conjQuotAut_mk] at h1
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
    MulAut.conjNormal_apply, MulAut.conjNormal_apply] at h1
  have : ⁅g⁻¹ * h, x⁆ = (x * g⁻¹) * ((g * x * g⁻¹)⁻¹ * (h * x * h⁻¹)) * (x * g⁻¹)⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [this]
  exact ‹Z.Normal›.conj_mem _ h1 _

/-- **`[Γ : K] ≤ |Aut(M ⧸ Z)|`** for the kernel `K = commModSubgroup Z M` of the action of `Γ` on
`M ⧸ Z` by conjugation. -/
theorem index_commModSubgroup_le_natCard_mulAut [Finite Γ] (hZ : Z ≤ Subgroup.center Γ)
    (M : Subgroup Γ) [M.Normal] :
    (commModSubgroup Z M).index ≤ Nat.card (MulAut (M ⧸ Z.subgroupOf M)) := by
  have := finite_mulAut_of_finite (M ⧸ Z.subgroupOf M)
  let Φ : Γ ⧸ commModSubgroup Z M → MulAut (M ⧸ Z.subgroupOf M) := fun c =>
    conjQuotAut hZ M (Quotient.out c)
  have hΦ : Function.Injective Φ := by
    intro c c' h
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
    exact inv_mul_mem_commModSubgroup_of_conjQuotAut_eq hZ h
  exact Nat.card_le_card_of_injective Φ hΦ

/-- `M ⧸ Z` is commutative when `⁅M, M⁆ ⊆ Z`. -/
theorem quotient_mul_comm_of_commutator_mem {M : Subgroup Γ}
    (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z) (a b : M ⧸ Z.subgroupOf M) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with | H x =>
  induction b using QuotientGroup.induction_on with | H y =>
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have h := hM _ (M.inv_mem y.2) _ (M.inv_mem x.2)
  have : (((x * y)⁻¹ * (y * x) : M) : Γ) = ⁅(y : Γ)⁻¹, (x : Γ)⁻¹⁆ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
    group
  rw [this]
  exact h

/-- **`[Γ : M C(M)] ≤ |GL_d(q)|` with `[M : Z] = q^d`** (§5.2: "the kernel of `G → GL(M/Z(G))`
is `M C_G(M)`"). Here `Z` is central in the finite group `Γ` with an injective character
`j : Z →* L` into a field, `M ⊇ Z` is normal, `⁅M, M⁆ ⊆ Z`, `Z(M) ≤ Z`, and `x^q ∈ Z` for
`x ∈ M`, `q` prime. -/
theorem exists_index_sup_centralizer_le_GL [Finite Γ] (hZ : Z ≤ Subgroup.center Γ)
    {L : Type*} [Field L] {j : Z →* L} (hj : Function.Injective j) {M : Subgroup Γ} [M.Normal]
    (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z) (hcen : ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → x ∈ Z)
    {q : ℕ} (hq : q.Prime) (hexp : ∀ x ∈ M, x ^ q ∈ Z) :
    ∃ d : ℕ, Z.relIndex M = q ^ d ∧
      (M ⊔ Subgroup.centralizer (M : Set Γ)).index ≤ Nat.card (GL (Fin d) (ZMod q)) := by
  have hexpE : ∀ a : M ⧸ Z.subgroupOf M, a ^ q = 1 := by
    intro a
    induction a using QuotientGroup.induction_on with | H x =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact hexp _ x.2
  let _ : CommGroup (M ⧸ Z.subgroupOf M) :=
    { (inferInstance : Group (M ⧸ Z.subgroupOf M)) with
      mul_comm := quotient_mul_comm_of_commutator_mem hM }
  obtain ⟨d, hcard, haut⟩ := exists_natCard_eq_pow_and_natCard_mulAut_le hq hexpE
  refine ⟨d, hcard, ?_⟩
  have hle : commModSubgroup Z M ≤ M ⊔ Subgroup.centralizer (M : Set Γ) := fun g hg =>
    mem_sup_centralizer_of_commutator_mem hZ hj hM hcen hg
  calc (M ⊔ Subgroup.centralizer (M : Set Γ)).index ≤ (commModSubgroup Z M).index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (Subgroup.index_dvd_of_le hle)
    _ ≤ Nat.card (MulAut (M ⧸ Z.subgroupOf M)) := index_commModSubgroup_le_natCard_mulAut hZ M
    _ ≤ Nat.card (GL (Fin d) (ZMod q)) := haut

end ConjQuot

end ShortestVectorLIP.TheoremE
