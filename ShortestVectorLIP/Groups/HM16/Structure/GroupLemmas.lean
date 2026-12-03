import Mathlib

/-!
# Group-theoretic lemmas for the structure of primitive solvable groups (M5, WS1)

General facts about subgroups of a group `Γ` used for [Sup76, §§19–20] and [Ser96, Lemma 2.2].
A subgroup `H` is *normalized* by `G` when `g h g⁻¹ ∈ H` for all `g ∈ G`, `h ∈ H`.

## Main results

* `HM16.isSolvable_sup_of_normalizes`: if `G` normalizes `N` and both are solvable, then
  `G ⊔ N` is solvable (via the semidirect product `N ⋊ G`).
* `HM16.normalizes_sup`: the join of two subgroups normalized by `G` is normalized by `G`.
* `HM16.commutator_mem_of_mem_closure`: if a set `S` centralizes `A` and its commutators lie in
  `A`, then the commutators of `⟨S⟩` lie in `A`.
* `HM16.exists_abelian_mod`: a solvable group `G` normalizing `A < Y` with `A` central in `Y`
  normalizes some `A < Y₁ ≤ Y` with `⁅Y₁, Y₁⁆ ≤ A` ([Sup76, Thm 19.3], the derived-series step).
* `HM16.natCard_monoidHom_le`: a finite group `P` has at most `|P|` homomorphisms into a field
  (Dedekind's independence of characters).
* Commutator identities `HM16.commutator_mul_left_eq` etc.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

section Commutators

variable {Γ : Type*} [Group Γ]

theorem commutator_mul_left_eq (x x' y : Γ) : ⁅x * x', y⁆ = x * ⁅x', y⁆ * x⁻¹ * ⁅x, y⁆ := by
  simp only [commutatorElement_def]
  group

theorem commutator_inv_left_eq (x y : Γ) : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x := by
  simp only [commutatorElement_def]
  group

theorem commutator_mul_right_eq (x y y' : Γ) : ⁅x, y * y'⁆ = ⁅x, y⁆ * y * ⁅x, y'⁆ * y⁻¹ := by
  simp only [commutatorElement_def]
  group

theorem commutator_inv_right_eq (x y : Γ) : ⁅x, y⁻¹⁆ = y⁻¹ * ⁅x, y⁆⁻¹ * y := by
  simp only [commutatorElement_def]
  group

theorem commutator_inv_eq (x y : Γ) : ⁅x, y⁆⁻¹ = ⁅y, x⁆ := by
  simp only [commutatorElement_def]
  group

/-- If `⁅x, y⁆` commutes with `x`, then `⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n`. -/
theorem commutator_pow_left_eq {x y : Γ} (h : x * ⁅x, y⁆ = ⁅x, y⁆ * x) (n : ℕ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', commutator_mul_left_eq, ih, pow_succ]
    have hc : x * ⁅x, y⁆ ^ n = ⁅x, y⁆ ^ n * x := ((show Commute x ⁅x, y⁆ from h).pow_right n).eq
    rw [hc, mul_inv_cancel_right]

/-- If `⁅x, y⁆` commutes with `y`, then `⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n`. -/
theorem commutator_pow_right_eq {x y : Γ} (h : y * ⁅x, y⁆ = ⁅x, y⁆ * y) (n : ℕ) :
    ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, commutator_mul_right_eq, ih, pow_succ]
    have hc : y ^ n * ⁅x, y⁆ = ⁅x, y⁆ * y ^ n :=
      ((show Commute y ⁅x, y⁆ from h).pow_left n).eq
    rw [mul_assoc (⁅x, y⁆ ^ n), hc, ← mul_assoc, mul_inv_cancel_right]

end Commutators

section Normalizes

variable {Γ : Type*} [Group Γ]

/-- The join of two subgroups normalized by `G` is normalized by `G`. -/
theorem normalizes_sup {G H₁ H₂ : Subgroup Γ} (h₁ : ∀ g ∈ G, ∀ x ∈ H₁, g * x * g⁻¹ ∈ H₁)
    (h₂ : ∀ g ∈ G, ∀ x ∈ H₂, g * x * g⁻¹ ∈ H₂) :
    ∀ g ∈ G, ∀ x ∈ H₁ ⊔ H₂, g * x * g⁻¹ ∈ H₁ ⊔ H₂ := by
  intro g hg x hx
  have hle : H₁ ⊔ H₂ ≤ (H₁ ⊔ H₂).comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun y hy => Subgroup.mem_comap.mpr (Subgroup.mem_sup_left (h₁ g hg y hy)))
      (fun y hy => Subgroup.mem_comap.mpr (Subgroup.mem_sup_right (h₂ g hg y hy)))
  exact Subgroup.mem_comap.mp (hle hx)

/-- The closure of a set stable under conjugation by `G` is normalized by `G`. -/
theorem normalizes_closure {G : Subgroup Γ} {S : Set Γ} (hS : ∀ g ∈ G, ∀ x ∈ S, g * x * g⁻¹ ∈ S) :
    ∀ g ∈ G, ∀ x ∈ Subgroup.closure S, g * x * g⁻¹ ∈ Subgroup.closure S := by
  intro g hg x hx
  have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun y hy => Subgroup.mem_comap.mpr
      (Subgroup.subset_closure (hS g hg y hy))
  exact Subgroup.mem_comap.mp (hle hx)

/-- The conjugation action of `G` on a subgroup `N` normalized by `G`. -/
def conjActionOfNormalizes (G N : Subgroup Γ) (h : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    G →* MulAut N where
  toFun g :=
    { toFun := fun n => ⟨g * n * g⁻¹, h g g.2 n n.2⟩
      invFun := fun n => ⟨(g : Γ)⁻¹ * n * (g : Γ)⁻¹⁻¹, h _ (G.inv_mem g.2) n n.2⟩
      left_inv := fun n => Subtype.ext (by simp [mul_assoc])
      right_inv := fun n => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun n m => Subtype.ext (by simp [mul_assoc]) }
  map_one' := by
    ext n
    simp
  map_mul' g g' := by
    ext n
    simp [mul_assoc]

/-- **Solvable joins.** If `G` normalizes `N` and both are solvable, then `G ⊔ N` is solvable. -/
theorem isSolvable_sup_of_normalizes {G N : Subgroup Γ} (hG : Group.IsSolvable G)
    (hN : Group.IsSolvable N) (h : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    Group.IsSolvable ↥(G ⊔ N) := by
  let φ := conjActionOfNormalizes G N h
  let f : N ⋊[φ] G →* Γ := SemidirectProduct.lift N.subtype G.subtype fun g => by
    ext n
    rfl
  have hsd : Group.IsSolvable (N ⋊[φ] G) :=
    Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
      (by rw [SemidirectProduct.range_inl_eq_ker_rightHom])
  have hrange : f.range = G ⊔ N := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      change (x.left : Γ) * (x.right : Γ) ∈ G ⊔ N
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right x.left.2) (Subgroup.mem_sup_left x.right.2)
    · intro g hg
      refine ⟨SemidirectProduct.inr ⟨g, hg⟩, ?_⟩
      rw [SemidirectProduct.lift_inr]
      rfl
    · intro n hn
      refine ⟨SemidirectProduct.inl ⟨n, hn⟩, ?_⟩
      rw [SemidirectProduct.lift_inl]
      rfl
  have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  exact Group.isSolvable_of_surjective (f := (MulEquiv.subgroupCongr hrange).toMonoidHom)
    (MulEquiv.subgroupCongr hrange).surjective

end Normalizes

section Closure

variable {Γ : Type*} [Group Γ]

/-- **Commutators of a generated subgroup.** If every element of `S` commutes with every element
of `A` and all commutators of elements of `S` lie in `A`, then the same holds for `⟨S⟩`. -/
theorem commutator_mem_of_mem_closure {A : Subgroup Γ} {S : Set Γ}
    (hSA : ∀ s ∈ S, ∀ a ∈ A, s * a = a * s) (hS : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ A) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, ⁅x, y⁆ ∈ A := by
  have hZ : Subgroup.closure S ≤ Subgroup.centralizer (A : Set Γ) :=
    (Subgroup.closure_le _).mpr fun s hs a ha => (hSA s hs a ha).symm
  have hcomm : ∀ z ∈ Subgroup.closure S, ∀ a ∈ A, z * a * z⁻¹ = a := fun z hz a ha => by
    rw [(Subgroup.mem_centralizer_iff.mp (hZ hz) a ha).symm, mul_inv_cancel_right]
  -- first argument in `⟨S⟩`, second in `S`
  have step1 : ∀ y ∈ S, ∀ x ∈ Subgroup.closure S, ⁅x, y⁆ ∈ A := by
    intro y hy x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hS x hx y hy
    | one => simp
    | mul x x' hx hx' ihx ihx' =>
      rw [commutator_mul_left_eq, hcomm x hx _ ihx']
      exact A.mul_mem ihx' ihx
    | inv x hx ihx =>
      rw [commutator_inv_left_eq]
      have := hcomm x⁻¹ (Subgroup.inv_mem _ hx) _ (A.inv_mem ihx)
      rw [inv_inv] at this
      rw [this]
      exact A.inv_mem ihx
  intro x hx y hy
  induction hy using Subgroup.closure_induction with
  | mem y hy => exact step1 y hy x hx
  | one => simp
  | mul y y' hy hy' ihy ihy' =>
    rw [commutator_mul_right_eq, mul_assoc, mul_assoc, ← mul_assoc y, hcomm y hy _ ihy']
    exact A.mul_mem ihy ihy'
  | inv y hy ihy =>
    rw [commutator_inv_right_eq]
    have := hcomm y⁻¹ (Subgroup.inv_mem _ hy) _ (A.inv_mem ihy)
    rw [inv_inv] at this
    rw [this]
    exact A.inv_mem ihy

/-- Version of `commutator_mem_of_mem_closure` for the join of two subgroups. -/
theorem commutator_mem_of_mem_sup {A H₁ H₂ : Subgroup Γ}
    (hA : ∀ s ∈ (H₁ : Set Γ) ∪ H₂, ∀ a ∈ A, s * a = a * s)
    (hS : ∀ x ∈ (H₁ : Set Γ) ∪ H₂, ∀ y ∈ (H₁ : Set Γ) ∪ H₂, ⁅x, y⁆ ∈ A) :
    ∀ x ∈ H₁ ⊔ H₂, ∀ y ∈ H₁ ⊔ H₂, ⁅x, y⁆ ∈ A := by
  have h : H₁ ⊔ H₂ = Subgroup.closure ((H₁ : Set Γ) ∪ H₂) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [h]
  exact commutator_mem_of_mem_closure hA hS

end Closure

section Derived

variable {Γ : Type*} [Group Γ]

/-- The iterated commutator subgroups `Y, ⁅Y, Y⁆, …` of a subgroup `Y ≤ Γ`. -/
def iterCommutator (Y : Subgroup Γ) : ℕ → Subgroup Γ
  | 0 => Y
  | n + 1 => ⁅iterCommutator Y n, iterCommutator Y n⁆

theorem iterCommutator_le (Y : Subgroup Γ) (n : ℕ) : iterCommutator Y n ≤ Y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine (Subgroup.commutator_le.mpr fun x hx y hy => ?_).trans ih
    rw [commutatorElement_def]
    exact (iterCommutator Y n).mul_mem ((iterCommutator Y n).mul_mem
      ((iterCommutator Y n).mul_mem hx hy) ((iterCommutator Y n).inv_mem hx))
      ((iterCommutator Y n).inv_mem hy)

theorem iterCommutator_le_map_derivedSeries {G Y : Subgroup Γ} (hYG : Y ≤ G) (n : ℕ) :
    iterCommutator Y n ≤ (Subgroup.derivedSeries G n).map G.subtype := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hYG
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem normalizes_iterCommutator {G Y : Subgroup Γ} (hY : ∀ g ∈ G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y)
    (n : ℕ) : ∀ g ∈ G, ∀ y ∈ iterCommutator Y n, g * y * g⁻¹ ∈ iterCommutator Y n := by
  induction n with
  | zero => exact hY
  | succ n ih =>
    intro g hg y hy
    have hle : iterCommutator Y (n + 1) ≤
        (iterCommutator Y (n + 1)).comap (MulAut.conj g).toMonoidHom := by
      refine Subgroup.commutator_le.mpr fun x hx z hz => Subgroup.mem_comap.mpr ?_
      have : (MulAut.conj g).toMonoidHom ⁅x, z⁆ = ⁅g * x * g⁻¹, g * z * g⁻¹⁆ := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, commutatorElement_def]
        group
      rw [this]
      exact Subgroup.commutator_mem_commutator (ih g hg x hx) (ih g hg z hz)
    exact Subgroup.mem_comap.mp (hle hy)

/-- **[Sup76, Thm 19.3], derived-series step.** Let `G` be solvable, normalizing subgroups
`A ≤ Y ≤ G` with `A` central in `Y` and `Y ≠ A`. Then some `Y₁` with `A ≤ Y₁ ≤ Y`, `Y₁ ≠ A`,
normalized by `G`, has all its commutators in `A`. -/
theorem exists_abelian_mod {G A Y : Subgroup Γ} (hG : Group.IsSolvable G) (hYG : Y ≤ G)
    (hY : ∀ g ∈ G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y) (hA : ∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAY : A ≤ Y) (hcent : ∀ a ∈ A, ∀ y ∈ Y, a * y = y * a) (hne : ¬ Y ≤ A) :
    ∃ Y₁ : Subgroup Γ, A ≤ Y₁ ∧ Y₁ ≤ Y ∧ ¬ Y₁ ≤ A ∧
      (∀ g ∈ G, ∀ y ∈ Y₁, g * y * g⁻¹ ∈ Y₁) ∧ ∀ x ∈ Y₁, ∀ y ∈ Y₁, ⁅x, y⁆ ∈ A := by
  obtain ⟨k, hk⟩ := hG.solvable
  have hex : ∃ n, iterCommutator Y n ≤ A := ⟨k, by
    refine (iterCommutator_le_map_derivedSeries hYG k).trans ?_
    rw [hk, Subgroup.map_bot]
    exact bot_le⟩
  classical
  set m := Nat.find hex with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hm, h0] at this
    exact hne this
  obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hDi : ¬ iterCommutator Y i ≤ A := Nat.find_min hex (by omega)
  have hDi1 : iterCommutator Y (i + 1) ≤ A := hi ▸ Nat.find_spec hex
  refine ⟨iterCommutator Y i ⊔ A, le_sup_right, sup_le (iterCommutator_le Y i) hAY,
    fun h => hDi (le_sup_left.trans h),
    normalizes_sup (normalizes_iterCommutator hY i) hA, ?_⟩
  refine commutator_mem_of_mem_sup ?_ ?_
  · rintro s (hs | hs) a ha
    · exact (hcent a ha s (iterCommutator_le Y i hs)).symm
    · exact (hcent a ha s (hAY hs)).symm
  · rintro x (hx | hx) y (hy | hy)
    · exact hDi1 (Subgroup.commutator_mem_commutator hx hy)
    · rw [commutatorElement_def, (hcent y hy x (iterCommutator_le Y i hx)).symm]
      simp [A.one_mem]
    · rw [commutatorElement_def, hcent x hx y (iterCommutator_le Y i hy)]
      simp [A.one_mem]
    · rw [commutatorElement_def, hcent x hx y (hAY hy)]
      simp [A.one_mem]

end Derived

section Dedekind

/-- **Dedekind.** A finite group has at most `|P|` homomorphisms into the multiplicative monoid
of a field: they are linearly independent in the `|P|`-dimensional space of functions. -/
theorem natCard_monoidHom_le (P L : Type*) [Group P] [Finite P] [Field L] :
    Nat.card (P →* L) ≤ Nat.card P := by
  have : Fintype P := Fintype.ofFinite P
  have hli := linearIndependent_monoidHom P L
  have hfin : Finite (P →* L) := Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finite
  have : Fintype (P →* L) := Fintype.ofFinite _
  have h := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at h

end Dedekind

end ShortestVectorLIP.HM16
