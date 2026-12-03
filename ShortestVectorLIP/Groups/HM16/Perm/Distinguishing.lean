import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [Ser96, Theorem 1.2]: distinguishing 5-colourings of solvable permutation groups (M5, WS4)

This file proves `seressDistinguishing5_of : PrimitiveDistinguishing4 → SeressDistinguishing5`:
every solvable permutation group `G ≤ Sym(X)` preserves only trivially some colouring of `X`
with `5` colours, given that every primitive solvable permutation group does so with `4`
colours.

[Ser96, proof of Theorem 1.2] colours a structure tree of `G` top-down with colours in
`ℤ/5`: the children of a node of colour `F` get the colours `F + 1, …, F + k` (`k ≤ 4`) of a
distinguishing colouring of the primitive group they carry, so that from the colours of the
leaves the colour of every node can be reconstructed. Here the same idea is run as an induction
on `|X|`, bottom-up:

* If `G ≠ 1`, pick a point `x₀` moved by `G` and a block `B₀ ∋ x₀` of `G`, inside the orbit
  `O = G x₀`, with at least two points and as few points as possible. Its stabilizer acts
  primitively on `B₀` (a smaller nontrivial block of the stabilizer would be a block of `G`).
* The translates of `B₀` together with the singletons outside `O` form a `G`-invariant
  partition with fewer parts than points (`dist_step`). By induction the induced group on the
  parts has a distinguishing colouring `F` with values in `ℤ/5`.
* Points of a part `P` get the colours `F(P) + 1 + ℓ(x)`, where `ℓ` is a distinguishing colouring
  of the primitive group on `B₀` (transported to `P`) whose values form an initial segment
  `{0, …, k - 1}`, `k ≤ 4` (`dist_compress`). The set of colours of `P` is the cyclic interval
  `F(P) + {1, …, k}`, which determines `F(P)` (`dist_shift_unique`); so an element preserving
  the colouring preserves `F`, fixes every part, and is trivial on each part (`dist_key`).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Theorem 1.2).
-/

namespace ShortestVectorLIP.HM16

open MulAction Pointwise

/-! ## Colours -/

section Colours

/-- **Compressing a colouring** to an initial segment `{0, …, k - 1}` of colours, `1 ≤ k ≤ 4`,
without merging colours. -/
theorem dist_compress {Y : Type*} [Finite Y] [Nonempty Y] (d : Y → Fin 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ ∃ d' : Y → ℕ, (∀ y, d' y < k) ∧ (∀ r < k, ∃ y, d' y = r) ∧
      ∀ y y', d' y = d' y' → d y = d y' := by
  classical
  have := Fintype.ofFinite Y
  set S := Finset.univ.image d with hS
  have hmem : ∀ y, d y ∈ S := fun y => Finset.mem_image_of_mem d (Finset.mem_univ y)
  let e := S.orderIsoOfFin rfl
  refine ⟨S.card, ?_, ?_, fun y => (e.symm ⟨d y, hmem y⟩ : Fin S.card).val,
    fun y => (e.symm _).2, ?_, ?_⟩
  · obtain ⟨y⟩ := ‹Nonempty Y›
    exact Finset.card_pos.mpr ⟨d y, hmem y⟩
  · exact (Finset.card_le_univ S).trans (by simp)
  · intro r hr
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (e ⟨r, hr⟩).2
    refine ⟨y, ?_⟩
    have : e.symm ⟨d y, hmem y⟩ = ⟨r, hr⟩ := by
      rw [OrderIso.symm_apply_eq]
      exact Subtype.ext hy
    show (e.symm ⟨d y, hmem y⟩ : Fin S.card).val = r
    rw [this]
  · intro y y' h
    have := e.symm.injective (Fin.ext h)
    exact congrArg Subtype.val this

/-- **Reconstruction of the parent colour** ([Ser96, proof of Theorem 1.2]): a cyclic interval
`a + {1, …, k}` of `ℤ/5` with `1 ≤ k ≤ 4` determines `a`. -/
theorem dist_shift_unique : ∀ a b : ZMod 5, ∀ k l : Fin 5, 1 ≤ k.val → 1 ≤ l.val →
    (∀ z : ZMod 5, (∃ r : ZMod 5, r.val < k.val ∧ z = a + 1 + r) ↔
      (∃ r : ZMod 5, r.val < l.val ∧ z = b + 1 + r)) → a = b := by
  decide

end Colours

/-! ## The induced group on a partition -/

section Quotient

variable {X : Type*} {G : Subgroup (Equiv.Perm X)}

/-- The permutation group induced on the classes of a `G`-invariant equivalence relation. -/
def distQuotPerm (s : Setoid X) (hs : ∀ g ∈ G, ∀ x y, s x y → s (g x) (g y)) :
    G →* Equiv.Perm (Quotient s) where
  toFun g := Quotient.congr (g : Equiv.Perm X) fun a b => ⟨hs g g.2 a b, fun h => by
    have := hs (g : Equiv.Perm X)⁻¹ (G.inv_mem g.2) _ _ h
    simpa using this⟩
  map_one' := Equiv.ext fun q => Quotient.inductionOn q fun _ => rfl
  map_mul' _ _ := Equiv.ext fun q => Quotient.inductionOn q fun _ => rfl

theorem distQuotPerm_mk (s : Setoid X) (hs : ∀ g ∈ G, ∀ x y, s x y → s (g x) (g y)) (g : G)
    (x : X) : distQuotPerm s hs g (Quotient.mk s x) = Quotient.mk s ((g : Equiv.Perm X) x) :=
  rfl

/-- **The colouring argument** ([Ser96, proof of Theorem 1.2]): if `F` distinguishes the
induced group on the classes, and `ℓ` takes on each class `q` exactly the values `< k q ≤ 4` and
distinguishes the elements fixing every class, then `x ↦ F [x] + 1 + ℓ x` distinguishes `G`. -/
theorem dist_key (s : Setoid X) (hs : ∀ g ∈ G, ∀ x y, s x y → s (g x) (g y))
    (F : Quotient s → ZMod 5)
    (hF : ∀ σ ∈ (distQuotPerm s hs).range, (∀ q, F (σ • q) = F q) → σ = 1)
    (k : Quotient s → ℕ) (ℓ : X → ℕ) (hk1 : ∀ q, 1 ≤ k q) (hk4 : ∀ q, k q ≤ 4)
    (hℓ : ∀ x, ℓ x < k (Quotient.mk s x))
    (hsurj : ∀ q, ∀ r < k q, ∃ x, Quotient.mk s x = q ∧ ℓ x = r)
    (hloc : ∀ g ∈ G, (∀ x, s (g x) x) → (∀ x, ℓ (g x) = ℓ x) → g = 1) :
    ∀ g ∈ G, (∀ x, F (Quotient.mk s (g x)) + 1 + (ℓ (g x) : ZMod 5) =
      F (Quotient.mk s x) + 1 + (ℓ x : ZMod 5)) → g = 1 := by
  intro g hg hc
  set c : X → ZMod 5 := fun x => F (Quotient.mk s x) + 1 + (ℓ x : ZMod 5) with hcdef
  have hlt5 : ∀ x, ℓ x < 5 := fun x => (hℓ x).trans_le ((hk4 _).trans (by norm_num))
  have hset : ∀ q (z : ZMod 5), (∃ y, Quotient.mk s y = q ∧ c y = z) ↔
      ∃ r : ZMod 5, r.val < k q ∧ z = F q + 1 + r := by
    intro q z
    constructor
    · rintro ⟨y, rfl, rfl⟩
      refine ⟨(ℓ y : ZMod 5), ?_, rfl⟩
      rw [ZMod.val_cast_of_lt (hlt5 y)]
      exact hℓ y
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨y, hy, hyr⟩ := hsurj q r.val hr
      refine ⟨y, hy, ?_⟩
      simp only [c, hy, hyr, ZMod.natCast_zmod_val]
  have hF' : ∀ x, F (Quotient.mk s (g x)) = F (Quotient.mk s x) := by
    intro x
    have hiff : ∀ z, (∃ y, Quotient.mk s y = Quotient.mk s (g x) ∧ c y = z) ↔
        (∃ y, Quotient.mk s y = Quotient.mk s x ∧ c y = z) := by
      intro z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨g⁻¹ y, Quotient.sound ?_, ?_⟩
        · have := hs g⁻¹ (G.inv_mem hg) y (g x) (Quotient.exact hy)
          simpa using this
        · have := hc (g⁻¹ y)
          have hgy : g (g⁻¹ y) = y := by simp
          rw [hgy] at this
          exact this.symm
      · rintro ⟨y, hy, rfl⟩
        exact ⟨g y, Quotient.sound (hs g hg y x (Quotient.exact hy)), hc y⟩
    refine dist_shift_unique _ _
      ⟨k (Quotient.mk s (g x)), by have := hk4 (Quotient.mk s (g x)); omega⟩
      ⟨k (Quotient.mk s x), by have := hk4 (Quotient.mk s x); omega⟩ (hk1 _) (hk1 _) fun z => ?_
    rw [← hset, ← hset]
    exact hiff z
  have hρ : distQuotPerm s hs ⟨g, hg⟩ = 1 :=
    hF _ ⟨⟨g, hg⟩, rfl⟩ fun q => Quotient.inductionOn q fun x => hF' x
  have hcls : ∀ x, s (g x) x := fun x => by
    have := congrArg (fun σ : Equiv.Perm (Quotient s) => σ (Quotient.mk s x)) hρ
    exact Quotient.exact this
  have hℓg : ∀ x, ℓ (g x) = ℓ x := by
    intro x
    have h1 := hc x
    rw [hF' x] at h1
    have h2 : (ℓ (g x) : ZMod 5) = ℓ x := add_left_cancel h1
    have := congrArg ZMod.val h2
    rwa [ZMod.val_cast_of_lt (hlt5 _), ZMod.val_cast_of_lt (hlt5 _)] at this
  exact hloc g hg hcls hℓg

end Quotient

/-! ## The induction step -/

section Step

/-- **The induction step of [Ser96, Theorem 1.2]**: if all smaller sets carry distinguishing
`ℤ/5`-colourings for their solvable permutation groups, so does `X`. -/
theorem dist_step (h4 : PrimitiveDistinguishing4) {X : Type} [Finite X]
    {G : Subgroup (Equiv.Perm X)} (hG : Group.IsSolvable G)
    (ih : ∀ (Y : Type) [Finite Y], Nat.card Y < Nat.card X → ∀ H : Subgroup (Equiv.Perm Y),
      Group.IsSolvable H → ∃ c : Y → ZMod 5, ∀ g ∈ H, (∀ y, c (g y) = c y) → g = 1) :
    ∃ c : X → ZMod 5, ∀ g ∈ G, (∀ x, c (g x) = c x) → g = 1 := by
  classical
  by_cases hbot : G = ⊥
  · refine ⟨0, fun g hg _ => ?_⟩
    rw [hbot, Subgroup.mem_bot] at hg
    exact hg
  obtain ⟨g₀, hg₀⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hbot
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, g₀ • x ≠ x := by
    by_contra h
    push Not at h
    exact hg₀ (Subtype.ext (Equiv.ext fun x => h x))
  -- The orbit `O` of `x₀` and a minimal nontrivial block `B₀ ∋ x₀` inside it.
  set O := orbit G x₀ with hOdef
  have hOsmul : ∀ (g : G) (x : X), g • x ∈ O ↔ x ∈ O := fun g x => by
    simp only [O, mem_orbit_iff]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
    · rintro ⟨h, hh⟩
      exact ⟨g * h, by rw [mul_smul, hh]⟩
  let 𝔅 : Set (Set X) := {B | IsBlock G B ∧ x₀ ∈ B ∧ B ⊆ O ∧ 2 ≤ B.ncard}
  have hO𝔅 : O ∈ 𝔅 := by
    refine ⟨IsBlock.orbit x₀, mem_orbit_self x₀, subset_rfl, ?_⟩
    have hsub : ({x₀, g₀ • x₀} : Set X) ⊆ O :=
      Set.insert_subset_iff.mpr ⟨mem_orbit_self x₀, Set.singleton_subset_iff.mpr (mem_orbit x₀ g₀)⟩
    calc 2 = ({x₀, g₀ • x₀} : Set X).ncard := (Set.ncard_pair (Ne.symm hx₀)).symm
      _ ≤ O.ncard := Set.ncard_le_ncard hsub
  obtain ⟨B₀, ⟨hB, hx₀B, hBO, hB2⟩, hmin⟩ := (measure Set.ncard).wf.has_min 𝔅 ⟨O, hO𝔅⟩
  have hblk' : ∀ (g : G) {a b : X}, a ∈ B₀ → b ∈ B₀ → (g • a ∈ B₀ ↔ g • b ∈ B₀) := by
    have hblk : ∀ (g : G) {a b : X}, a ∈ B₀ → b ∈ B₀ → g • a ∈ B₀ → g • b ∈ B₀ := by
      intro g a b ha hb hga
      rw [← isBlock_iff_smul_eq_of_mem.mp hB ha hga]
      exact Set.smul_mem_smul_set hb
    exact fun g a b ha hb => ⟨hblk g ha hb, hblk g hb ha⟩
  have hOB : ∀ x ∈ O, ∃ g : G, g • x ∈ B₀ := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_orbit_iff.mp hx
    exact ⟨a⁻¹, by rw [inv_smul_smul]; exact hx₀B⟩
  -- The partition: translates of `B₀`, and singletons outside `O`.
  let rel : X → X → Prop := fun x y => x = y ∨ (x ∈ O ∧ ∀ g : G, (g • x ∈ B₀ ↔ g • y ∈ B₀))
  have hrelO : ∀ {x y}, rel x y → (x ∈ O ↔ y ∈ O) := by
    rintro x y (rfl | ⟨hx, h⟩)
    · exact Iff.rfl
    · refine ⟨fun _ => ?_, fun _ => hx⟩
      obtain ⟨g, hg⟩ := hOB x hx
      exact (hOsmul g y).mp (hBO ((h g).mp hg))
  have heqv : Equivalence rel := by
    refine ⟨fun x => Or.inl rfl, fun {x y} h => ?_, fun {x y z} h₁ h₂ => ?_⟩
    · rcases h with rfl | ⟨hx, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(hrelO (Or.inr ⟨hx, h⟩)).mp hx, fun g => (h g).symm⟩
    · rcases h₁ with rfl | ⟨hx, h₁⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, h₂⟩
        · exact Or.inr ⟨hx, h₁⟩
        · exact Or.inr ⟨hx, fun g => (h₁ g).trans (h₂ g)⟩
  let s : Setoid X := ⟨rel, heqv⟩
  have hsame : ∀ (a : G) {y x : X}, a • y ∈ B₀ → a • x ∈ B₀ → rel y x := by
    intro a y x hay hax
    refine Or.inr ⟨(hOsmul a y).mp (hBO hay), fun g => ?_⟩
    have := hblk' (g * a⁻¹) hay hax
    simpa only [mul_smul, inv_smul_smul] using this
  have hs : ∀ g ∈ G, ∀ x y, s x y → s (g x) (g y) := by
    intro g hg x y hxy
    rcases (hxy : rel x y) with rfl | ⟨hx, h⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(hOsmul ⟨g, hg⟩ x).mpr hx, fun g' => ?_⟩
      have := h (g' * ⟨g, hg⟩)
      simpa only [mul_smul, Subgroup.mk_smul, Equiv.Perm.smul_def] using this
  -- Fewer parts than points.
  obtain ⟨y₀, hy₀B, hy₀⟩ := Set.exists_ne_of_one_lt_ncard (s := B₀) (by omega) x₀
  have hlt : Nat.card (Quotient s) < Nat.card X := by
    by_contra hge
    push Not at hge
    have hbij := (Quotient.mk_surjective (s := s)).bijective_of_nat_card_le hge
    exact hy₀ (hbij.1 (Quotient.sound (Or.inr ⟨hBO hx₀B, fun g => hblk' g hx₀B hy₀B⟩))).symm
  have hρsolv : Group.IsSolvable (distQuotPerm s hs).range :=
    Group.isSolvable_of_surjective (distQuotPerm s hs).rangeRestrict_surjective
  obtain ⟨F, hF⟩ := ih (Quotient s) hlt _ hρsolv
  -- The primitive group induced on `B₀` by its stabilizer.
  have hStab : ∀ g : G, g ∈ stabilizer G B₀ → ∀ z ∈ B₀, g • z ∈ B₀ := fun g hg z hz => by
    rw [← (mem_stabilizer_iff.mp hg : g • B₀ = B₀)]
    exact Set.smul_mem_smul_set hz
  let ψ : stabilizer G B₀ →* Equiv.Perm B₀ :=
    { toFun := fun g =>
        { toFun := fun z => ⟨(g : G) • (z : X), hStab g g.2 z z.2⟩
          invFun := fun z => ⟨((g⁻¹ : stabilizer G B₀) : G) • (z : X), hStab _ (g⁻¹).2 z z.2⟩
          left_inv := fun z => Subtype.ext (by simp)
          right_inv := fun z => Subtype.ext (by simp) }
      map_one' := Equiv.ext fun z => Subtype.ext (by simp)
      map_mul' := fun g h => Equiv.ext fun z => Subtype.ext (by simp [mul_smul]) }
  have hψ : ∀ g z, ((ψ g z : B₀) : X) = (g : G) • (z : X) := fun _ _ => rfl
  have hpre : IsPretransitive ψ.range B₀ := by
    refine ⟨fun z₁ z₂ => ?_⟩
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp (hBO z₁.2)
    obtain ⟨b, hb⟩ := mem_orbit_iff.mp (hBO z₂.2)
    have hgz : (b * a⁻¹) • (z₁ : X) = z₂ := by rw [← ha, ← hb, mul_smul, inv_smul_smul]
    have hgS : b * a⁻¹ ∈ stabilizer G B₀ := mem_stabilizer_iff.mpr
      (isBlock_iff_smul_eq_of_mem.mp hB z₁.2 (hgz ▸ z₂.2))
    exact ⟨⟨ψ ⟨_, hgS⟩, ⟨_, hgS⟩, rfl⟩, Subtype.ext hgz⟩
  have hprim : IsPreprimitive ψ.range B₀ := by
    refine { hpre with isTrivialBlock_of_isBlock := fun {C} hC => ?_ }
    by_contra hnt
    simp only [IsTrivialBlock, not_or] at hnt
    obtain ⟨hns, hnu⟩ := hnt
    obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := Set.not_subsingleton_iff.mp hns
    obtain ⟨h, hh⟩ := exists_smul_eq ψ.range c₁ ⟨x₀, hx₀B⟩
    have hC₁ : IsBlock ψ.range (h • C) := hC.translate h
    set C₁' : Set X := Subtype.val '' (h • C) with hC₁'def
    have hC₁'B : C₁' ⊆ B₀ := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hC₁'blk : IsBlock G C₁' := by
      rw [isBlock_iff_smul_eq_of_mem]
      rintro g a ⟨a', ha', rfl⟩ ⟨b', hb', hab⟩
      have hgS : g ∈ stabilizer G B₀ := mem_stabilizer_iff.mpr
        (isBlock_iff_smul_eq_of_mem.mp hB a'.2 (hab ▸ b'.2))
      set σ : ψ.range := ⟨ψ ⟨g, hgS⟩, ⟨g, hgS⟩, rfl⟩
      have hσa : σ • a' = b' := Subtype.ext hab.symm
      have hσC : σ • (h • C) = h • C := isBlock_iff_smul_eq_of_mem.mp hC₁ ha' (hσa ▸ hb')
      calc g • C₁' = Subtype.val '' (σ • (h • C)) := by
            simp only [hC₁'def, ← Set.image_smul, Set.image_image]
            rfl
        _ = C₁' := by rw [hσC]
    have hx₀C : x₀ ∈ C₁' := ⟨h • c₁, Set.smul_mem_smul_set hc₁, by rw [hh]⟩
    have h2 : 2 ≤ C₁'.ncard := by
      have hne : ((h • c₁ : B₀) : X) ≠ ((h • c₂ : B₀) : X) := fun e =>
        hc₁₂ (smul_left_cancel h (Subtype.ext e))
      have hsub : ({((h • c₁ : B₀) : X), ((h • c₂ : B₀) : X)} : Set X) ⊆ C₁' :=
        Set.insert_subset_iff.mpr ⟨⟨_, Set.smul_mem_smul_set hc₁, rfl⟩,
          Set.singleton_subset_iff.mpr ⟨_, Set.smul_mem_smul_set hc₂, rfl⟩⟩
      calc 2 = _ := (Set.ncard_pair hne).symm
        _ ≤ C₁'.ncard := Set.ncard_le_ncard hsub
    have hge : ¬ C₁'.ncard < B₀.ncard := hmin C₁' ⟨hC₁'blk, hx₀C, hC₁'B.trans hBO, h2⟩
    have heq : C₁' = B₀ := Set.eq_of_subset_of_ncard_le hC₁'B (not_lt.mp hge)
    apply hnu
    have hC₁u : h • C = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      have hz : (z : X) ∈ C₁' := by rw [heq]; exact z.2
      obtain ⟨w, hw, hwz⟩ := hz
      have hwz' : w = z := Subtype.ext hwz
      exact hwz' ▸ hw
    calc C = h⁻¹ • (h • C) := by rw [inv_smul_smul]
      _ = Set.univ := by rw [hC₁u, Set.smul_set_univ]
  have : Nonempty B₀ := ⟨⟨x₀, hx₀B⟩⟩
  obtain ⟨d, hd⟩ := h4 B₀ ψ.range (Group.isSolvable_of_surjective ψ.rangeRestrict_surjective)
    hprim
  obtain ⟨k₀, hk₀1, hk₀4, d', hd'lt, hd'surj, hd'inj⟩ := dist_compress d
  -- Transport to the parts: `A q` maps the part `q` onto `B₀`.
  let A : Quotient s → G := fun q => if h : q.out ∈ O then (hOB _ h).choose else 1
  have hAspec : ∀ q, q.out ∈ O → A q • q.out ∈ B₀ := fun q h => by
    simp only [A, h, ↓reduceDIte]
    exact (hOB _ h).choose_spec
  have hA : ∀ x ∈ O, A (Quotient.mk s x) • x ∈ B₀ := by
    intro x hx
    have hrel : rel (Quotient.mk s x).out x := Quotient.mk_out (s := s) x
    have h1 := hAspec _ ((hrelO hrel).mpr hx)
    rcases hrel with h | ⟨-, h⟩
    · rwa [h] at h1
    · exact (h _).mp h1
  let ℓ : X → ℕ := fun x => if hx : x ∈ O then d' ⟨A (Quotient.mk s x) • x, hA x hx⟩ else 0
  have hℓeq : ∀ y (hy : y ∈ O) (z : B₀), A (Quotient.mk s y) • y = z → ℓ y = d' z := by
    intro y hy z hz
    simp only [ℓ, hy, ↓reduceDIte]
    congr 1
    exact Subtype.ext hz
  have hℓO : ∀ y, y ∉ O → ℓ y = 0 := fun y hy => by simp only [ℓ, hy, ↓reduceDIte]
  let k : Quotient s → ℕ := fun q => if q.out ∈ O then k₀ else 1
  have hkx : ∀ x, x ∈ O → k (Quotient.mk s x) = k₀ := fun x hx => by
    have : (Quotient.mk s x).out ∈ O := (hrelO (Quotient.mk_out (s := s) x)).mpr hx
    simp only [k, this, ↓reduceIte]
  have hkx' : ∀ x, x ∉ O → k (Quotient.mk s x) = 1 := fun x hx => by
    have : (Quotient.mk s x).out ∉ O := fun h => hx ((hrelO (Quotient.mk_out (s := s) x)).mp h)
    simp only [k, this, ↓reduceIte]
  refine ⟨fun x => F (Quotient.mk s x) + 1 + (ℓ x : ZMod 5),
    dist_key s hs F (fun σ hσ h => hF σ hσ h) k ℓ ?_ ?_ ?_ ?_ ?_⟩
  · intro q
    simp only [k]
    split_ifs <;> omega
  · intro q
    simp only [k]
    split_ifs <;> omega
  · intro x
    by_cases hx : x ∈ O
    · rw [hℓeq x hx ⟨A (Quotient.mk s x) • x, hA x hx⟩ rfl, hkx x hx]
      exact hd'lt _
    · rw [hℓO x hx, hkx' x hx]
      exact one_pos
  · intro q r hr
    by_cases hq : q.out ∈ O
    · have hkq : k q = k₀ := by simp only [k, hq, ↓reduceIte]
      obtain ⟨z, hz⟩ := hd'surj r (hkq ▸ hr)
      set x := (A q)⁻¹ • (z : X)
      have hxq : Quotient.mk s x = q := by
        rw [← Quotient.out_eq q]
        exact Quotient.sound (hsame (A q) (by simp only [x, smul_inv_smul]; exact z.2)
          (hAspec q hq))
      have hxO : x ∈ O := (hOsmul _ _).mpr (hBO z.2)
      refine ⟨x, hxq, ?_⟩
      rw [hℓeq x hxO z (by rw [hxq, smul_inv_smul]), hz]
    · have hkq : k q = 1 := by simp only [k, hq, ↓reduceIte]
      refine ⟨q.out, Quotient.out_eq q, ?_⟩
      rw [hℓO _ hq]
      omega
  · intro g hg hcls hℓg
    refine Equiv.ext fun x => ?_
    change g x = x
    by_cases hx : x ∈ O
    · set a := A (Quotient.mk s x)
      have hgx : Quotient.mk s (g x) = Quotient.mk s x := Quotient.sound (hcls x)
      have hgxO : g x ∈ O := (hOsmul ⟨g, hg⟩ x).mpr hx
      have hax : a • x ∈ B₀ := hA x hx
      have hagx : a • g x ∈ B₀ := by
        have := hA (g x) hgxO
        rwa [hgx] at this
      set h : G := a * ⟨g, hg⟩ * a⁻¹
      have hhx : h • (a • x) = a • g x := by
        simp only [h, mul_smul, inv_smul_smul]
        rfl
      have hS : h ∈ stabilizer G B₀ := mem_stabilizer_iff.mpr
        (isBlock_iff_smul_eq_of_mem.mp hB hax (hhx ▸ hagx))
      have hψd : ∀ w : B₀, d (ψ ⟨h, hS⟩ w) = d w := by
        intro w
        set y := a⁻¹ • (w : X)
        have hay : a • y = w := smul_inv_smul a _
        have hyx : Quotient.mk s y = Quotient.mk s x :=
          Quotient.sound (hsame a (hay ▸ w.2) hax)
        have hyO : y ∈ O := (hOsmul _ _).mpr (hBO w.2)
        have hgyO : g y ∈ O := (hOsmul ⟨g, hg⟩ y).mpr hyO
        have hgyx : Quotient.mk s (g y) = Quotient.mk s x :=
          (Quotient.sound (hcls y)).trans hyx
        have h1 : ℓ y = d' w := hℓeq y hyO w (by rw [hyx]; exact hay)
        have h2 : ℓ (g y) = d' (ψ ⟨h, hS⟩ w) := hℓeq (g y) hgyO _ (by
          rw [hgyx, hψ]
          simp only [h, y, mul_smul]
          rfl)
        exact hd'inj _ _ (h2.symm.trans ((hℓg y).trans h1))
      have hψ1 := hd _ ⟨⟨h, hS⟩, rfl⟩ hψd
      have := congrArg (fun σ : Equiv.Perm B₀ => ((σ ⟨a • x, hax⟩ : B₀) : X)) hψ1
      simp only [hψ, Equiv.Perm.one_apply] at this
      rw [hhx] at this
      exact smul_left_cancel a this
    · rcases (hcls x : rel (g x) x) with h | ⟨h, -⟩
      · exact h
      · exact absurd ((hOsmul ⟨g, hg⟩ x).mp h) hx

end Step

/-- **[Ser96, Theorem 1.2]** (`SeressDistinguishing5`), from distinguishing `4`-colourings of
primitive solvable permutation groups (`PrimitiveDistinguishing4`). -/
theorem seressDistinguishing5_of (h4 : PrimitiveDistinguishing4) : SeressDistinguishing5 := by
  suffices H : ∀ (n : ℕ) (X : Type) [Finite X], Nat.card X = n →
      ∀ G : Subgroup (Equiv.Perm X), Group.IsSolvable G →
        ∃ c : X → ZMod 5, ∀ g ∈ G, (∀ x, c (g x) = c x) → g = 1 by
    intro X _ G hG
    obtain ⟨c, hc⟩ := H _ X rfl G hG
    exact ⟨c, hc⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ hn G hG
    exact dist_step h4 hG fun Y _ hY H hH => ih _ (hn ▸ hY) Y rfl H hH

end ShortestVectorLIP.HM16
