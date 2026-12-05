import CFSG.LieType.Ree.LargeReeA1Pair
import CFSG.LieType.Ree.LargeReeTorusRootForms
import CFSG.LieType.Ree.FixedPositiveBlocks
import CFSG.RankThree.PartOne.SEITZX.ReeSplit
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIP.Groups.Degree.Special.RootTorusWeights
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# `CFBound` for `²F₄(8)` (M10 data plan §5, row `²F₄(8)`, D5)

The family bound for `²F₄(q)` (one root group and the torus, `q − 1`, cf-tw's
`Degree/Twisted/Ree.lean`) gives only `7` at `q = 8`, below `R₆₀ = 15`. Here three pairwise
commuting root groups of AxiomMath/CFSG's large Ree group `F4.reeGamma K 1` (`|K| = 8`, the
fixed points of `finiteReeAut` in the adjoint `F₄(K)`) give `3 · 7 = 21`
(`Groups/Degree/Special/RootTorusWeights.lean`):

* for the long roots `β₀ = (1,2,2,2)`, `β₁ = (1,3,4,2)`, `β₂ = (2,3,4,2)` of `F₄` (simple-root
  coordinates) with Ree duals `β₀* = (1,1,2,1)`, `β₁* = (1,2,3,1)`, `β₂* = (1,2,3,2)` (short),
  `x_i(c) = x_{βᵢ}(c) · x_{βᵢ*}(c²)` is fixed by `finiteReeAut`
  (`finiteReeAut_pinnedX_F4`: `x_β(c) ↦ x_{β*}(c^{2})`, `x_{β*}(c) ↦ x_β(c^{4})`, and `c⁸ = c`);
* no positive combination of two of the six roots is a root, so all these root elements commute
  (`commute_pinnedX_of_forall_not_isRoot`, checked by `decide`);
* the torus `torusPair (u, v)` scales `x_i` by the weights `u⁴v⁻³`, `u⁻¹v`, `u`
  (`torusPair_conj_pinnedX`; the weight of `βᵢ*` is the square of that of `βᵢ`, using `x⁷ = 1`),
  and any two of them have trivial joint kernel, so they are pairwise independent.

The multiplier of `²F₄(8)` is trivial (cf-tw's `coprime_natCard_hopfMultiplier_reeF4`), so this
bounds every cover: `DegreeBound ²F₄(8) 15`, and with `|Aut ²F₄(8)| ≤ 60^14` (cf-arith's
`need_twistedF4_8`) `CFBound`.

## Main results

* `ReeEight.twentyOne_le_finrank_of_cover`: `21 ≤ dim W` for central extensions of
  `F4.reeGamma K 1` of odd order.
* `degreeBound_reeF4_one`: `DegreeBound (CFSGIndex.lie ⟨reeF4 1, hv⟩).Group 15`.
* **`cfBound_reeF4_one : ∀ hv : (LieTypeIndex.reeF4 1).Valid,
  CFBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group`**.
-/

namespace ShortestVectorLIP.Degree.ReeEight

open Module CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeCover

/-- The long roots `(1,2,2,2)`, `(1,3,4,2)`, `(2,3,4,2)` of `F₄`. -/
def rootL : Fin 3 → Fin F4.tag.rank → ℤ :=
  ![![1, 2, 2, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]]

/-- Their Ree duals, the short roots `(1,1,2,1)`, `(1,2,3,1)`, `(1,2,3,2)`. -/
def rootS : Fin 3 → Fin F4.tag.rank → ℤ :=
  ![![1, 1, 2, 1], ![1, 2, 3, 1], ![1, 2, 3, 2]]

theorem isRoot_rootL (i : Fin 3) : IsRoot F4.tag (rootL i) := by
  fin_cases i <;> exact RootOps.isRootB_iff.mp (by decide +kernel)

theorem isRoot_rootS (i : Fin 3) : IsRoot F4.tag (rootS i) := by
  fin_cases i <;> exact RootOps.isRootB_iff.mp (by decide +kernel)

theorem dualRoot_rootL (i : Fin 3) : F4.dualRoot (rootL i) = rootS i := by
  fin_cases i <;> decide +kernel

theorem dualRoot_rootS (i : Fin 3) : F4.dualRoot (rootS i) = rootL i := by
  fin_cases i <;> decide +kernel

theorem relExp_rootL (i : Fin 3) :
    F4.relationExponent 1 (pinnedData F4.tag (rootL i)).1 = 2 :=
  (relationExponent_pinnedData_F4 (a := 1) (isRoot_rootL i)).1
    ⟨isRoot_rootL i, lengthParam_eq_prime_iff.mpr (by fin_cases i <;> decide +kernel)⟩

theorem relExp_rootS (i : Fin 3) :
    F4.relationExponent 1 (pinnedData F4.tag (rootS i)).1 = 4 :=
  (relationExponent_pinnedData_F4 (a := 1) (isRoot_rootS i)).2
    ⟨isRoot_rootS i, lengthParam_eq_one_iff.mpr (by fin_cases i <;> decide +kernel)⟩

/-! ### Commuting root elements -/

variable {X : Type} [Field X]

theorem commute_pinnedX_of_check {α β : Fin F4.tag.rank → ℤ} (hα : IsRoot F4.tag α)
    (hβ : IsRoot F4.tag β) (hne : α ≠ β) (hne' : α ≠ -β) (hα0 : ∀ j, 0 ≤ α j)
    (hβ0 : ∀ j, 0 ≤ β j) (hk : 1 ≤ α 0) (hl : 1 ≤ β 0)
    (h : ∀ a < 8, ∀ b < 8, 1 ≤ a → 1 ≤ b → RootOps.isRootB F4.tag (a • α + b • β) = false)
    (c d : X) : Commute (pinnedX F4.tag X α c) (pinnedX F4.tag X β d) :=
  commute_pinnedX_of_forall_not_isRoot X hα hβ hne hne'
    (fun a b ha hb => forall_not_isRoot_of_check hα0 hβ0 hk hl h a b ha hb) c d

theorem commute_pinnedX_self (α : Fin F4.tag.rank → ℤ) (c d : X) :
    Commute (pinnedX F4.tag X α c) (pinnedX F4.tag X α d) := by
  change pinnedX F4.tag X α c * pinnedX F4.tag X α d = pinnedX F4.tag X α d * pinnedX F4.tag X α c
  rw [← pinnedX_add, ← pinnedX_add, add_comm]

theorem commute_LS (i j : Fin 3) (c d : X) :
    Commute (pinnedX F4.tag X (rootL i) c) (pinnedX F4.tag X (rootS j) d) := by
  fin_cases i <;> fin_cases j <;>
    exact commute_pinnedX_of_check (isRoot_rootL _) (isRoot_rootS _) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c d

theorem commute_LL (i j : Fin 3) (c d : X) :
    Commute (pinnedX F4.tag X (rootL i) c) (pinnedX F4.tag X (rootL j) d) := by
  by_cases hij : i = j
  · subst hij
    exact commute_pinnedX_self _ c d
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact commute_pinnedX_of_check (isRoot_rootL _) (isRoot_rootL _) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) c d

theorem commute_SS (i j : Fin 3) (c d : X) :
    Commute (pinnedX F4.tag X (rootS i) c) (pinnedX F4.tag X (rootS j) d) := by
  by_cases hij : i = j
  · subst hij
    exact commute_pinnedX_self _ c d
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact commute_pinnedX_of_check (isRoot_rootS _) (isRoot_rootS _) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) c d

/-- The root element `x_i(c) = x_{βᵢ}(c) · x_{βᵢ*}(c²)` of `²F₄(q)`, `q = 8`. -/
noncomputable def rootElt (i : Fin 3) (c : X) : ModGL F4.tag X :=
  pinnedX F4.tag X (rootL i) c * pinnedX F4.tag X (rootS i) (c ^ 2)

theorem commute_rootElt (i j : Fin 3) (c d : X) : Commute (rootElt i c) (rootElt j d) :=
  ((commute_LL i j c d).mul_right (commute_LS i j c _)).mul_left
    (((commute_LS j i d _).symm).mul_right (commute_SS i j _ _))

theorem rootElt_add [CharP X 2] (i : Fin 3) (c d : X) :
    rootElt i (c + d) = rootElt i c * rootElt i d := by
  have h2 : (c + d) ^ 2 = c ^ 2 + d ^ 2 := CharTwo.add_sq c d
  unfold rootElt
  rw [h2, pinnedX_add, pinnedX_add]
  simp only [mul_assoc]
  rw [(commute_LS i i d (c ^ 2)).left_comm]

theorem rootElt_one_ne (i : Fin 3) : rootElt i (1 : X) ≠ 1 := by
  unfold rootElt
  rw [one_pow]
  fin_cases i <;>
    exact pinnedX_mul_pinnedX_ne_one X (isRoot_rootL _) (isRoot_rootS _) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-! ### The root elements lie in `²F₄(8)` -/

theorem pow_eight_eq [Finite X] (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (c : X) : c ^ 8 = c := by
  have := Fintype.ofFinite X
  have h := FiniteField.pow_card c
  rwa [← Nat.card_eq_fintype_card, hX] at h

theorem rootElt_mem [Finite X] [CharP X F4.prime] (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (i : Fin 3)
    (c : X) :
    rootElt i c ∈ F4.reeGamma X 1 := by
  rw [mem_reeGamma]
  refine ⟨mul_mem (pinnedX_mem_adjointGroup _ _) (pinnedX_mem_adjointGroup _ _), ?_⟩
  have e : (⟨rootElt i c, mul_mem (pinnedX_mem_adjointGroup _ _)
      (pinnedX_mem_adjointGroup _ _)⟩ : adjointGroup F4.tag X) =
      ⟨pinnedX F4.tag X (rootL i) c, pinnedX_mem_adjointGroup _ _⟩ *
        ⟨pinnedX F4.tag X (rootS i) (c ^ 2), pinnedX_mem_adjointGroup _ _⟩ := rfl
  rw [e, map_mul, finiteReeAut_pinnedX_F4 (isRoot_rootL i), finiteReeAut_pinnedX_F4
    (isRoot_rootS i)]
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  rw [relExp_rootL, relExp_rootS, dualRoot_rootL, dualRoot_rootS, ← pow_mul,
    show 2 * 4 = 8 from rfl, pow_eight_eq hX]
  exact (commute_LS i i c (c ^ 2)).symm.eq

/-! ### The torus -/

theorem units_pow_seven (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (u : Xˣ) : u ^ 7 = 1 := by
  have h := pow_card_eq_one' (G := Xˣ) (x := u)
  rwa [Nat.card_units, hX] at h

theorem torusWeight_rootL_apply (u v : Xˣ) :
    torusWeight (K := X) 1 (rootL 0) (u, v) = u ^ (4 : ℤ) * v ^ (-3 : ℤ) ∧
      torusWeight (K := X) 1 (rootL 1) (u, v) = u ^ (-1 : ℤ) * v ^ (1 : ℤ) ∧
      torusWeight (K := X) 1 (rootL 2) (u, v) = u ^ (1 : ℤ) * v ^ (0 : ℤ) := by
  simp only [torusWeight_apply]
  refine ⟨?_, ?_, ?_⟩ <;> congr 2

theorem torusWeight_rootS_apply (u v : Xˣ) :
    torusWeight (K := X) 1 (rootS 0) (u, v) = u ^ (1 : ℤ) * v ^ (1 : ℤ) ∧
      torusWeight (K := X) 1 (rootS 1) (u, v) = u ^ (-2 : ℤ) * v ^ (2 : ℤ) ∧
      torusWeight (K := X) 1 (rootS 2) (u, v) = u ^ (2 : ℤ) * v ^ (0 : ℤ) := by
  simp only [torusWeight_apply]
  refine ⟨?_, ?_, ?_⟩ <;> congr 2

theorem zpow_eq_zpow_of_seven (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (u : Xˣ) {m n : ℤ}
    (h : m % 7 = n % 7) : u ^ m = u ^ n := by
  rw [zpow_eq_zpow_emod' m (units_pow_seven hX u), zpow_eq_zpow_emod' n (units_pow_seven hX u)]
  exact congrArg _ h

theorem units_zpow_sq (a : Xˣ) (k : ℤ) : (a ^ k) ^ 2 = a ^ (2 * k) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
  norm_num

/-- The weight of `βᵢ*` is the square of the weight of `βᵢ`. -/
theorem torusWeight_rootS (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (i : Fin 3) (t : Xˣ × Xˣ) :
    torusWeight (K := X) 1 (rootS i) t = torusWeight (K := X) 1 (rootL i) t ^ 2 := by
  obtain ⟨u, v⟩ := t
  obtain ⟨hL0, hL1, hL2⟩ := torusWeight_rootL_apply u v
  obtain ⟨hS0, hS1, hS2⟩ := torusWeight_rootS_apply u v
  match i with
  | 0 =>
    rw [hS0, hL0, mul_pow, units_zpow_sq, units_zpow_sq,
      zpow_eq_zpow_of_seven hX u (m := 1) (n := 2 * 4) (by norm_num),
      zpow_eq_zpow_of_seven hX v (m := 1) (n := 2 * -3) (by norm_num)]
  | 1 =>
    rw [hS1, hL1, mul_pow, units_zpow_sq, units_zpow_sq]
    norm_num
  | 2 =>
    rw [hS2, hL2, mul_pow, units_zpow_sq, units_zpow_sq]
    norm_num

theorem torusPair_conj_rootElt (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (t : Xˣ × Xˣ) (i : Fin 3)
    (c : X) : torusPair (K := X) 1 t * rootElt i c * (torusPair (K := X) 1 t)⁻¹ =
      rootElt i ((torusWeight (K := X) 1 (rootL i) t : X) * c) := by
  have e : ∀ A B C : ModGL F4.tag X, A * (B * C) * A⁻¹ = (A * B * A⁻¹) * (A * C * A⁻¹) :=
    fun A B C => by group
  unfold rootElt
  rw [e, torusPair_conj_pinnedX 1 t (isRoot_rootL i), torusPair_conj_pinnedX 1 t (isRoot_rootS i),
    torusWeight_rootS hX, mul_pow, Units.val_pow_eq_pow_val]

/-- Any two of the three torus weights have trivial joint kernel. -/
theorem torusWeight_ker (hX : Nat.card X = 2 ^ (2 * 1 + 1)) (i j : Fin 3) (hij : i ≠ j)
    (s : Xˣ × Xˣ) (hi : torusWeight (K := X) 1 (rootL i) s = 1)
    (hj : torusWeight (K := X) 1 (rootL j) s = 1) : s = 1 := by
  obtain ⟨u, v⟩ := s
  obtain ⟨h0, h1, h2⟩ := torusWeight_rootL_apply u v
  -- the three weights `u⁴v⁻³`, `u⁻¹v`, `u`
  have key : ∀ {a b : Xˣ}, a ^ (4 : ℤ) * b ^ (-3 : ℤ) = 1 → a = 1 → b = 1 := by
    intro a b hab ha
    subst ha
    rw [one_zpow, one_mul] at hab
    have h7 : b ^ (7 : ℤ) = 1 := by
      have h := units_pow_seven hX b
      rw [← zpow_natCast] at h
      exact_mod_cast h
    calc b = b ^ ((-3 : ℤ) * (-5) + 7 * (-2)) := by norm_num
      _ = (b ^ (-3 : ℤ)) ^ (-5 : ℤ) * (b ^ (7 : ℤ)) ^ (-2 : ℤ) := by
          rw [zpow_add, zpow_mul, zpow_mul]
      _ = 1 := by rw [hab, h7, one_zpow, one_zpow, one_mul]
  have key2 : ∀ {a b : Xˣ}, a ^ (-1 : ℤ) * b ^ (1 : ℤ) = 1 → b = a := by
    intro a b hab
    rw [zpow_neg_one, zpow_one, inv_mul_eq_one] at hab
    exact hab.symm
  have hu1 : ∀ {a : Xˣ}, a ^ (1 : ℤ) * (1 : Xˣ) = 1 → a = 1 := by
    intro a ha
    rwa [mul_one, zpow_one] at ha
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 1, 1 => exact absurd rfl hij
  | 2, 2 => exact absurd rfl hij
  | 0, 1 =>
    rw [h0] at hi
    rw [h1] at hj
    have hb := key2 hj
    subst hb
    rw [← zpow_add] at hi
    norm_num at hi
    exact Prod.ext hi hi
  | 1, 0 =>
    rw [h1] at hi
    rw [h0] at hj
    have hb := key2 hi
    subst hb
    rw [← zpow_add] at hj
    norm_num at hj
    exact Prod.ext hj hj
  | 0, 2 =>
    rw [h0] at hi
    rw [h2, zpow_zero] at hj
    have hu := hu1 hj
    exact Prod.ext hu (key hi hu)
  | 2, 0 =>
    rw [h2, zpow_zero] at hi
    rw [h0] at hj
    have hu := hu1 hi
    exact Prod.ext hu (key hj hu)
  | 1, 2 =>
    rw [h1] at hi
    rw [h2, zpow_zero] at hj
    have hu := hu1 hj
    exact Prod.ext hu ((key2 hi).trans hu)
  | 2, 1 =>
    rw [h2, zpow_zero] at hi
    rw [h1] at hj
    have hu := hu1 hi
    exact Prod.ext hu ((key2 hj).trans hu)

/-! ### The degree bound -/

/-- **Three root groups of `²F₄(8)`**: every faithful representation of a central extension of
`F4.reeGamma K 1` of odd order has degree at least `21`. -/
theorem twentyOne_le_finrank_of_cover [Finite X] [CharP X F4.prime]
    (hX : Nat.card X = 2 ^ (2 * 1 + 1)) {L : Type*} [Group L] [Finite L]
    {π : L →* ↥(F4.reeGamma X 1)} (hπ : IsCoprimeCentralExt π 2) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    21 ≤ finrank ℂ W := by
  have : CharP X 2 := inferInstanceAs (CharP X F4.prime)
  have : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card X = 8 := by
    rw [← Nat.card_eq_fintype_card, hX]
    norm_num
  let x : Fin 3 → X → ↥(F4.reeGamma X 1) := fun i c => ⟨rootElt i c, rootElt_mem hX i c⟩
  let t : Xˣ × Xˣ → ↥(F4.reeGamma X 1) := fun s =>
    ⟨torusPair (K := X) 1 s, torusPair_mem_reeGamma 1 hX s⟩
  have key := three_mul_card_sub_one_le_finrank_of_rootTorus_of_cover (F := X) (p := 2)
    (by rw [hcard]; norm_num) hπ ρ hρ x
    (fun i a b => Subtype.ext (rootElt_add i a b))
    (fun i j a b => Subtype.ext (commute_rootElt i j a b).eq)
    (fun i h1 => rootElt_one_ne i (congrArg Subtype.val h1))
    t (fun i s => torusWeight (K := X) 1 (rootL i) s)
    (fun s i a => Subtype.ext (torusPair_conj_rootElt hX s i a))
    (fun i j hij l m => exists_map_eq_of_ker_eq_one (Nat.card_prod _ _)
      (torusWeight (K := X) 1 (rootL i)) (torusWeight (K := X) 1 (rootL j))
      (torusWeight_ker hX i j hij) l m)
  rw [hcard] at key
  simpa using key

end ShortestVectorLIP.Degree.ReeEight

namespace ShortestVectorLIP.Degree

open TauCeti

/-- **`DegreeBound ²F₄(8) 15`** (in fact `21`), for every cover (the multiplier is trivial). -/
theorem degreeBound_reeF4_one (hv : (LieTypeIndex.reeF4 1).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group 15 := by
  obtain ⟨X, _, _, _, -, hX, ⟨e⟩⟩ := CFSG.RankThree.PartOne.SEITZX.exists_reeGamma_model
    (m := 1) (K := (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group) ⟨hv, ⟨MulEquiv.refl _⟩⟩
  exact degreeBound_of_coprime_hopfMultiplier_of_mulEquiv
    (coprime_natCard_hopfMultiplier_reeF4 1 hv) e
    fun _ _ _ _ hπ _ _ _ _ ρ hρ =>
      (by norm_num : 15 ≤ 21).trans (ReeEight.twentyOne_le_finrank_of_cover hX hπ ρ hρ)

/-- **`CFBound` for `²F₄(8)`**: the input (CF_{Q₆,60}) for every quasisimple group with central
quotient `²F₄(8)`. -/
theorem cfBound_reeF4_one : ∀ hv : (LieTypeIndex.reeF4 1).Valid,
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group := by
  intro hv
  obtain ⟨X, _, _, _, -, hX, ⟨e⟩⟩ := CFSG.RankThree.PartOne.SEITZX.exists_reeGamma_model
    (m := 1) (K := (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group) ⟨hv, ⟨MulEquiv.refl _⟩⟩
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group := Finite.of_equiv _ e.symm.toEquiv
  exact cfBound_of_degreeBound (degreeBound_reeF4_one hv)
    ((natCard_mulAut_reeF4_le 1 hv).trans need_twistedF4_8.1)

end ShortestVectorLIP.Degree
