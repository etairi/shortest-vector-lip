import ShortestVectorLIP.Groups.Degree.Classical.Siegel
import ShortestVectorLIP.Groups.Degree.Rank

/-!
# Degree bounds from the symplectic root elements (M10 data plan §4, rows `C_r`, `B₂`)

Let `(eᵢ, fᵢ)` be a hyperbolic frame (`HyperbolicFrame ι n`, `Groups/Degree/Classical/Siegel.lean`).
Besides the Siegel transformations `siegelX fr hij t = 1 + t (E_{eᵢ eⱼ} − E_{fⱼ fᵢ})` (root
`εᵢ − εⱼ`), the symplectic group of the form `∑ᵢ (vᵢ wᵢ' − vᵢ' wᵢ)` contains the root elements

* `spLong fr i t = 1 + t E_{eᵢ fᵢ}` (long root `2εᵢ`),
* `spSum fr i j t = 1 + t (E_{eᵢ fⱼ} + E_{eⱼ fᵢ})` (short root `εᵢ + εⱼ`);

these are exactly the matrices `1 + t • E r` of CFSG's symplectic root elements
`CFSG.LieType.Universal.Symplectic.SpExtras.elt r t` (`mat_elt`) for `r = positiveLong i`,
`positiveSum i j`, `difference i j`, which are the root elements of the Steinberg data
`CFSGCorollary.Sp.exists_steinbergData` on CFSG's model `StatedSp n K`. In characteristic two
`spSum fr i j = siegelY fr i j` (`spSum_eq_siegelY`), so the type-`D` bound of `Siegel.lean`
applies to `Sp_{2n}(2^f)` (plan §4 row `Sp_{2r}(2^f)`).

## Main results

* `sp_pow_le_finrank_of_cover` (plan §4, rows `C_r`, `B₂` with `q` odd, configuration (H)): for
  `2 ≠ 0` in `K`, the unipotent radical of the parabolic of the highest root `2ε₀` contains the
  Heisenberg configuration with center `z = spLong 0`, half `{siegelX 0 j}` and partners
  `{spSum 0 j}` (`j = 1, …, m + 1`), with
  `spSum 0 j (b) · X_{0j}(a) · spSum 0 j (b)⁻¹ = X_{0j}(a) · spLong 0 (−2 a b)`
  (`spSum_conj_siegelX`). So for `G ≤ GL ι K` containing these elements and `φ : G →* X` killing
  only scalars, every faithful representation of every central extension of `X` of order prime to
  `p = char K` has dimension at least `q ^ (m + 1)` (rank `m + 2`).
* `sp_four_even_le_finrank_of_cover` (plan §4, row `B₂` with `q = 2^f` even, rank lemma T3): the
  Siegel radical `{spLong 0 a · spSum 0 1 b · spLong 1 c}` is elementary abelian of order `q³`
  and maps injectively modulo scalars; for a perfect central extension of order prime to `2`,
  `3 f + 1 ≤ dim W`.

## References

* `docs/notes/M10-data-plan.md`, §4 (rows `C_r`, `B₂(q) = PSp₄(q)`, `Sp_{2r}(2^f)`).
-/

namespace ShortestVectorLIP.Degree

open Matrix Module

section Matrices

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {n : ℕ}
  (fr : HyperbolicFrame ι n)

/-- The nilpotent part `E_{eᵢ fᵢ}` of the long root element of `2εᵢ`. -/
def spLongMat (i : Fin n) : Matrix ι ι K :=
  single (fr.e i) (fr.f i) 1

/-- The nilpotent part `E_{eᵢ fⱼ} + E_{eⱼ fᵢ}` of the symplectic root element of `εᵢ + εⱼ`. -/
def spSumMat (i j : Fin n) : Matrix ι ι K :=
  single (fr.e i) (fr.f j) 1 + single (fr.e j) (fr.f i) 1

variable {fr}

theorem spLongMat_mul_spLongMat (i k : Fin n) :
    spLongMat (K := K) fr i * spLongMat fr k = 0 := by
  simp [spLongMat]

theorem spSumMat_mul_spSumMat (i j k l : Fin n) :
    spSumMat (K := K) fr i j * spSumMat fr k l = 0 := by
  simp [spSumMat, add_mul, mul_add]

theorem spLongMat_mul_spSumMat (i k l : Fin n) :
    spLongMat (K := K) fr i * spSumMat fr k l = 0 := by
  simp [spLongMat, spSumMat, mul_add]

theorem spSumMat_mul_spLongMat (i j k : Fin n) :
    spSumMat (K := K) fr i j * spLongMat fr k = 0 := by
  simp [spLongMat, spSumMat, add_mul]

theorem spLongMat_mul_siegelXMat {i j : Fin n} (k : Fin n) (hij : i ≠ j) :
    spLongMat (K := K) fr i * siegelXMat fr k j = 0 := by
  simp [spLongMat, siegelXMat, mul_sub, hij]

theorem siegelXMat_mul_spLongMat {i j : Fin n} (k : Fin n) (hji : j ≠ i) :
    siegelXMat (K := K) fr k j * spLongMat fr i = 0 := by
  simp [spLongMat, siegelXMat, sub_mul, hji]

theorem spSumMat_mul_siegelXMat {i j k : Fin n} (l : Fin n) (hkj : k ≠ j) (hij : i ≠ j) :
    spSumMat (K := K) fr i k * siegelXMat fr l j = 0 := by
  simp [spSumMat, siegelXMat, mul_sub, add_mul, hkj, hij]

theorem siegelXMat_mul_spSumMat {i j k : Fin n} (l : Fin n) (hji : j ≠ i) (hjk : j ≠ k) :
    siegelXMat (K := K) fr l j * spSumMat fr i k = 0 := by
  simp [spSumMat, siegelXMat, sub_mul, mul_add, hji, hjk]

/-- The Lie bracket of `εᵢ + εⱼ` and `εᵢ − εⱼ`: `S_{ij} X_{ij} − X_{ij} S_{ij} = −2 E_{eᵢ fᵢ}`. -/
theorem spSumMat_mul_siegelXMat_sub {i j : Fin n} (hij : i ≠ j) :
    spSumMat (K := K) fr i j * siegelXMat fr i j - siegelXMat fr i j * spSumMat fr i j =
      (-2 : K) • spLongMat fr i := by
  simp [spSumMat, siegelXMat, spLongMat, sub_mul, mul_sub, add_mul, mul_add, hij, hij.symm]
  rw [sub_eq_add_neg, ← neg_add, ← single_add, one_add_one_eq_two]

omit [Fintype ι] in
/-- In characteristic two, `E_{eᵢ fⱼ} − E_{eⱼ fᵢ} = E_{eᵢ fⱼ} + E_{eⱼ fᵢ}`. -/
theorem siegelYMat_eq_spSumMat [CharP K 2] (i j : Fin n) :
    siegelYMat (K := K) fr i j = spSumMat fr i j := by
  rw [siegelYMat, spSumMat, sub_eq_add_neg, single_neg, CharTwo.neg_eq]

end Matrices

section Group

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {n : ℕ}
  (fr : HyperbolicFrame ι n)

/-- **The long root element** `1 + t E_{eᵢ fᵢ}` of `2εᵢ`. -/
def spLong (i : Fin n) (t : K) : GL ι K :=
  unipUnit (spLongMat fr i) (spLongMat_mul_spLongMat i i) t

/-- **The short root element** `1 + t (E_{eᵢ fⱼ} + E_{eⱼ fᵢ})` of `εᵢ + εⱼ`. -/
def spSum (i j : Fin n) (t : K) : GL ι K :=
  unipUnit (spSumMat fr i j) (spSumMat_mul_spSumMat i j i j) t

theorem coe_spLong (i : Fin n) (t : K) :
    ((spLong fr i t : GL ι K) : Matrix ι ι K) = 1 + t • spLongMat fr i :=
  rfl

theorem coe_spSum (i j : Fin n) (t : K) :
    ((spSum fr i j t : GL ι K) : Matrix ι ι K) = 1 + t • spSumMat fr i j :=
  rfl

theorem spLong_add (i : Fin n) (s t : K) : spLong fr i (s + t) = spLong fr i s * spLong fr i t :=
  unipUnit_add _ _ s t

theorem spSum_add (i j : Fin n) (s t : K) :
    spSum fr i j (s + t) = spSum fr i j s * spSum fr i j t :=
  unipUnit_add _ _ s t

theorem isPElement_spLong {p : ℕ} [CharP K p] (i : Fin n) (t : K) :
    IsPElement p (spLong fr i t) :=
  isPElement_unipUnit _ _ t

theorem isPElement_spSum {p : ℕ} [CharP K p] (i j : Fin n) (t : K) :
    IsPElement p (spSum fr i j t) :=
  isPElement_unipUnit _ _ t

/-- In characteristic two the Siegel transformation of `εᵢ + εⱼ` is the symplectic root element
of `εᵢ + εⱼ`. -/
theorem siegelY_eq_spSum [CharP K 2] (i j : Fin n) (t : K) : siegelY fr i j t = spSum fr i j t :=
  Units.ext (by rw [coe_siegelY, coe_spSum, siegelYMat_eq_spSumMat])

theorem commute_spLong_spLong (i k : Fin n) (a b : K) :
    Commute (spLong fr i a) (spLong fr k b) :=
  commute_unipUnit _ _ (by rw [spLongMat_mul_spLongMat, spLongMat_mul_spLongMat]) a b

theorem commute_spLong_spSum (i k l : Fin n) (a b : K) :
    Commute (spLong fr i a) (spSum fr k l b) :=
  commute_unipUnit _ _ (by rw [spLongMat_mul_spSumMat, spSumMat_mul_spLongMat]) a b

theorem commute_spLong_siegelX {i k j : Fin n} (hkj : k ≠ j) (hij : i ≠ j) (a b : K) :
    Commute (spLong fr i a) (siegelX fr hkj b) :=
  commute_unipUnit _ _ (by
    rw [spLongMat_mul_siegelXMat k hij, siegelXMat_mul_spLongMat k hij.symm]) a b

theorem commute_spSum_siegelX {i k l j : Fin n} (hlj : l ≠ j) (hkj : k ≠ j) (hij : i ≠ j)
    (a b : K) : Commute (spSum fr i k a) (siegelX fr hlj b) :=
  commute_unipUnit _ _ (by
    rw [spSumMat_mul_siegelXMat l hkj hij, siegelXMat_mul_spSumMat l hij.symm hkj.symm]) a b

/-- **The Heisenberg relation of type `C`**:
`spSum i j (b) · X_{ij}(a) · spSum i j (b)⁻¹ = X_{ij}(a) · spLong i (−2 a b)`. -/
theorem spSum_conj_siegelX {i j : Fin n} (hij : i ≠ j) (a b : K) :
    spSum fr i j b * siegelX fr hij a * (spSum fr i j b)⁻¹ =
      siegelX fr hij a * spLong fr i (-2 * a * b) :=
  unipUnit_conj (siegelXMat_mul_self hij) (spSumMat_mul_spSumMat i j i j)
    (spLongMat_mul_spLongMat i i) (siegelXMat_mul_spLongMat i hij.symm)
    (spLongMat_mul_spSumMat i i j) (spSumMat_mul_siegelXMat_sub hij) a b

end Group

section Bound

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {m : ℕ}
variable {K' W : Type*} [Field K'] [AddCommGroup W] [Module K' W]

/-- **The Heisenberg bound of type `C`** (plan §4, rows `C_r` and `B₂` with `q` odd): let `K` be
a finite field of characteristic `p` with `2 ≠ 0`, `fr` a hyperbolic frame of rank `m + 2`,
`G ≤ GL ι K` a subgroup containing `spLong fr 0 t`, `siegelX fr (0 ≠ j) t` and `spSum fr 0 j t`
(`j ≠ 0`), `φ : G →* X` a homomorphism killing only scalar matrices, and `π : L →* X` a central
extension of a finite group whose kernel has order prime to `p`. Every faithful representation
`W` of `L` over an algebraically closed field of characteristic zero has `q ^ (m + 1) ≤ dim W`,
`q = |K|`. -/
theorem sp_pow_le_finrank_of_cover [IsAlgClosed K'] [CharZero K'] [FiniteDimensional K' W]
    [Finite K] {p : ℕ} [CharP K p] (h2 : (2 : K) ≠ 0) (fr : HyperbolicFrame ι (m + 2))
    (G : Subgroup (GL ι K)) (hLG : ∀ t : K, spLong fr 0 t ∈ G)
    (hXG : ∀ (j : Fin (m + 2)) (hj : (0 : Fin (m + 2)) ≠ j) (t : K), siegelX fr hj t ∈ G)
    (hSG : ∀ j : Fin (m + 2), (0 : Fin (m + 2)) ≠ j → ∀ t : K, spSum fr 0 j t ∈ G)
    {X : Type*} [Group X] (φ : G →* X)
    (hφ : ∀ g : G, φ g = 1 → ∃ c : K, ((g : GL ι K) : Matrix ι ι K) = Matrix.scalar ι c)
    {L : Type*} [Group L] [Finite L] {π : L →* X} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K'] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (m + 1) ≤ finrank K' W := by
  have h0 : ∀ j : Fin (m + 1), (0 : Fin (m + 2)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
  let z : K → X := fun t => φ ⟨spLong fr 0 t, hLG t⟩
  let x : Fin (m + 1) → K → X := fun j a => φ ⟨siegelX fr (h0 j) a, hXG _ (h0 j) a⟩
  let y : Fin (m + 1) → K → X := fun j b => φ ⟨spSum fr 0 j.succ b, hSG _ (h0 j) b⟩
  have key : Nat.card K ^ Fintype.card (Fin (m + 1)) ≤ finrank K' W := by
    refine pow_card_le_finrank_of_heisenberg_of_cover hπ ρ hρ z x y (fun _ => -2)
      (fun _ => neg_ne_zero.mpr h2) (fun t => isPElement_map_subtype_mk φ _
        (isPElement_spLong fr 0 t))
      (fun j a => isPElement_map_subtype_mk φ _ (isPElement_siegelX fr (h0 j) a))
      (fun j b => isPElement_map_subtype_mk φ _ (isPElement_spSum fr 0 j.succ b))
      (fun s t => (map_subtype_mk_mul φ _ _ _ (spLong_add fr 0 s t).symm).symm)
      (fun t j a => map_subtype_mk_commute φ _ _
        (commute_spLong_siegelX fr (h0 j) (h0 j) t a))
      (fun j k a a' => map_subtype_mk_commute φ _ _
        (commute_siegelX_siegelX fr (h0 j) (h0 k) (h0 j).symm (h0 k) a a'))
      (fun j b t => map_subtype_mk_commute φ _ _ (commute_spLong_spSum fr 0 0 j.succ t b).symm)
      (fun i j b a hji => map_subtype_mk_commute φ _ _ (commute_spSum_siegelX fr (h0 i)
        (fun e => hji (Fin.succ_injective _ e)) (h0 i) b a))
      (fun j b a => map_subtype_mk_conj φ _ _ _ _ (spSum_conj_siegelX fr (h0 j) a b))
      (t₀ := 1) ?_
    refine map_unipUnit_ne_one φ hφ _ (hLG 1) (fr.e_ne_f 0 0) ?_
    simp [spLongMat]
  rwa [Fintype.card_fin] at key

/-- **The rank bound for `Sp₄(2^f)`** (plan §4, row `B₂`, `q = 2^f` even, toolkit T3): let `K`
be a field with `2 ^ f` elements (`f > 0`), `fr` a hyperbolic frame of rank `2`, `G ≤ GL ι K` a
subgroup containing `spLong fr 0 t`, `spLong fr 1 t` and `spSum fr 0 1 t`, `φ : G →* X` a
homomorphism killing only scalar matrices, and `π : L →* X` a perfect central extension of a
finite group whose kernel has odd order. Every faithful representation `W` of `L` over an
algebraically closed field of characteristic zero has `3 f + 1 ≤ dim W`: the Siegel radical
`{spLong 0 a · spSum 0 1 b · spLong 1 c}` is elementary abelian of order `q ^ 3 = 2 ^ (3 f)`. -/
theorem sp_four_even_le_finrank_of_cover [IsAlgClosed K'] [CharZero K'] [FiniteDimensional K' W]
    [Finite K] [CharP K 2] {f : ℕ} (hK : Nat.card K = 2 ^ f) (hf : 0 < f)
    (fr : HyperbolicFrame ι 2) (G : Subgroup (GL ι K))
    (hL0 : ∀ t : K, spLong fr 0 t ∈ G) (hL1 : ∀ t : K, spLong fr 1 t ∈ G)
    (hS : ∀ t : K, spSum fr 0 1 t ∈ G) {X : Type*} [Group X] (φ : G →* X)
    (hφ : ∀ g : G, φ g = 1 → ∃ c : K, ((g : GL ι K) : Matrix ι ι K) = Matrix.scalar ι c)
    {L : Type*} [Group L] [Finite L] [Group.IsPerfect L] {π : L →* X}
    (hπ : IsCoprimeCentralExt π 2) (ρ : L →* (W ≃ₗ[K'] W)) (hρ : Function.Injective ρ) :
    3 * f + 1 ≤ finrank K' W := by
  -- the three root families in `X`
  let z₀ : K → X := fun t => φ ⟨spLong fr 0 t, hL0 t⟩
  let z₁ : K → X := fun t => φ ⟨spSum fr 0 1 t, hS t⟩
  let z₂ : K → X := fun t => φ ⟨spLong fr 1 t, hL1 t⟩
  have hp₀ : ∀ t, IsPElement 2 (z₀ t) := fun t =>
    isPElement_map_subtype_mk φ _ (isPElement_spLong fr 0 t)
  have hp₁ : ∀ t, IsPElement 2 (z₁ t) := fun t =>
    isPElement_map_subtype_mk φ _ (isPElement_spSum fr 0 1 t)
  have hp₂ : ∀ t, IsPElement 2 (z₂ t) := fun t =>
    isPElement_map_subtype_mk φ _ (isPElement_spLong fr 1 t)
  have ha₀ : ∀ s t, z₀ (s + t) = z₀ s * z₀ t := fun s t =>
    (map_subtype_mk_mul φ _ _ _ (spLong_add fr 0 s t).symm).symm
  have ha₁ : ∀ s t, z₁ (s + t) = z₁ s * z₁ t := fun s t =>
    (map_subtype_mk_mul φ _ _ _ (spSum_add fr 0 1 s t).symm).symm
  have ha₂ : ∀ s t, z₂ (s + t) = z₂ s * z₂ t := fun s t =>
    (map_subtype_mk_mul φ _ _ _ (spLong_add fr 1 s t).symm).symm
  have hc₀₁ : ∀ s t, Commute (z₀ s) (z₁ t) := fun s t =>
    map_subtype_mk_commute φ _ _ (commute_spLong_spSum fr 0 0 1 s t)
  have hc₀₂ : ∀ s t, Commute (z₀ s) (z₂ t) := fun s t =>
    map_subtype_mk_commute φ _ _ (commute_spLong_spLong fr 0 1 s t)
  have hc₁₂ : ∀ s t, Commute (z₁ s) (z₂ t) := fun s t =>
    map_subtype_mk_commute φ _ _ (commute_spLong_spSum fr 1 0 1 t s).symm
  -- their lifts to `L`
  let u₀ : Multiplicative K →* L := MonoidHom.mk'
    (fun t => pLift π 2 (z₀ (Multiplicative.toAdd t)))
    (fun s t => pLift_add hπ z₀ ha₀ hp₀ (Multiplicative.toAdd s) (Multiplicative.toAdd t))
  let u₁ : Multiplicative K →* L := MonoidHom.mk'
    (fun t => pLift π 2 (z₁ (Multiplicative.toAdd t)))
    (fun s t => pLift_add hπ z₁ ha₁ hp₁ (Multiplicative.toAdd s) (Multiplicative.toAdd t))
  let u₂ : Multiplicative K →* L := MonoidHom.mk'
    (fun t => pLift π 2 (z₂ (Multiplicative.toAdd t)))
    (fun s t => pLift_add hπ z₂ ha₂ hp₂ (Multiplicative.toAdd s) (Multiplicative.toAdd t))
  have hu₁₂ : ∀ s t, Commute (u₁ s) (u₂ t) := fun s t =>
    commute_pLift hπ (hp₁ _) (hp₂ _) (hc₁₂ _ _)
  let u₁₂ := MonoidHom.noncommCoprod u₁ u₂ hu₁₂
  have hu₀ : ∀ s t, Commute (u₀ s) (u₁₂ t) := fun s t =>
    (commute_pLift hπ (hp₀ _) (hp₁ _) (hc₀₁ _ _)).mul_right
      (commute_pLift hπ (hp₀ _) (hp₂ _) (hc₀₂ _ _))
  let ψ := MonoidHom.noncommCoprod u₀ u₁₂ hu₀
  have hψ : ∀ a : Multiplicative K × (Multiplicative K × Multiplicative K),
      π (ψ a) = z₀ (Multiplicative.toAdd a.1) *
        (z₁ (Multiplicative.toAdd a.2.1) * z₂ (Multiplicative.toAdd a.2.2)) := by
    intro a
    simp only [ψ, u₁₂, MonoidHom.noncommCoprod_apply, map_mul]
    simp only [u₀, u₁, u₂, MonoidHom.mk'_apply, map_pLift hπ (hp₀ _), map_pLift hπ (hp₁ _),
      map_pLift hπ (hp₂ _)]
  -- injectivity: the product is not scalar unless `a = b = c = 0`
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_one ψ).mpr ?_
    rintro ⟨a₀, a₁, a₂⟩ ha
    have h1 : π (ψ (a₀, a₁, a₂)) = 1 := by rw [ha, map_one]
    rw [hψ] at h1
    have hmem₁₂ : spSum fr 0 1 (Multiplicative.toAdd a₁) * spLong fr 1 (Multiplicative.toAdd a₂) ∈
        G := G.mul_mem (hS _) (hL1 _)
    have hmem : spLong fr 0 (Multiplicative.toAdd a₀) * (spSum fr 0 1 (Multiplicative.toAdd a₁) *
        spLong fr 1 (Multiplicative.toAdd a₂)) ∈ G := G.mul_mem (hL0 _) hmem₁₂
    have h2 : φ ⟨_, hmem⟩ = 1 := by
      rw [← map_subtype_mk_mul φ (hL0 _) hmem₁₂ hmem rfl,
        ← map_subtype_mk_mul φ (hS _) (hL1 _) hmem₁₂ rfl]
      exact h1
    obtain ⟨c, hc⟩ := hφ _ h2
    have hprod : ((spLong fr 0 (Multiplicative.toAdd a₀) * (spSum fr 0 1 (Multiplicative.toAdd a₁) *
        spLong fr 1 (Multiplicative.toAdd a₂)) : GL ι K) : Matrix ι ι K) =
        1 + Multiplicative.toAdd a₀ • spLongMat fr 0 + Multiplicative.toAdd a₁ • spSumMat fr 0 1 +
          Multiplicative.toAdd a₂ • spLongMat fr 1 := by
      simp only [Units.val_mul, coe_spLong, coe_spSum, mul_add, add_mul, one_mul, mul_one,
        smul_mul_smul_comm, spLongMat_mul_spSumMat, spSumMat_mul_spLongMat,
        spLongMat_mul_spLongMat, smul_zero, add_zero]
    change ((spLong fr 0 (Multiplicative.toAdd a₀) * (spSum fr 0 1 (Multiplicative.toAdd a₁) *
        spLong fr 1 (Multiplicative.toAdd a₂)) : GL ι K) : Matrix ι ι K) = _ at hc
    rw [hprod] at hc
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have e00 := congrFun (congrFun hc (fr.e 0)) (fr.f 0)
    have e01 := congrFun (congrFun hc (fr.e 0)) (fr.f 1)
    have e11 := congrFun (congrFun hc (fr.e 1)) (fr.f 1)
    simp [spLongMat, spSumMat, h01, h01.symm] at e00 e01 e11
    exact Prod.ext e00 (Prod.ext e01 e11)
  -- the elementary abelian subgroup `ψ (K³)` of `L`
  have hcardK : Nat.card (Multiplicative K) = 2 ^ f := by
    rw [Nat.card_congr Multiplicative.toAdd, hK]
  have hEcard : Nat.card ψ.range = 2 ^ (3 * f) := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod, Nat.card_prod,
      hcardK]
    ring
  have hE : ∀ a ∈ ψ.range, ∀ b ∈ ψ.range, a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm x y]
  have hsq : ∀ s : Multiplicative K, s ^ 2 = 1 := fun s => by
    rw [sq]
    change Multiplicative.ofAdd (Multiplicative.toAdd s + Multiplicative.toAdd s) =
      Multiplicative.ofAdd 0
    rw [CharTwo.add_self_eq_zero]
  have hE2 : ∀ a ∈ ψ.range, a ^ 2 = 1 := by
    rintro _ ⟨x, rfl⟩
    rw [← map_pow, show x ^ 2 = 1 from Prod.ext (hsq _) (Prod.ext (hsq _) (hsq _)), map_one]
  exact add_one_le_finrank_of_elementary ρ hρ ψ.range hE le_rfl hE2 hEcard (by omega)

end Bound

end ShortestVectorLIP.Degree
