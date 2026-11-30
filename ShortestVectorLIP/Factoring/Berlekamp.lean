import ShortestVectorLIP.Factoring.PolyList

/-!
# Berlekamp's algorithm over `𝔽ₚ`

The second step of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, Sect. 3]
decomposes `f mod p`, of degree `n` and squarefree, "into irreducible factors in `𝔽ₚ[X]` by means of
Berlekamp's algorithm [7, Sect. 4.6.2]" ([7] = Knuth, *The Art of Computer Programming*, Vol. 2).
This module implements the deterministic version of that algorithm on coefficient lists over
`ZMod p` and proves it correct, with an explicit operation count polynomial in `p` and `n`.

## The algorithm (`berlekamp`)

Let `F` be the monic associate of `f` (`berlekampMonic`), of degree `n ≥ 1`, and
`R = 𝔽ₚ[X]/(F)`. The map `a ↦ a^p − a` is `𝔽ₚ`-linear on `R` and its kernel is the Berlekamp
subalgebra `B` ([vzGG, Sect. 14.8], with the Chinese remainder description (8) there).

1. **The Petr–Berlekamp matrix** ([vzGG, Algorithm 14.31, steps 1–2]): `X^p mod F`
   (`berlekampXPowMod`: `p` multiplications by `X` modulo `F`), then the rows
   `Q_i = X^{ip} mod F`, `i < n` (`berlekampRows`).
2. **The kernel of `Q − I`** ([vzGG, Algorithm 14.31, step 3]) by elimination
   (`berlekampKernel`): starting from the unit vectors `1, X, …, X^{n−1}`, the `n` coordinate
   functionals `φ_j(v) = Σ_i v_i (Q_i)_j − v_j` are processed one at a time
   (`berlekampKerStep`): the vectors with `φ_j = 0` are kept until the first `b` with
   `φ_j b ≠ 0`, which is dropped, and every later `c` becomes `c − (φ_j c / φ_j b) b`. The span of
   the list is then exactly `{v : deg v < n, F ∣ v^p − v}` (`mem_berlekampSpan_kernel`).
3. **Splitting** ([7, Sect. 4.6.2]; the deterministic splitting of Berlekamp): starting from
   `[F]`, for every kernel vector `v` and every `s ∈ 𝔽ₚ` (`berlekampElts`), every factor `g` is
   replaced by `gcd(g, v − s)` and `g / gcd(g, v − s)` when the gcd is a proper factor
   (`berlekampSplitOne`, `berlekampSplitBy`, `berlekampSplitVec`, `berlekampSplitAll`).

## Main results

* `berlekamp_spec`: for `f` squarefree of positive degree, the output consists of monic
  irreducible polynomials, without repetition, whose product is `C (lc f)⁻¹ * f`, and every monic
  irreducible factor of `f` occurs in it; `mem_berlekamp_iff`: the output is exactly the list of
  monic irreducible factors of `f`.
* `berlekamp_X_pow_sub_X`: `X^p − X = ∏_{s ∈ 𝔽ₚ} (X − s)`; `berlekamp_exists_const`: an
  irreducible `q` dividing `v^p − v` divides some `v − s` (Fermat's little theorem in
  `𝔽ₚ[X]/(q)`).
* `berlekamp_separate`: two distinct monic irreducible factors of `F` are separated by some
  kernel vector `v` and constant `s` (one divides `v − s`, the other does not); the proof uses the
  Chinese remainder idempotent `e ≡ 1 mod q₂`, `e ≡ 0 mod F/q₂` (`berlekamp_idempotent`).
* `berlekamp_irreducible_of_separated`: a factor that every `v − s` either divides or is coprime
  to is irreducible.
* Operation count (`berlekampOps`, one unit per arithmetic operation or comparison in `𝔽ₚ`,
  inverses included): `berlekampOps_le`, `berlekampOps p f ≤ 3 |f| + 2 + 100 p (n + 1)^5`, with
  the length bounds that justify it (`length_berlekampKernel_le`, `length_le_of_berlekampInv`,
  `berlekamp_factor_length_le`): at most `n` kernel vectors and `n` factors, all lists of length at
  most `n + 1`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, Sect. 3, (3.5) and (3.6).
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Sect. 14.8 (Berlekamp subalgebra, Petr–Berlekamp matrix, Algorithm 14.31).
* [7] D. E. Knuth, *The Art of Computer Programming*, Vol. 2, *Seminumerical Algorithms*,
  Sect. 4.6.2 (Berlekamp's algorithm with the deterministic splitting `gcd(f, v − s)`, `s ∈ 𝔽ₚ`).
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### Spans of coefficient lists and one elimination step -/

section Kernel

variable {K : Type*} [Field K] [DecidableEq K]

/-- The `K`-span of the polynomials represented by a list of coefficient lists. -/
noncomputable def berlekampSpan (B : List (List K)) : Submodule K K[X] :=
  Submodule.span K {x | ∃ c ∈ B, toPoly c = x}

omit [DecidableEq K] in
/-- The span of the empty list is `⊥`. -/
theorem berlekampSpan_nil : berlekampSpan ([] : List (List K)) = ⊥ := by
  rw [berlekampSpan, Submodule.span_eq_bot]
  rintro x ⟨c, hc, -⟩
  simp at hc

omit [DecidableEq K] in
/-- The span of `b :: B` is `K ∙ b ⊔ span B`. -/
theorem berlekampSpan_cons (b : List K) (B : List (List K)) :
    berlekampSpan (b :: B) = K ∙ toPoly b ⊔ berlekampSpan B := by
  rw [berlekampSpan, berlekampSpan, ← Submodule.span_insert]
  congr 1
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨b, List.mem_cons_self, rfl⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, rfl⟩

omit [DecidableEq K] in
/-- Mapping the list by a function realizing a linear map `ψ` maps the span by `ψ`. -/
theorem berlekampSpan_map (ψ : K[X] →ₗ[K] K[X]) (adj : List K → List K)
    (hadj : ∀ c, toPoly (adj c) = ψ (toPoly c)) (B : List (List K)) :
    berlekampSpan (B.map adj) = (berlekampSpan B).map ψ := by
  rw [berlekampSpan, berlekampSpan, ← Submodule.span_image]
  congr 1
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨toPoly c', ⟨c', hc', rfl⟩, (hadj c').symm⟩
  · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨adj c, List.mem_map_of_mem hc, hadj c⟩

/-- One elimination step against the functional `φ`: keep the vectors with `φ = 0` up to the
first `b` with `φ b ≠ 0`; drop `b` and replace every later `c` by `c − (φ c / φ b) b`. -/
def berlekampKerStep (φ : List K → K) : List (List K) → List (List K)
  | [] => []
  | b :: B => if φ b = 0 then b :: berlekampKerStep φ B
      else B.map fun c => sub c (smul (φ c / φ b) b)

/-- **One elimination step intersects the span with the kernel** of the functional. -/
theorem berlekampSpan_kerStep (φ : List K → K) (ψ : K[X] →ₗ[K] K)
    (hφ : ∀ c, φ c = ψ (toPoly c)) (B : List (List K)) :
    berlekampSpan (berlekampKerStep φ B) = berlekampSpan B ⊓ LinearMap.ker ψ := by
  induction B with
  | nil => rw [berlekampKerStep, berlekampSpan_nil, bot_inf_eq]
  | cons b B ih =>
    rw [berlekampKerStep]
    split_ifs with hb
    · rw [berlekampSpan_cons, berlekampSpan_cons, ih, sup_inf_assoc_of_le]
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ← hφ]
      exact hb
    · have hb' : ψ (toPoly b) ≠ 0 := by rwa [← hφ]
      set ψ' : K[X] →ₗ[K] K[X] :=
        LinearMap.id - (ψ (toPoly b))⁻¹ • ψ.smulRight (toPoly b) with hψ'
      have hψ'_apply : ∀ x, ψ' x = x - ((ψ (toPoly b))⁻¹ * ψ x) • toPoly b := by
        intro x
        simp only [hψ', LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.smulRight_apply, smul_smul]
      have hadj : ∀ c, toPoly (sub c (smul (φ c / φ b) b)) = ψ' (toPoly c) := by
        intro c
        rw [toPoly_sub, toPoly_smul, hψ'_apply, hφ, hφ, smul_eq_C_mul, div_eq_mul_inv,
          mul_comm (ψ (toPoly c))]
      rw [berlekampSpan_map ψ' _ hadj, berlekampSpan_cons]
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap]
        intro x hx
        rw [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker, hψ'_apply]
        refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_right hx)
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))),
          ?_⟩
        rw [map_sub, map_smul, smul_eq_mul, mul_comm (ψ (toPoly b))⁻¹, mul_assoc,
          inv_mul_cancel₀ hb', mul_one, sub_self]
      · rintro x ⟨hx1, hx2⟩
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx1
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        refine ⟨z, hz, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, smul_eq_mul] at hx2
        have hz' : ψ z = -(a * ψ (toPoly b)) := by linear_combination hx2
        have hc : (ψ (toPoly b))⁻¹ * -(a * ψ (toPoly b)) = -a := by
          field_simp
        rw [hψ'_apply, hz', hc, neg_smul, sub_neg_eq_add, add_comm]

/-- Process the functionals `Φ 0, …, Φ (m − 1)` one at a time. -/
def berlekampKernelLoop (Φ : ℕ → List K → K) (m : ℕ) (B : List (List K)) : List (List K) :=
  (List.range m).foldl (fun B j => berlekampKerStep (Φ j) B) B

/-- **The elimination loop computes a spanning set of the intersection of kernels.** -/
theorem mem_berlekampSpan_kernelLoop (Φ : ℕ → List K → K) (Ψ : ℕ → K[X] →ₗ[K] K)
    (hΦ : ∀ j c, Φ j c = Ψ j (toPoly c)) (B : List (List K)) (m : ℕ) (x : K[X]) :
    x ∈ berlekampSpan (berlekampKernelLoop Φ m B) ↔
      x ∈ berlekampSpan B ∧ ∀ j < m, Ψ j x = 0 := by
  unfold berlekampKernelLoop
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      berlekampSpan_kerStep (Φ m) (Ψ m) (hΦ m), Submodule.mem_inf, ih, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj
      · exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j hj => h2 j (Nat.lt_succ_of_lt hj)⟩, h2 m (Nat.lt_succ_self m)⟩

/-- An elimination step does not lengthen the list of vectors. -/
theorem length_berlekampKerStep_le (φ : List K → K) (B : List (List K)) :
    (berlekampKerStep φ B).length ≤ B.length := by
  induction B with
  | nil => simp [berlekampKerStep]
  | cons b B ih =>
    rw [berlekampKerStep]
    split_ifs
    · simp [ih]
    · simp

/-- An elimination step keeps the vectors within `L` coefficients. -/
theorem berlekampKerStep_length_le {φ : List K → K} {B : List (List K)} {L : ℕ}
    (hB : ∀ c ∈ B, c.length ≤ L) : ∀ c ∈ berlekampKerStep φ B, c.length ≤ L := by
  induction B with
  | nil => simp [berlekampKerStep]
  | cons b B ih =>
    rw [berlekampKerStep]
    split_ifs
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hB _ List.mem_cons_self
      · exact ih (fun c hc => hB c (List.mem_cons_of_mem _ hc)) c hc
    · intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      rw [length_sub, length_smul]
      exact max_le (hB c' (List.mem_cons_of_mem _ hc')) (hB b List.mem_cons_self)

/-- The elimination loop does not lengthen the list of vectors and keeps them within `L`
coefficients. -/
theorem length_berlekampKernelLoop_le (Φ : ℕ → List K → K) (m : ℕ) (B : List (List K)) :
    (berlekampKernelLoop Φ m B).length ≤ B.length ∧
      ∀ L, (∀ c ∈ B, c.length ≤ L) → ∀ c ∈ berlekampKernelLoop Φ m B, c.length ≤ L := by
  unfold berlekampKernelLoop
  induction m with
  | zero => exact ⟨le_rfl, fun L hL => by simpa using hL⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨(length_berlekampKerStep_le _ _).trans ih.1,
      fun L hL => berlekampKerStep_length_le (ih.2 L hL)⟩

/-- The unit vectors `1, X, …, X^{n−1}`. -/
def berlekampUnitVecs (n : ℕ) : List (List K) := (List.range n).map fun i => shift i [1]

/-- The unit vectors span the polynomials of degree `< n`. -/
theorem berlekampSpan_unitVecs (n : ℕ) :
    berlekampSpan (berlekampUnitVecs n : List (List K)) = degreeLT K n := by
  rw [degreeLT_eq_span_X_pow, berlekampSpan]
  congr 1
  ext x
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact ⟨i, List.mem_range.1 hi, by rw [toPoly_shift, toPoly_singleton, C_1, mul_one]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨shift i [1], List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
      by rw [toPoly_shift, toPoly_singleton, C_1, mul_one]⟩

omit [DecidableEq K] in
/-- There are `n` unit vectors, each with at most `n` coefficients. -/
theorem berlekampUnitVecs_length (n : ℕ) :
    (berlekampUnitVecs n : List (List K)).length = n ∧
      ∀ c ∈ (berlekampUnitVecs n : List (List K)), c.length ≤ n := by
  refine ⟨by simp [berlekampUnitVecs], fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  rw [length_shift, List.length_singleton]
  exact List.mem_range.1 hi

end Kernel

/-! ### The Petr–Berlekamp rows and the kernel -/

section Rows

variable {K : Type*} [Field K] [DecidableEq K]

/-- The remainder modulo a monic `F` is congruent to the dividend. -/
theorem berlekamp_dvd_modMonic_sub {F : List K} (hF : (toPoly F).Monic) (a : List K) :
    toPoly F ∣ toPoly (modMonic a F) - toPoly a := by
  rw [toPoly_modMonic hF]
  exact dvd_modByMonic_sub _ _

/-- `X^m mod F`: start from `1 mod F` and multiply `m` times by `X` modulo `F`. -/
def berlekampXPowMod (m : ℕ) (F : List K) : List K :=
  (fun a => modMonic (shift 1 a) F)^[m] (modMonic [1] F)

/-- One more multiplication by `X` modulo `F`. -/
theorem berlekampXPowMod_succ (m : ℕ) (F : List K) :
    berlekampXPowMod (m + 1) F = modMonic (shift 1 (berlekampXPowMod m F)) F :=
  Function.iterate_succ_apply' _ _ _

/-- `berlekampXPowMod m F ≡ X^m (mod F)`, with at most `deg F` coefficients. -/
theorem berlekampXPowMod_spec {F : List K} (hF : (toPoly F).Monic) (m : ℕ) :
    toPoly F ∣ toPoly (berlekampXPowMod m F) - X ^ m ∧ (berlekampXPowMod m F).length ≤ deg F := by
  induction m with
  | zero =>
    refine ⟨?_, length_modMonic_le hF⟩
    have := berlekamp_dvd_modMonic_sub hF [1]
    rwa [toPoly_singleton, C_1, ← pow_zero X] at this
  | succ m ih =>
    rw [berlekampXPowMod_succ]
    refine ⟨?_, length_modMonic_le hF⟩
    have h1 := berlekamp_dvd_modMonic_sub hF (shift 1 (berlekampXPowMod m F))
    rw [toPoly_shift, pow_one] at h1
    have h2 := dvd_add h1 (dvd_mul_of_dvd_right ih.1 X)
    have e : toPoly (modMonic (shift 1 (berlekampXPowMod m F)) F) - X ^ (m + 1) =
        toPoly (modMonic (shift 1 (berlekampXPowMod m F)) F) - X * toPoly (berlekampXPowMod m F) +
          X * (toPoly (berlekampXPowMod m F) - X ^ m) := by ring
    rw [e]
    exact h2

/-- The rows `a, a R mod F, a R² mod F, …` (`k` of them). -/
def berlekampRowsAux (F R : List K) : ℕ → List K → List (List K)
  | 0, _ => []
  | k + 1, a => a :: berlekampRowsAux F R k (modMonic (mul a R) F)

/-- `berlekampRowsAux F R k a` has `k` rows. -/
theorem length_berlekampRowsAux (F R : List K) (k : ℕ) (a : List K) :
    (berlekampRowsAux F R k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [berlekampRowsAux, ih]

/-- Row `i` of `berlekampRowsAux F R k a` is `a R^i mod F` (computed iteratively). -/
theorem getD_berlekampRowsAux (F R : List K) (k : ℕ) (a : List K) (i : ℕ) (hi : i < k) :
    (berlekampRowsAux F R k a).getD i [] = (fun b => modMonic (mul b R) F)^[i] a := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [berlekampRowsAux, List.getD_cons_succ, ih _ i (by omega), Function.iterate_succ_apply]

/-- **The Petr–Berlekamp rows** `Q_i = X^{ip} mod F`, `i < deg F` ([vzGG, Algorithm 14.31,
step 2]). -/
def berlekampRows (p : ℕ) (F : List K) : List (List K) :=
  berlekampRowsAux F (berlekampXPowMod p F) (deg F) (modMonic [1] F)

/-- There are `deg F` rows. -/
theorem length_berlekampRows (p : ℕ) (F : List K) : (berlekampRows p F).length = deg F :=
  length_berlekampRowsAux _ _ _ _

/-- **The rows**: `Q_i ≡ X^{p i} (mod F)` with at most `deg F` coefficients. -/
theorem berlekampRows_spec {F : List K} (hF : (toPoly F).Monic) (p i : ℕ) (hi : i < deg F) :
    toPoly F ∣ toPoly ((berlekampRows p F).getD i []) - X ^ (p * i) ∧
      ((berlekampRows p F).getD i []).length ≤ deg F := by
  rw [berlekampRows, getD_berlekampRowsAux _ _ _ _ _ hi]
  clear hi
  obtain ⟨hR, -⟩ := berlekampXPowMod_spec hF p
  induction i with
  | zero =>
    refine ⟨?_, length_modMonic_le hF⟩
    have := berlekamp_dvd_modMonic_sub hF [1]
    rw [toPoly_singleton, C_1] at this
    rw [Function.iterate_zero_apply, mul_zero, pow_zero]
    exact this
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, length_modMonic_le hF⟩
    set a := (fun b => modMonic (mul b (berlekampXPowMod p F)) F)^[i] (modMonic [1] F)
    have h1 := berlekamp_dvd_modMonic_sub hF (mul a (berlekampXPowMod p F))
    rw [toPoly_mul] at h1
    have h2 := dvd_add h1 (dvd_add (dvd_mul_of_dvd_right hR (toPoly a))
      (dvd_mul_of_dvd_right ih.1 (X ^ p)))
    have e : toPoly (modMonic (mul a (berlekampXPowMod p F)) F) - X ^ (p * (i + 1)) =
        toPoly (modMonic (mul a (berlekampXPowMod p F)) F) -
            toPoly a * toPoly (berlekampXPowMod p F) +
          (toPoly a * (toPoly (berlekampXPowMod p F) - X ^ p) +
            X ^ p * (toPoly a - X ^ (p * i))) := by ring
    rw [e]
    exact h2

/-- The `j`-th coordinate of `v ↦ Σ_i v_i Q_i − v` on a coefficient list `c`. -/
def berlekampPhi (Q : List (List K)) (j : ℕ) (c : List K) : K :=
  ((List.range Q.length).map fun i => c.getD i 0 * (Q.getD i []).getD j 0).sum - c.getD j 0

/-- The same functional on polynomials. -/
noncomputable def berlekampPsi (Q : List (List K)) (j : ℕ) : K[X] →ₗ[K] K :=
  ∑ i ∈ Finset.range Q.length, (toPoly (Q.getD i [])).coeff j • lcoeff K i - lcoeff K j

omit [DecidableEq K] in
/-- The value of the functional on a polynomial. -/
theorem berlekampPsi_apply (Q : List (List K)) (j : ℕ) (x : K[X]) :
    berlekampPsi Q j x =
      ∑ i ∈ Finset.range Q.length, x.coeff i * (toPoly (Q.getD i [])).coeff j - x.coeff j := by
  rw [berlekampPsi, LinearMap.sub_apply, LinearMap.sum_apply, lcoeff_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, lcoeff_apply, smul_eq_mul, mul_comm]

omit [DecidableEq K] in
/-- A sum over `List.range` as a sum over `Finset.range`. -/
theorem berlekamp_list_sum_range (f : ℕ → K) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

omit [DecidableEq K] in
/-- The list functional computes the polynomial functional. -/
theorem berlekampPhi_eq (Q : List (List K)) (j : ℕ) (c : List K) :
    berlekampPhi Q j c = berlekampPsi Q j (toPoly c) := by
  rw [berlekampPhi, berlekampPsi_apply, berlekamp_list_sum_range]
  simp only [coeff_toPoly]

/-- **The kernel of `Q − I`** by elimination: a spanning set of the Berlekamp subalgebra. -/
def berlekampKernel (p : ℕ) (F : List K) : List (List K) :=
  berlekampKernelLoop (berlekampPhi (berlekampRows p F)) (deg F) (berlekampUnitVecs (deg F))

/-- **Lengths**: at most `deg F` kernel vectors, each with at most `deg F` coefficients. -/
theorem length_berlekampKernel_le (p : ℕ) (F : List K) :
    (berlekampKernel p F).length ≤ deg F ∧ ∀ c ∈ berlekampKernel p F, c.length ≤ deg F := by
  obtain ⟨h1, h2⟩ := berlekampUnitVecs_length (K := K) (deg F)
  obtain ⟨h3, h4⟩ := length_berlekampKernelLoop_le (berlekampPhi (berlekampRows p F)) (deg F)
    (berlekampUnitVecs (deg F))
  exact ⟨h3.trans h1.le, h4 _ h2⟩

end Rows

/-! ### The kernel over `𝔽ₚ`: Frobenius -/

section Fp

variable {p : ℕ} [Fact p.Prime]

/-- `X^p − X = ∏_{s ∈ 𝔽ₚ} (X − s)`. -/
theorem berlekamp_X_pow_sub_X : (X ^ p - X : (ZMod p)[X]) = ∏ s : ZMod p, (X - C s) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroots
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p := natDegree_X_pow_sub_X hp1
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Monic.sub_of_left (monic_X_pow p)
    rw [degree_X, degree_X_pow]
    exact_mod_cast hp1
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (by rw [hroots, hdeg, Finset.card_val, Finset.card_univ, ZMod.card])
  rw [hroots] at this
  rw [← this, Finset.prod_eq_multiset_prod]

/-- **Fermat's little theorem modulo an irreducible**: if an irreducible `q` divides
`v^p − v`, then `q ∣ v − s` for some `s ∈ 𝔽ₚ`. -/
theorem berlekamp_exists_const {q v : (ZMod p)[X]} (hq : Irreducible q) (h : q ∣ v ^ p - v) :
    ∃ s : ZMod p, q ∣ v - C s := by
  have hprod : v ^ p - v = ∏ s : ZMod p, (v - C s) := by
    have := congrArg (fun P => P.comp v) (berlekamp_X_pow_sub_X (p := p))
    simpa only [sub_comp, X_pow_comp, X_comp, prod_comp, C_comp] using this
  rw [hprod] at h
  obtain ⟨s, -, hs⟩ := (hq.prime.dvd_finsetProd_iff _).1 h
  exact ⟨s, hs⟩

/-- `v^p = Σ_{i < n} v_i X^{p i}` for `deg v < n` (Frobenius: `v^p = v(X^p)` over `𝔽ₚ`). -/
theorem berlekamp_pow_eq_sum {v : (ZMod p)[X]} {n : ℕ} (hn : 0 < n) (hv : v.degree < n) :
    v ^ p = ∑ i ∈ Finset.range n, C (v.coeff i) * X ^ (p * i) := by
  have hnat : v.natDegree < n := by
    by_cases h0 : v = 0
    · rw [h0, natDegree_zero]
      exact hn
    · exact (natDegree_lt_iff_degree_lt h0).2 hv
  have hv' := as_sum_range' v n hnat
  calc v ^ p = expand (ZMod p) p v := (ZMod.expand_card v).symm
    _ = expand (ZMod p) p (∑ i ∈ Finset.range n, monomial i (v.coeff i)) := by rw [← hv']
    _ = ∑ i ∈ Finset.range n, C (v.coeff i) * X ^ (p * i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_comm i p]

/-- **The kernel computation**: for monic `F` of degree `n ≥ 1`, the span of `berlekampKernel p F`
is the Berlekamp subalgebra `{x : deg x < n, F ∣ x^p − x}` ([vzGG, Sect. 14.8]). -/
theorem mem_berlekampSpan_kernel {F : List (ZMod p)} (hF : (toPoly F).Monic) (hn : 0 < deg F)
    (x : (ZMod p)[X]) :
    x ∈ berlekampSpan (berlekampKernel p F) ↔ x.degree < deg F ∧ toPoly F ∣ x ^ p - x := by
  set Q := berlekampRows p F with hQ
  set n := deg F with hn'
  rw [berlekampKernel, ← hQ, ← hn',
    mem_berlekampSpan_kernelLoop _ (berlekampPsi Q) (fun j c => berlekampPhi_eq Q j c),
    berlekampSpan_unitVecs, mem_degreeLT]
  refine and_congr_right fun hx => ?_
  have hQlen : Q.length = n := length_berlekampRows p F
  -- the polynomial `P x = Σ_i x_i Q_i − x`
  set P : (ZMod p)[X] := ∑ i ∈ Finset.range n, C (x.coeff i) * toPoly (Q.getD i []) - x with hP
  have hPcoeff : ∀ j, berlekampPsi Q j x = P.coeff j := by
    intro j
    rw [berlekampPsi_apply, hQlen, hP, coeff_sub, finsetSum_coeff]
    simp only [coeff_C_mul]
  have hPhigh : ∀ j, n ≤ j → P.coeff j = 0 := by
    intro j hj
    rw [hP, coeff_sub, finsetSum_coeff]
    have h1 : x.coeff j = 0 := (degree_lt_iff_coeff_zero x n).1 hx j hj
    rw [h1, sub_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_C_mul, coeff_toPoly_eq_zero, mul_zero]
    exact (berlekampRows_spec hF p i (Finset.mem_range.1 hi)).2.trans hj
  have hPdvd : toPoly F ∣ P - (x ^ p - x) := by
    rw [berlekamp_pow_eq_sum hn hx, hP]
    have e : ∑ i ∈ Finset.range n, C (x.coeff i) * toPoly (Q.getD i []) - x -
        (∑ i ∈ Finset.range n, C (x.coeff i) * X ^ (p * i) - x) =
        ∑ i ∈ Finset.range n, C (x.coeff i) * (toPoly (Q.getD i []) - X ^ (p * i)) := by
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm
    rw [e]
    exact Finset.dvd_sum fun i hi =>
      dvd_mul_of_dvd_right (berlekampRows_spec hF p i (Finset.mem_range.1 hi)).1 _
  have hFdeg : (toPoly F).degree = n := by
    rw [degree_eq_natDegree hF.ne_zero, hn', deg_eq]
  constructor
  · intro h
    have hP0 : P = 0 := by
      ext j
      rw [coeff_zero]
      by_cases hj : j < n
      · rw [← hPcoeff]
        exact h j hj
      · exact hPhigh j (not_lt.1 hj)
    rw [hP0, zero_sub] at hPdvd
    exact (dvd_neg).1 hPdvd
  · intro h j _
    have hdvd : toPoly F ∣ P := by
      have := dvd_add hPdvd h
      rwa [sub_add_cancel] at this
    have hPdeg : P.degree < (toPoly F).degree := by
      rw [hFdeg, degree_lt_iff_coeff_zero]
      exact hPhigh
    rw [hPcoeff, eq_zero_of_dvd_of_degree_lt hdvd hPdeg, coeff_zero]

/-- The idempotent of the Chinese remainder theorem: for an irreducible factor `q₂` of a
squarefree monic `F`, an `e` with `deg e < deg F`, `F ∣ e^p − e`, `e ≡ 1 mod q₂`, and `e ≡ 0`
modulo every irreducible factor of `F` not associated to `q₂`. -/
theorem berlekamp_idempotent {F q₂ : (ZMod p)[X]} (hF : F.Monic) (hsq : Squarefree F)
    (hq : Irreducible q₂) (hdvd : q₂ ∣ F) :
    ∃ e : (ZMod p)[X], e.degree < F.natDegree ∧ F ∣ e ^ p - e ∧ q₂ ∣ e - 1 ∧
      ∀ q, Irreducible q → q ∣ F → ¬ Associated q q₂ → q ∣ e := by
  obtain ⟨r, hr⟩ := hdvd
  have hcop : IsCoprime q₂ r := by
    rw [hq.coprime_iff_not_dvd]
    intro h
    obtain ⟨t, rfl⟩ := h
    exact hq.not_isUnit (hsq q₂ ⟨t, by rw [hr]; ring⟩)
  obtain ⟨a, b, hab⟩ := hcop
  set e₀ := b * r with he₀
  set e := e₀ %ₘ F with he
  have hee₀ : F ∣ e - e₀ := dvd_modByMonic_sub _ _
  have hsq₀ : F ∣ e₀ ^ 2 - e₀ := by
    refine ⟨-(a * b), ?_⟩
    rw [hr]
    linear_combination (b * r) * hab
  have hpow : ∀ k, F ∣ e₀ ^ (k + 1) - e₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : e₀ ^ (k + 1 + 1) - e₀ = e₀ * (e₀ ^ (k + 1) - e₀) + (e₀ ^ 2 - e₀) := by ring
      rw [e1]
      exact dvd_add (dvd_mul_of_dvd_right ih _) hsq₀
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [← degree_eq_natDegree hF.ne_zero]
    exact degree_modByMonic_lt _ hF
  · have h1 : F ∣ e ^ p - e₀ ^ p := hee₀.trans (sub_dvd_pow_sub_pow e e₀ p)
    have h2 : F ∣ e₀ ^ p - e₀ := by
      have := hpow (p - 1)
      rwa [Nat.sub_add_cancel hp1] at this
    have e1 : e ^ p - e = (e ^ p - e₀ ^ p) + (e₀ ^ p - e₀) - (e - e₀) := by ring
    rw [e1]
    exact dvd_sub (dvd_add h1 h2) hee₀
  · have hq₂F : q₂ ∣ F := ⟨r, hr⟩
    have e1 : e - 1 = (e - e₀) + q₂ * (-a) := by
      linear_combination hab
    rw [e1]
    exact dvd_add (hq₂F.trans hee₀) (dvd_mul_right _ _)
  · intro q hqi hqF hna
    have hqr : q ∣ r := by
      rw [hr] at hqF
      rcases hqi.prime.dvd_or_dvd hqF with h | h
      · exact absurd (hqi.associated_of_dvd hq h) hna
      · exact h
    have hqe₀ : q ∣ e₀ := dvd_mul_of_dvd_right hqr b
    have e1 : e = (e - e₀) + e₀ := by ring
    rw [e1]
    exact dvd_add (hqF.trans hee₀) hqe₀

/-- **Separation** ([vzGG, Sect. 14.8]): if `S` spans the Berlekamp subalgebra of a squarefree
monic `F` and lies in it, any two non-associated irreducible factors `q₁, q₂` of `F` are
separated by some `v ∈ S` and `s ∈ 𝔽ₚ`: `q₁ ∣ v − s` but `q₂ ∤ v − s`. -/
theorem berlekamp_separate {F q₁ q₂ : (ZMod p)[X]} (hF : F.Monic) (hsq : Squarefree F)
    (h₁ : Irreducible q₁) (h₂ : Irreducible q₂) (hq₁ : q₁ ∣ F) (hq₂ : q₂ ∣ F)
    (hne : ¬ Associated q₁ q₂) {S : Set (ZMod p)[X]}
    (hspan : ∀ w : (ZMod p)[X], w.degree < F.natDegree → F ∣ w ^ p - w →
      w ∈ Submodule.span (ZMod p) S)
    (hS : ∀ v ∈ S, F ∣ v ^ p - v) :
    ∃ v ∈ S, ∃ s : ZMod p, q₁ ∣ v - C s ∧ ¬ q₂ ∣ v - C s := by
  by_contra hcon
  push Not at hcon
  let M : Submodule (ZMod p) (ZMod p)[X] :=
    { carrier := {w | ∃ s : ZMod p, q₁ ∣ w - C s ∧ q₂ ∣ w - C s}
      add_mem' := by
        rintro w₁ w₂ ⟨s₁, h11, h12⟩ ⟨s₂, h21, h22⟩
        refine ⟨s₁ + s₂, ?_, ?_⟩
        · have e1 : w₁ + w₂ - C (s₁ + s₂) = (w₁ - C s₁) + (w₂ - C s₂) := by rw [C_add]; ring
          rw [e1]
          exact dvd_add h11 h21
        · have e1 : w₁ + w₂ - C (s₁ + s₂) = (w₁ - C s₁) + (w₂ - C s₂) := by rw [C_add]; ring
          rw [e1]
          exact dvd_add h12 h22
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro c w ⟨s, h1, h2⟩
        refine ⟨c * s, ?_, ?_⟩
        · have e1 : c • w - C (c * s) = C c * (w - C s) := by rw [smul_eq_C_mul, C_mul]; ring
          rw [e1]
          exact dvd_mul_of_dvd_right h1 _
        · have e1 : c • w - C (c * s) = C c * (w - C s) := by rw [smul_eq_C_mul, C_mul]; ring
          rw [e1]
          exact dvd_mul_of_dvd_right h2 _ }
  have hSM : S ⊆ M := by
    intro v hv
    obtain ⟨s, hs⟩ := berlekamp_exists_const h₁ (hq₁.trans (hS v hv))
    exact ⟨s, hs, hcon v hv s hs⟩
  obtain ⟨e, hedeg, hep, he1, he0⟩ := berlekamp_idempotent hF hsq h₂ hq₂
  have heM : e ∈ M := (Submodule.span_le.2 hSM) (hspan e hedeg hep)
  obtain ⟨s, hs1, hs2⟩ := heM
  have hq₁e : q₁ ∣ e := he0 q₁ h₁ hq₁ hne
  have hq₁s : q₁ ∣ C s := by
    have := dvd_sub hq₁e hs1
    rwa [sub_sub_cancel] at this
  have hs0 : s = 0 := by
    by_contra hs0
    exact h₁.not_isUnit (isUnit_of_dvd_unit hq₁s (isUnit_C.2 (Ne.isUnit hs0)))
  rw [hs0, C_0, sub_zero] at hs2
  have hq₂1 : q₂ ∣ 1 := by
    have := dvd_sub hs2 he1
    rwa [sub_sub_cancel] at this
  exact h₂.not_isUnit (isUnit_of_dvd_one hq₂1)

/-- **Irreducibility of separated factors**: a monic factor `g` of positive degree of a squarefree
monic `F` that, for every `v` in a set spanning the Berlekamp subalgebra and every `s ∈ 𝔽ₚ`,
divides `v − s` or is coprime to it, is irreducible. -/
theorem berlekamp_irreducible_of_separated {F g : (ZMod p)[X]} (hF : F.Monic)
    (hsq : Squarefree F) (hg : g.Monic) (hgdeg : 0 < g.natDegree) (hgF : g ∣ F)
    {S : Set (ZMod p)[X]}
    (hspan : ∀ w : (ZMod p)[X], w.degree < F.natDegree → F ∣ w ^ p - w →
      w ∈ Submodule.span (ZMod p) S)
    (hS : ∀ v ∈ S, F ∣ v ^ p - v)
    (hsep : ∀ v ∈ S, ∀ s : ZMod p, g ∣ v - C s ∨ IsCoprime g (v - C s)) :
    Irreducible g := by
  have hgu : ¬ IsUnit g := not_isUnit_of_natDegree_pos g hgdeg
  by_contra hirr
  have hex : ∃ a b, g = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hno
    push Not at hno
    apply hirr
    rw [irreducible_iff]
    refine ⟨hgu, fun a b hab => ?_⟩
    by_contra hab'
    push Not at hab'
    exact hab'.2 (hno a b hab hab'.1)
  obtain ⟨a, b, hab, ha, hb⟩ := hex
  have hg0 : g ≠ 0 := hg.ne_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    exact hg0 hab
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    exact hg0 hab
  obtain ⟨q₁, h₁, hq₁a⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  obtain ⟨q₂, h₂, hq₂b⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
  have hq₁g : q₁ ∣ g := hq₁a.trans ⟨b, hab⟩
  have hq₂g : q₂ ∣ g := hq₂b.trans ⟨a, by rw [hab, mul_comm]⟩
  have hq12 : q₁ * q₂ ∣ g := by
    rw [hab]
    exact mul_dvd_mul hq₁a hq₂b
  by_cases hass : Associated q₁ q₂
  · have : q₁ * q₁ ∣ F := ((mul_dvd_mul_left q₁ hass.dvd).trans hq12).trans hgF
    exact h₁.not_isUnit (hsq q₁ this)
  · obtain ⟨v, hv, s, hs1, hs2⟩ := berlekamp_separate hF hsq h₁ h₂ (hq₁g.trans hgF)
      (hq₂g.trans hgF) hass hspan hS
    rcases hsep v hv s with h | h
    · exact hs2 (hq₂g.trans h)
    · exact h₁.not_isUnit (h.isUnit_of_dvd' hq₁g hs1)

end Fp

/-! ### Splitting -/

section Split

variable {K : Type*} [Field K] [DecidableEq K]

/-- Split one factor `g` by `w`: `[gcd(g, w), g / gcd(g, w)]` if the gcd is a proper factor,
`[g]` otherwise. -/
def berlekampSplitOne (w g : List K) : List (List K) :=
  let d := gcdF g w
  if 0 < deg d ∧ deg d < deg g then [d, (divModF g d).1] else [g]

/-- Split every factor by `w`. -/
def berlekampSplitBy (w : List K) (G : List (List K)) : List (List K) :=
  G.flatMap (berlekampSplitOne w)

/-- **One split**: for `g` monic, squarefree, of positive degree, the pieces are monic of
positive degree, multiply to `g`, divide `g`, and each divides `w` or is coprime to it. -/
theorem berlekampSplitOne_spec {w g : List K} (hg : (toPoly g).Monic)
    (hgdeg : 0 < (toPoly g).natDegree) (hsq : Squarefree (toPoly g)) :
    ((berlekampSplitOne w g).map toPoly).prod = toPoly g ∧
      ∀ g' ∈ berlekampSplitOne w g, (toPoly g').Monic ∧ 0 < (toPoly g').natDegree ∧
        toPoly g' ∣ toPoly g ∧ (toPoly g' ∣ toPoly w ∨ IsCoprime (toPoly g') (toPoly w)) := by
  have hg0 : toPoly g ≠ 0 := hg.ne_zero
  have hD := toPoly_gcdF g w
  have hD0 : gcd (toPoly g) (toPoly w) ≠ 0 := by
    rw [Ne, gcd_eq_zero_iff]
    exact fun h => hg0 h.1
  have hDm : (gcd (toPoly g) (toPoly w)).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize hD0
  have hDg : gcd (toPoly g) (toPoly w) ∣ toPoly g := gcd_dvd_left _ _
  unfold berlekampSplitOne
  dsimp only
  split_ifs with h
  · rw [deg_eq, deg_eq, hD] at h
    have hd0 : toPoly (gcdF g w) ≠ 0 := by rw [hD]; exact hD0
    have hq : toPoly (divModF g (gcdF g w)).1 = toPoly g / gcd (toPoly g) (toPoly w) := by
      rw [toPoly_divModF_fst hd0, hD]
    have hDq : gcd (toPoly g) (toPoly w) * (toPoly g / gcd (toPoly g) (toPoly w)) = toPoly g :=
      EuclideanDomain.mul_div_cancel' hD0 hDg
    have hqm : (toPoly g / gcd (toPoly g) (toPoly w)).Monic :=
      hDm.of_mul_monic_left (by rw [hDq]; exact hg)
    have hqdeg : 0 < (toPoly g / gcd (toPoly g) (toPoly w)).natDegree := by
      have := hDm.natDegree_mul hqm
      rw [hDq] at this
      omega
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hD, hq]
      exact hDq
    · intro g' hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · rw [hD]
        exact ⟨hDm, h.1, hDg, Or.inl (gcd_dvd_right _ _)⟩
      · rw [hq]
        refine ⟨hqm, hqdeg, ⟨gcd (toPoly g) (toPoly w), by rw [mul_comm, hDq]⟩, Or.inr ?_⟩
        rw [← gcd_isUnit_iff]
        apply hsq
        have h1 : gcd (toPoly g / gcd (toPoly g) (toPoly w)) (toPoly w) ∣
            gcd (toPoly g) (toPoly w) :=
          dvd_gcd ((gcd_dvd_left _ _).trans ⟨gcd (toPoly g) (toPoly w), by rw [mul_comm, hDq]⟩)
            (gcd_dvd_right _ _)
        have h2 := mul_dvd_mul h1
          (gcd_dvd_left (toPoly g / gcd (toPoly g) (toPoly w)) (toPoly w))
        rwa [hDq] at h2
  · refine ⟨by simp, ?_⟩
    intro g' hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    subst hg'
    refine ⟨hg, hgdeg, dvd_rfl, ?_⟩
    rw [deg_eq, deg_eq, hD] at h
    by_cases h0 : (gcd (toPoly g') (toPoly w)).natDegree = 0
    · right
      rw [← gcd_isUnit_iff, eq_one_of_monic_natDegree_zero hDm h0]
      exact isUnit_one
    · left
      obtain ⟨u, hu⟩ := hDg
      have hu0 : u ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hu
        exact hg0 hu
      have hdeg := hDm.natDegree_mul' hu0
      rw [← hu] at hdeg
      have hu1 : u = 1 := by
        apply eq_one_of_monic_natDegree_zero (hDm.of_mul_monic_left (by rw [← hu]; exact hg))
        omega
      rw [hu1, mul_one] at hu
      rw [hu]
      exact gcd_dvd_right _ _

/-- **A splitting pass**: the product is unchanged, the pieces are monic of positive degree, each
divides an old factor, and each divides `w` or is coprime to it. -/
theorem berlekampSplitBy_spec (w : List K) (G : List (List K))
    (hG : ∀ g ∈ G, (toPoly g).Monic ∧ 0 < (toPoly g).natDegree ∧ Squarefree (toPoly g)) :
    ((berlekampSplitBy w G).map toPoly).prod = (G.map toPoly).prod ∧
      ∀ g' ∈ berlekampSplitBy w G, (toPoly g').Monic ∧ 0 < (toPoly g').natDegree ∧
        (∃ g ∈ G, toPoly g' ∣ toPoly g) ∧
          (toPoly g' ∣ toPoly w ∨ IsCoprime (toPoly g') (toPoly w)) := by
  induction G with
  | nil => simp [berlekampSplitBy]
  | cons g G ih =>
    have hg := hG g List.mem_cons_self
    have ih' := ih fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')
    have h1 := berlekampSplitOne_spec (w := w) hg.1 hg.2.1 hg.2.2
    rw [berlekampSplitBy, List.flatMap_cons, ← berlekampSplitBy]
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.prod_append, h1.1, ih'.1, List.map_cons, List.prod_cons]
    · intro g' hg'
      rcases List.mem_append.1 hg' with hg' | hg'
      · obtain ⟨a1, a2, a3, a4⟩ := h1.2 g' hg'
        exact ⟨a1, a2, ⟨g, List.mem_cons_self, a3⟩, a4⟩
      · obtain ⟨a1, a2, ⟨g₀, hg₀, a3⟩, a4⟩ := ih'.2 g' hg'
        exact ⟨a1, a2, ⟨g₀, List.mem_cons_of_mem _ hg₀, a3⟩, a4⟩

/-- **The splitting invariant**: monic factors of positive degree with product `F`, each dividing
or coprime to every polynomial of `W` already used for splitting. -/
def BerlekampInv (F : K[X]) (W : Set K[X]) (G : List (List K)) : Prop :=
  (∀ g ∈ G, (toPoly g).Monic ∧ 0 < (toPoly g).natDegree) ∧ (G.map toPoly).prod = F ∧
    ∀ g ∈ G, ∀ w ∈ W, toPoly g ∣ w ∨ IsCoprime (toPoly g) w

omit [DecidableEq K] in
/-- The invariant for a set `W` implies it for every subset. -/
theorem berlekampInv_mono {F : K[X]} {W₁ W₂ : Set K[X]} (h : W₁ ⊆ W₂) {G : List (List K)}
    (hI : BerlekampInv F W₂ G) : BerlekampInv F W₁ G :=
  ⟨hI.1, hI.2.1, fun g hg w hw => hI.2.2 g hg w (h hw)⟩

/-- A splitting pass by `w` adds `w` to the set of separating polynomials. -/
theorem berlekampInv_splitBy {F : K[X]} (hF : Squarefree F) {W : Set K[X]} {G : List (List K)}
    (hI : BerlekampInv F W G) (w : List K) :
    BerlekampInv F (insert (toPoly w) W) (berlekampSplitBy w G) := by
  have hG : ∀ g ∈ G, (toPoly g).Monic ∧ 0 < (toPoly g).natDegree ∧ Squarefree (toPoly g) := by
    intro g hg
    refine ⟨(hI.1 g hg).1, (hI.1 g hg).2, hF.squarefree_of_dvd ?_⟩
    rw [← hI.2.1]
    exact List.dvd_prod (List.mem_map_of_mem hg)
  obtain ⟨h1, h2⟩ := berlekampSplitBy_spec w G hG
  refine ⟨fun g' hg' => ⟨(h2 g' hg').1, (h2 g' hg').2.1⟩, by rw [h1, hI.2.1], ?_⟩
  intro g' hg' w' hw'
  obtain ⟨-, -, ⟨g, hg, hdvd⟩, hw⟩ := h2 g' hg'
  rcases Set.mem_insert_iff.1 hw' with rfl | hw'
  · exact hw
  · rcases hI.2.2 g hg w' hw' with h | h
    · exact Or.inl (hdvd.trans h)
    · exact Or.inr (h.of_isCoprime_of_dvd_left hdvd)

/-- Split by `v − s` for every `s` of `elts`. -/
def berlekampSplitVec (elts : List K) (v : List K) (G : List (List K)) : List (List K) :=
  elts.foldl (fun G s => berlekampSplitBy (sub v [s]) G) G

/-- Split by `v − s` for every `v` of `V` and every `s` of `elts`. -/
def berlekampSplitAll (elts : List K) (V : List (List K)) (G : List (List K)) :
    List (List K) :=
  V.foldl (fun G v => berlekampSplitVec elts v G) G

/-- Splitting by `v − s` for all `s ∈ elts` adds these polynomials. -/
theorem berlekampInv_splitVec {F : K[X]} (hF : Squarefree F) (v : List K) :
    ∀ (elts : List K) (W : Set K[X]) (G : List (List K)), BerlekampInv F W G →
      BerlekampInv F (W ∪ {x | ∃ s ∈ elts, x = toPoly v - C s}) (berlekampSplitVec elts v G)
  | [], W, G, hI => by
    refine berlekampInv_mono ?_ hI
    rintro x (hx | ⟨s, hs, -⟩)
    · exact hx
    · simp at hs
  | s :: ss, W, G, hI => by
    have h1 := berlekampInv_splitBy hF hI (sub v [s])
    have h2 := berlekampInv_splitVec hF v ss _ _ h1
    rw [berlekampSplitVec, List.foldl_cons]
    refine berlekampInv_mono ?_ h2
    rintro x (hx | ⟨s', hs', rfl⟩)
    · exact Or.inl (Set.mem_insert_of_mem _ hx)
    · rcases List.mem_cons.1 hs' with rfl | hs'
      · left
        left
        rw [toPoly_sub, toPoly_singleton]
      · exact Or.inr ⟨s', hs', rfl⟩

/-- Splitting by `v − s` for all `v ∈ V`, `s ∈ elts` adds these polynomials. -/
theorem berlekampInv_splitAll {F : K[X]} (hF : Squarefree F) (elts : List K) :
    ∀ (V : List (List K)) (W : Set K[X]) (G : List (List K)), BerlekampInv F W G →
      BerlekampInv F (W ∪ {x | ∃ v ∈ V, ∃ s ∈ elts, x = toPoly v - C s})
        (berlekampSplitAll elts V G)
  | [], W, G, hI => by
    refine berlekampInv_mono ?_ hI
    rintro x (hx | ⟨v, hv, -⟩)
    · exact hx
    · simp at hv
  | v :: V, W, G, hI => by
    have h1 := berlekampInv_splitVec hF v elts W G hI
    have h2 := berlekampInv_splitAll hF elts V _ _ h1
    rw [berlekampSplitAll, List.foldl_cons]
    refine berlekampInv_mono ?_ h2
    rintro x (hx | ⟨v', hv', s, hs, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · rcases List.mem_cons.1 hv' with rfl | hv'
      · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      · exact Or.inr ⟨v', hv', s, hs, rfl⟩

omit [DecidableEq K] in
/-- A product of monic polynomials is monic. -/
theorem berlekamp_monic_list_prod (L : List K[X]) (h : ∀ q ∈ L, q.Monic) : L.prod.Monic := by
  induction L with
  | nil => exact monic_one
  | cons q L ih =>
    rw [List.prod_cons]
    exact (h q List.mem_cons_self).mul (ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

omit [DecidableEq K] in
/-- A list of monic factors of positive degree has at most `deg (product)` entries. -/
theorem length_le_of_berlekampInv {F : K[X]} {W : Set K[X]} {G : List (List K)}
    (hI : BerlekampInv F W G) : G.length ≤ F.natDegree := by
  obtain ⟨h1, h2, -⟩ := hI
  rw [← h2]
  clear h2
  induction G with
  | nil => simp
  | cons g G ih =>
    have hg := h1 g List.mem_cons_self
    have ih' := ih fun g' hg' => h1 g' (List.mem_cons_of_mem _ hg')
    have hm : ((G.map toPoly).prod).Monic := by
      apply berlekamp_monic_list_prod
      intro q hq
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hq
      exact (h1 g' (List.mem_cons_of_mem _ hg')).1
    rw [List.map_cons, List.prod_cons, hg.1.natDegree_mul hm, List.length_cons]
    omega

/-- One split keeps the factors within `L` coefficients. -/
theorem berlekampSplitOne_length_le {w g : List K} {L : ℕ} (hw : w.length ≤ L) (hg : g.length ≤ L) :
    ∀ g' ∈ berlekampSplitOne w g, g'.length ≤ L := by
  intro g' hg'
  unfold berlekampSplitOne at hg'
  dsimp only at hg'
  split_ifs at hg'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl
    · exact (length_gcdF_le g w).trans (max_le hg hw)
    · exact (length_divModF_fst_le _ _).trans hg
  · rw [List.mem_singleton] at hg'
    subst hg'
    exact hg

/-- A splitting pass keeps the factors within `L` coefficients. -/
theorem berlekampSplitBy_length_le {w : List K} {G : List (List K)} {L : ℕ} (hw : w.length ≤ L)
    (hG : ∀ g ∈ G, g.length ≤ L) : ∀ g' ∈ berlekampSplitBy w G, g'.length ≤ L := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  exact berlekampSplitOne_length_le hw (hG g hg) g' hg'

/-- The loop over `s ∈ elts` keeps the factors within `L` coefficients. -/
theorem berlekampSplitVec_length_le {v : List K} {L : ℕ} (hL : 1 ≤ L) (hv : v.length ≤ L) :
    ∀ (elts : List K) (G : List (List K)), (∀ g ∈ G, g.length ≤ L) →
      ∀ g' ∈ berlekampSplitVec elts v G, g'.length ≤ L
  | [], G, hG => by simpa [berlekampSplitVec] using hG
  | s :: ss, G, hG => by
    rw [berlekampSplitVec, List.foldl_cons]
    refine berlekampSplitVec_length_le hL hv ss _ ?_
    refine berlekampSplitBy_length_le ?_ hG
    rw [length_sub, List.length_singleton]
    exact max_le hv hL

/-- The splitting loop keeps the factors within `L` coefficients. -/
theorem berlekampSplitAll_length_le {L : ℕ} (hL : 1 ≤ L) (elts : List K) :
    ∀ (V : List (List K)), (∀ v ∈ V, v.length ≤ L) → ∀ (G : List (List K)),
      (∀ g ∈ G, g.length ≤ L) → ∀ g' ∈ berlekampSplitAll elts V G, g'.length ≤ L
  | [], _, G, hG => by simpa [berlekampSplitAll] using hG
  | v :: V, hV, G, hG => by
    rw [berlekampSplitAll, List.foldl_cons]
    exact berlekampSplitAll_length_le hL elts V (fun v' hv' => hV v' (List.mem_cons_of_mem _ hv'))
      _ (berlekampSplitVec_length_le hL (hV v List.mem_cons_self) elts G hG)

omit [DecidableEq K] in
/-- A list of non-units with squarefree product has no repetition. -/
theorem berlekamp_nodup_of_squarefree {L : List K[X]} (hL : ∀ q ∈ L, ¬ IsUnit q)
    (hsq : Squarefree L.prod) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons q L ih =>
    rw [List.prod_cons] at hsq
    refine List.nodup_cons.2 ⟨fun hq => ?_, ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq'))
      (hsq.squarefree_of_dvd (dvd_mul_left _ _))⟩
    exact hL q List.mem_cons_self (hsq q (mul_dvd_mul_left q (List.dvd_prod hq)))

end Split

/-! ### Berlekamp's algorithm -/

section Main

variable {K : Type*} [Field K] [DecidableEq K]

/-- The monic associate of `f`, without trailing zeros: `(lead f)⁻¹ · f`. -/
def berlekampMonic (f : List K) : List K := smul (lead f)⁻¹ (trim f)

/-- The monic associate is `C (lc f)⁻¹ * f`. -/
theorem toPoly_berlekampMonic (f : List K) :
    toPoly (berlekampMonic f) = C (toPoly f).leadingCoeff⁻¹ * toPoly f := by
  rw [berlekampMonic, toPoly_smul, toPoly_trim, lead_eq]

/-- The monic associate of a nonzero `f` is monic. -/
theorem berlekampMonic_monic {f : List K} (hf : toPoly f ≠ 0) :
    (toPoly (berlekampMonic f)).Monic := by
  rw [toPoly_berlekampMonic]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hf))

/-- The monic associate has the degree of `f`. -/
theorem natDegree_berlekampMonic {f : List K} (hf : toPoly f ≠ 0) :
    (toPoly (berlekampMonic f)).natDegree = (toPoly f).natDegree := by
  rw [toPoly_berlekampMonic, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hf))]

/-- The monic associate of a nonzero `f` has `deg f + 1` coefficients. -/
theorem length_berlekampMonic {f : List K} (hf : toPoly f ≠ 0) :
    (berlekampMonic f).length = (toPoly f).natDegree + 1 := by
  rw [berlekampMonic, length_smul, length_trim, ite_eq_right hf]

end Main

section MainFp

variable {p : ℕ} [Fact p.Prime]

/-- All elements of `𝔽ₚ = ZMod p`: the list `0, 1, …, p − 1`. -/
def berlekampElts (p : ℕ) : List (ZMod p) := (List.range p).map (Nat.cast : ℕ → ZMod p)

/-- `berlekampElts p` lists every element of `𝔽ₚ`. -/
theorem mem_berlekampElts (s : ZMod p) : s ∈ berlekampElts p := by
  rw [berlekampElts, List.mem_map]
  exact ⟨s.val, List.mem_range.2 (ZMod.val_lt s), ZMod.natCast_zmod_val s⟩

omit [Fact p.Prime] in
/-- `berlekampElts p` has `p` entries. -/
@[simp] theorem length_berlekampElts : (berlekampElts p).length = p := by
  simp [berlekampElts]

/-- **Berlekamp's algorithm** (deterministic version, [LLL82, (3.5)], [7, Sect. 4.6.2]): the
monic irreducible factors of a squarefree `f ∈ 𝔽ₚ[X]` of positive degree. -/
def berlekamp (p : ℕ) [Fact p.Prime] (f : List (ZMod p)) : List (List (ZMod p)) :=
  berlekampSplitAll (berlekampElts p) (berlekampKernel p (berlekampMonic f)) [berlekampMonic f]

/-- The invariant holds for the output, with all `v − s` (`v` a kernel vector, `s ∈ 𝔽ₚ`) used. -/
theorem berlekampInv_berlekamp {f : List (ZMod p)} (hf : 0 < (toPoly f).natDegree)
    (hsq : Squarefree (toPoly f)) :
    BerlekampInv (toPoly (berlekampMonic f))
      (∅ ∪ {x | ∃ v ∈ berlekampKernel p (berlekampMonic f), ∃ s ∈ berlekampElts p,
        x = toPoly v - C s}) (berlekamp p f) := by
  have hf0 : toPoly f ≠ 0 := by
    rintro h
    rw [h, natDegree_zero] at hf
    exact lt_irrefl 0 hf
  have hFm := berlekampMonic_monic hf0
  have hFsq : Squarefree (toPoly (berlekampMonic f)) := by
    refine hsq.squarefree_of_dvd ?_
    rw [toPoly_berlekampMonic]
    exact (IsUnit.mul_left_dvd (isUnit_C.2 (Ne.isUnit
      (inv_ne_zero (leadingCoeff_ne_zero.2 hf0))))).2 dvd_rfl
  refine berlekampInv_splitAll hFsq _ _ _ _ ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨hFm, by rw [natDegree_berlekampMonic hf0]; exact hf⟩
  · simp
  · intro g _ w hw
    exact absurd hw (Set.notMem_empty w)

/-- **Correctness of Berlekamp's algorithm**: for `f ∈ 𝔽ₚ[X]` squarefree of positive degree, the
output consists of monic irreducible polynomials, without repetition, whose product is the monic
associate `C (lc f)⁻¹ * f`, and every monic irreducible factor of `f` occurs in it. -/
theorem berlekamp_spec {f : List (ZMod p)} (hf : 0 < (toPoly f).natDegree)
    (hsq : Squarefree (toPoly f)) :
    (∀ g ∈ berlekamp p f, (toPoly g).Monic ∧ Irreducible (toPoly g)) ∧
      ((berlekamp p f).map toPoly).prod = C (toPoly f).leadingCoeff⁻¹ * toPoly f ∧
      ((berlekamp p f).map toPoly).Nodup ∧
      ∀ q : (ZMod p)[X], q.Monic → Irreducible q → q ∣ toPoly f →
        q ∈ (berlekamp p f).map toPoly := by
  have hf0 : toPoly f ≠ 0 := by
    rintro h
    rw [h, natDegree_zero] at hf
    exact lt_irrefl 0 hf
  set F := berlekampMonic f with hFdef
  have hFm : (toPoly F).Monic := berlekampMonic_monic hf0
  have hFsq : Squarefree (toPoly F) := by
    refine hsq.squarefree_of_dvd ?_
    rw [hFdef, toPoly_berlekampMonic]
    exact (IsUnit.mul_left_dvd (isUnit_C.2 (Ne.isUnit
      (inv_ne_zero (leadingCoeff_ne_zero.2 hf0))))).2 dvd_rfl
  have hn : 0 < deg F := by
    rw [deg_eq, hFdef, natDegree_berlekampMonic hf0]
    exact hf
  have hI := berlekampInv_berlekamp (p := p) hf hsq
  rw [← hFdef] at hI
  obtain ⟨hI1, hI2, hI3⟩ := hI
  set V := berlekampKernel p F with hV
  set S : Set (ZMod p)[X] := {x | ∃ c ∈ V, toPoly c = x} with hS
  have hspan : ∀ w : (ZMod p)[X], w.degree < (toPoly F).natDegree → toPoly F ∣ w ^ p - w →
      w ∈ Submodule.span (ZMod p) S := by
    intro w hw1 hw2
    have : w ∈ berlekampSpan V := by
      rw [hV, mem_berlekampSpan_kernel hFm hn, deg_eq]
      exact ⟨hw1, hw2⟩
    exact this
  have hSB : ∀ v ∈ S, toPoly F ∣ v ^ p - v := by
    rintro v ⟨c, hc, rfl⟩
    have : toPoly c ∈ berlekampSpan V := Submodule.subset_span ⟨c, hc, rfl⟩
    rw [hV, mem_berlekampSpan_kernel hFm hn] at this
    exact this.2
  have hirr : ∀ g ∈ berlekamp p f, Irreducible (toPoly g) := by
    intro g hg
    refine berlekamp_irreducible_of_separated hFm hFsq (hI1 g hg).1 (hI1 g hg).2
      (by rw [← hI2]; exact List.dvd_prod (List.mem_map_of_mem hg)) hspan hSB ?_
    rintro v ⟨c, hc, rfl⟩ s
    exact hI3 g hg _ (Or.inr ⟨c, hc, s, mem_berlekampElts s, rfl⟩)
  have hprod : ((berlekamp p f).map toPoly).prod = C (toPoly f).leadingCoeff⁻¹ * toPoly f := by
    rw [hI2, hFdef, toPoly_berlekampMonic]
  refine ⟨fun g hg => ⟨(hI1 g hg).1, hirr g hg⟩, hprod, ?_, ?_⟩
  · apply berlekamp_nodup_of_squarefree
    · intro q hq
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      exact (hirr g hg).not_isUnit
    · rw [hI2]
      exact hFsq
  · intro q hqm hqi hqf
    have hqF : q ∣ (List.map toPoly (berlekamp p f)).prod := by
      rw [hprod]
      exact dvd_mul_of_dvd_right hqf _
    obtain ⟨g', hg', hqg'⟩ := (hqi.prime.dvd_prod_iff).1 hqF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    have := eq_of_monic_of_associated hqm (hI1 g hg).1 (hqi.associated_of_dvd (hirr g hg) hqg')
    rw [this]
    exact hg'

/-- **The output is the set of monic irreducible factors**: for `f` squarefree of positive degree,
`q` occurs in `berlekamp p f` iff `q` is a monic irreducible factor of `f`. -/
theorem mem_berlekamp_iff {f : List (ZMod p)} (hf : 0 < (toPoly f).natDegree)
    (hsq : Squarefree (toPoly f)) (q : (ZMod p)[X]) :
    q ∈ (berlekamp p f).map toPoly ↔ q.Monic ∧ Irreducible q ∧ q ∣ toPoly f := by
  obtain ⟨h1, h2, -, h4⟩ := berlekamp_spec hf hsq
  refine ⟨fun hq => ?_, fun ⟨hm, hi, hd⟩ => h4 q hm hi hd⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
  refine ⟨(h1 g hg).1, (h1 g hg).2, ?_⟩
  have hf0 : toPoly f ≠ 0 := by
    rintro h
    rw [h, natDegree_zero] at hf
    exact lt_irrefl 0 hf
  have hdvd : toPoly g ∣ C (toPoly f).leadingCoeff⁻¹ * toPoly f := by
    rw [← h2]
    exact List.dvd_prod hq
  have e : toPoly f = C (toPoly f).leadingCoeff * (C (toPoly f).leadingCoeff⁻¹ * toPoly f) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hf0), C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right hdvd _

/-- **Lengths**: every output factor has at most `deg f + 1` coefficients. -/
theorem berlekamp_factor_length_le {f : List (ZMod p)} (hf : 0 < (toPoly f).natDegree) :
    ∀ g ∈ berlekamp p f, g.length ≤ (toPoly f).natDegree + 1 := by
  have hf0 : toPoly f ≠ 0 := by
    rintro h
    rw [h, natDegree_zero] at hf
    exact lt_irrefl 0 hf
  have hV := (length_berlekampKernel_le p (berlekampMonic f)).2
  rw [deg_eq, natDegree_berlekampMonic hf0] at hV
  refine berlekampSplitAll_length_le (Nat.succ_pos _) _ _
    (fun v hv => (hV v hv).trans (Nat.le_succ _)) _ ?_
  intro g hg
  rw [List.mem_singleton] at hg
  subst hg
  rw [length_berlekampMonic hf0]

end MainFp

/-! ### Operation count -/

section Ops

/-- Operations of `mul` on lists of lengths at most `a` and `b`: per entry of the first list, a
scalar multiple (`b`) and an addition of lists of length at most `a + b`. -/
def berlekampMulOps (a b : ℕ) : ℕ := a * (a + 2 * b)

/-- Operations of `berlekampXPowMod p F` for `F` of length `L`: `1 mod F`, then `p` remainders of
lists of length at most `L`. -/
def berlekampXPowOps (p L : ℕ) : ℕ := modMonicOps 1 L + p * modMonicOps L L

/-- Operations of `berlekampRows p F` (given `X^p mod F`) for `F` of degree `n` and length
`L = n + 1`: `1 mod F`, then `n` products of lists of length at most `n` and remainders of lists of
length at most `2 n`. -/
def berlekampRowsOps (n L : ℕ) : ℕ :=
  modMonicOps 1 L + n * (berlekampMulOps n n + modMonicOps (2 * n) L)

/-- Operations of one functional `berlekampPhi` (`n` rows): `n` products, `n` additions and a
subtraction. -/
def berlekampPhiOps (n : ℕ) : ℕ := 2 * n + 1

/-- Operations of one elimination step on at most `n` vectors of length at most `n`: a functional
and a test per vector up to the pivot; per later vector, two functionals, a division, a scalar
multiple and a difference. -/
def berlekampKerStepOps (n : ℕ) : ℕ :=
  n * (berlekampPhiOps n + 1) + n * (2 * berlekampPhiOps n + 2 * n + 1)

/-- Operations of the kernel computation: `n` elimination steps. -/
def berlekampKernelOps (n : ℕ) : ℕ := n * berlekampKerStepOps n

/-- Operations of `berlekampSplitOne` on lists of length at most `L`: the gcd, three degrees
(trims), two comparisons and the division. -/
def berlekampFactorOps (L : ℕ) : ℕ := gcdFOps L + 3 * L + 2 + divModFOps L L

variable {K : Type*} [Field K] [DecidableEq K]

/-- Operations of `berlekampSplitBy w G` (lists of length at most `L`): one split per factor. -/
def berlekampSplitByOps (L : ℕ) (G : List (List K)) : ℕ := G.length * berlekampFactorOps L

/-- Operations of `berlekampSplitVec elts v G`, following the loop over `elts`: the difference
`v − s` (`L`) and a splitting pass over the current factors. -/
def berlekampSplitVecOps (L : ℕ) (v : List K) : List K → List (List K) → ℕ
  | [], _ => 0
  | s :: ss, G => L + berlekampSplitByOps L G +
      berlekampSplitVecOps L v ss (berlekampSplitBy (sub v [s]) G)

/-- Operations of `berlekampSplitAll elts V G`, following the loop over `V`. -/
def berlekampSplitAllOps (L : ℕ) (elts : List K) : List (List K) → List (List K) → ℕ
  | [], _ => 0
  | v :: V, G => berlekampSplitVecOps L v elts G +
      berlekampSplitAllOps L elts V (berlekampSplitVec elts v G)

/-- The loop over `s ∈ elts` costs at most `|elts| (L + deg F · berlekampFactorOps L)`, since
there are never more than `deg F` factors (`length_le_of_berlekampInv`). -/
theorem berlekampSplitVecOps_le {F : K[X]} (hF : Squarefree F) (L : ℕ) (v : List K) :
    ∀ (elts : List K) (W : Set K[X]) (G : List (List K)), BerlekampInv F W G →
      berlekampSplitVecOps L v elts G ≤ elts.length * (L + F.natDegree * berlekampFactorOps L)
  | [], _, _, _ => by simp [berlekampSplitVecOps]
  | s :: ss, W, G, hI => by
    have h1 := berlekampInv_splitBy hF hI (sub v [s])
    have h2 := berlekampSplitVecOps_le hF L v ss _ _ h1
    have h3 := Nat.mul_le_mul_right (berlekampFactorOps L) (length_le_of_berlekampInv hI)
    rw [berlekampSplitVecOps, berlekampSplitByOps, List.length_cons, Nat.succ_mul]
    omega

/-- The splitting loop costs at most `|V| |elts| (L + deg F · berlekampFactorOps L)`. -/
theorem berlekampSplitAllOps_le {F : K[X]} (hF : Squarefree F) (L : ℕ) (elts : List K) :
    ∀ (V : List (List K)) (W : Set K[X]) (G : List (List K)), BerlekampInv F W G →
      berlekampSplitAllOps L elts V G ≤
        V.length * (elts.length * (L + F.natDegree * berlekampFactorOps L))
  | [], _, _, _ => by simp [berlekampSplitAllOps]
  | v :: V, W, G, hI => by
    have h1 := berlekampInv_splitVec hF v elts W G hI
    have h2 := berlekampSplitAllOps_le hF L elts V _ _ h1
    have h3 := berlekampSplitVecOps_le hF L v elts W G hI
    rw [berlekampSplitAllOps, List.length_cons, Nat.succ_mul]
    omega

end Ops

section OpsFp

variable {p : ℕ} [Fact p.Prime]

/-- **Operation count of Berlekamp's algorithm** on `f` (one unit per arithmetic operation or
comparison in `𝔽ₚ`, inverses included): the monic associate (`3 |f| + 2`), `X^p mod F`, the rows,
the kernel, and the splitting loop as it runs. Here `n = deg f` and `L = n + 1` bounds the length
of every list involved (`berlekamp_factor_length_le`, `length_berlekampKernel_le`,
`berlekampRows_spec`, `berlekampXPowMod_spec`). -/
def berlekampOps (p : ℕ) [Fact p.Prime] (f : List (ZMod p)) : ℕ :=
  3 * f.length + 2 + berlekampXPowOps p (deg (berlekampMonic f) + 1) +
    berlekampRowsOps (deg (berlekampMonic f)) (deg (berlekampMonic f) + 1) +
    berlekampKernelOps (deg (berlekampMonic f)) +
    berlekampSplitAllOps (deg (berlekampMonic f) + 1) (berlekampElts p)
      (berlekampKernel p (berlekampMonic f)) [berlekampMonic f]

/-- The polynomial arithmetic behind `berlekampOps_le`. -/
theorem berlekamp_ops_arith (n p : ℕ) (hn : 1 ≤ n) (hp : 2 ≤ p) :
    berlekampXPowOps p (n + 1) + berlekampRowsOps n (n + 1) + berlekampKernelOps n +
      n * (p * ((n + 1) + n * berlekampFactorOps (n + 1))) ≤ 100 * p * (n + 1) ^ 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [berlekampXPowOps, berlekampRowsOps, berlekampKernelOps, berlekampKerStepOps,
    berlekampPhiOps, berlekampFactorOps, berlekampMulOps, gcdFOps, divModFOps, modMonicOps,
    divModMonicOps, divStepOps]
  ring_nf
  omega

/-- **The operation count is polynomial in `p` and `n`**: for `f` squarefree of degree `n ≥ 1`,
`berlekampOps p f ≤ 3 |f| + 2 + 100 p (n + 1)^5`. -/
theorem berlekampOps_le {f : List (ZMod p)} (hf : 0 < (toPoly f).natDegree)
    (hsq : Squarefree (toPoly f)) :
    berlekampOps p f ≤ 3 * f.length + 2 + 100 * p * ((toPoly f).natDegree + 1) ^ 5 := by
  have hf0 : toPoly f ≠ 0 := by
    rintro h
    rw [h, natDegree_zero] at hf
    exact lt_irrefl 0 hf
  have hn : deg (berlekampMonic f) = (toPoly f).natDegree := by
    rw [deg_eq, natDegree_berlekampMonic hf0]
  have hFsq : Squarefree (toPoly (berlekampMonic f)) := by
    refine hsq.squarefree_of_dvd ?_
    rw [toPoly_berlekampMonic]
    exact (IsUnit.mul_left_dvd (isUnit_C.2 (Ne.isUnit
      (inv_ne_zero (leadingCoeff_ne_zero.2 hf0))))).2 dvd_rfl
  have hI0 : BerlekampInv (toPoly (berlekampMonic f)) ∅ [berlekampMonic f] := by
    refine ⟨?_, by simp, fun g _ w hw => absurd hw (Set.notMem_empty w)⟩
    intro g hg
    rw [List.mem_singleton] at hg
    subst hg
    exact ⟨berlekampMonic_monic hf0, by rw [natDegree_berlekampMonic hf0]; exact hf⟩
  have hsplit := berlekampSplitAllOps_le hFsq (deg (berlekampMonic f) + 1) (berlekampElts p)
    (berlekampKernel p (berlekampMonic f)) ∅ [berlekampMonic f] hI0
  have hV := (length_berlekampKernel_le p (berlekampMonic f)).1
  rw [length_berlekampElts, natDegree_berlekampMonic hf0] at hsplit
  rw [hn] at hsplit hV
  have hsplit' := hsplit.trans (Nat.mul_le_mul_right _ hV)
  have harith := berlekamp_ops_arith (toPoly f).natDegree p hf (Fact.out : p.Prime).two_le
  unfold berlekampOps
  rw [hn]
  omega

end OpsFp

end ShortestVectorLIP.Factoring
