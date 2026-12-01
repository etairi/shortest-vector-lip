import ShortestVectorLIP.Factoring.Lattice
import ShortestVectorLIP.LLL.Reduced

/-!
# Proposition (2.7) of [LLL82]: short vectors of `L` are divisible by `h₀`

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §2, pp. 527–528. Notation as in
`ShortestVectorLIP.Factoring.Lattice`: a prime `p`, `k ≥ 1`, `f ∈ ℤ[X]` of degree `n > 0`, `h` with
(2.1)–(2.4) (`LLLHyp p k f h`), `l = deg(h)`, `h₀` as in (2.5) (`IsH0 p f h h₀`), `m ≥ l`, and the
lattice `L` of (2.6) (`latLPoly p k h m`).

## Statement

"(2.7) **Proposition.** Let `b ∈ L` satisfy

(2.8) `p^{kl} > |f|^m · |b|^n`.

Then `b` is divisible by `h₀` in `ℤ[X]`, and in particular `gcd(f, b) ≠ 1`."

* `prop_2_7`: (2.8) in the integer form `(|f|²)^m (|b|²)^n < (p^k)^{2l}` on squared lengths
  (`polyNormSq`); `gcd` is the normalized gcd of `ℤ[X]`.
* `prop_2_7_real`: LLL82's real condition (2.8), via `cond_2_8_iff`.
* `prop27_dvd_and_gcd_ne_one`: the same for every `m`. LLL82's proof never uses the standing
  assumption `m ≥ l` of (2.6) (only `deg(b) ≤ m`), so `prop_2_7` does not use its hypothesis
  `m ≥ l`.

## LLL82's proof, step by step

* "We may assume that `b ≠ 0`. Let `g = gcd(f, b)`. By (2.5) it suffices to show that `(h mod p)`
  divides `(g mod p)`" (`LLLHyp.h0_dvd_of_dvd`, (i) ⇒ (iii) of (2.5) for `g ∣ f`; then
  `h₀ ∣ g ∣ b`). "Suppose that this is not the case. Then by (2.3) we have
  (2.9) `λ₃h + μ₃g = 1 − pν₃`": `(h mod p)` and `(g mod p)` are coprime in `𝔽ₚ[X]`
  (`Irreducible.coprime_iff_not_dvd`), hence also modulo `p^k` (`isCoprime_polyMod_pow`, which is
  LLL82's multiplication by `1 + pν₃ + p²ν₃² + … + p^{k−1}ν₃^{k−1}` in the proof of (2.11)).
* "Put `e = deg(g)` and `m′ = deg(b)`. Clearly `0 ≤ e ≤ m′ ≤ m`. We define
  `M = {λf + μb : λ, μ ∈ ℤ[X], deg(λ) < m′ − e, deg(μ) < n − e} ⊂ ℤ + ℤ·X + … + ℤ·X^{n+m′−e−1}`.
  Let `M′` be the projection of `M` on `ℤ·X^e + ℤ·X^{e+1} + … + ℤ·X^{n+m′−e−1}`." We write
  `f = g·(f/g)`, `b = g·(b/g)` with `gcd(f/g, b/g) = 1` (`extract_gcd`), so that
  `m′ − e = deg(b/g)` and `n − e = deg(f/g)`. `M′` is represented by the integer square matrix
  `prop27Mat` of size `r = (m′ − e) + (n − e)` whose rows are the projections of `X^i f`
  (`i < m′ − e`) and `X^j b` (`j < n − e`) (`prop27Row`); the integer combinations of its rows are
  the projections of the elements `prop27Comb` of `M` (`prop27_vecMul_apply`), which lie in
  `ℤ + ℤ·X + … + ℤ·X^{n+m′−e−1}` (`prop27_coeff_comb_eq_zero`).
* "Suppose that `λf + μb` projects to `0` in `M′` … Then `deg(λf + μb) < e`, but `g` divides
  `λf + μb`, so `λf + μb = 0`. From `λ·(f/g) = −μ·(b/g)` and `gcd(f/g, b/g) = 1` it follows that
  `f/g` divides `μ`. But `deg(μ) < n − e = deg(f/g)`, so `μ = 0`, and therefore also `λ = 0`.":
  the projections are linearly independent, i.e. the matrix has nonzero determinant
  (`prop27_det_ne_zero`).
* (2.10) "From Hadamard's inequality (1.10) and (2.8) we obtain
  `d(M′) ≤ |f|^{m′−e} · |b|^{n−e} ≤ |f|^m · |b|^n < p^{kl}`": `prop27_det_sq_le` (Hadamard's
  inequality `LLL.gsDet_le_prod_dot`, squared, over `ℚ`: `prop27_det_sq_le_prod`; projections only
  drop coefficients: `prop27_sum_coeff_sq_le`), then `|f|, |b| ≥ 1`.
* (2.11) "`{v ∈ M : deg(v) < e + l} ⊂ p^kℤ[X]`", proved via
  (2.12) "`λ₄h + μ₄v ≡ v/g mod p^kℤ[X]`": `prop27_eq_2_11`. `(h mod p^k)` divides `(v mod p^k)`
  ("From `v ∈ M` and `b ∈ L`", with (2.2): `prop27_polyMod_dvd_comb`); being coprime to
  `(g mod p^k)` it divides `(v/g mod p^k)` (this is what (2.12) expresses), which has degree `< l`,
  while `(h mod p^k)` is monic of degree `l`; "Therefore `v/g ≡ 0 mod p^kℤ[X]`, so also
  `v ≡ 0 mod p^kℤ[X]`."
* `d(M′) ≥ p^{kl}`, from (2.11) and "`e + l − 1 ≤ n + m′ − e − 1` because `g` divides `b` and
  `(h mod p)` divides `(f/g mod p)`" (we prove `l ≤ n − e`). "Combined with (2.10) this is the
  desired contradiction."
* "in particular `gcd(f, b) ≠ 1`": `h₀` divides `f` and `b`, hence `gcd(f, b)`, and is not a
  unit.

## Deviation from LLL82: the lower bound `d(M′) ≥ p^{kl}`

LLL82 choose "a basis `b_e, b_{e+1}, …, b_{n+m′−e−1}` of `M′` with `deg(b_j) = j`" (their
reference [4], Cassels, *An introduction to the geometry of numbers*, Chap. I, Theorem I.A),
observe from (2.11) that the leading coefficients of `b_e, …, b_{e+l−1}` are divisible by `p^k`,
and use that `d(M′)` is the absolute value of the product of the leading coefficients. We do not
construct this triangular basis; we use the index of `M′` instead.
`prop27_pow_le_natAbs_det`: for an integer square matrix `S` of size `r` with `det S ≠ 0` and
`l ≤ r`, if every integer combination of the rows of `S` whose coordinates `j ≥ l` vanish has its
coordinates `j < l` divisible by `q`, then `q^l ≤ |det S|`. Indeed `|det S|` is the index of the
row lattice in `ℤ^r` (`Submodule.natAbs_det_basis_change`), and
`t ↦ (t_0, …, t_{l−1}, 0, …, 0) + (row lattice)` maps `{0, …, q − 1}^l` injectively into the
quotient. For the matrix of `M′` the hypothesis is exactly (2.11): an element of `M` whose
coordinates at `X^{e+l}, …, X^{n+m′−e−1}` vanish has degree `< e + l`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### A determinant bound from divisibility of the leading coordinates -/

/-- **The index argument replacing LLL82's triangular basis.** Let `S` be an integer `r × r`
matrix with `det S ≠ 0`, let `l ≤ r`, and suppose that every integer combination `c S` of the rows
of `S` whose coordinates `j ≥ l` all vanish has all its coordinates `j < l` divisible by `q`. Then
`q^l ≤ |det S|`. Proof: `|det S|` is the index of the row lattice `N` of `S` in `ℤ^r`
(`Submodule.natAbs_det_basis_change`), and `t ↦ (t_0, …, t_{l−1}, 0, …, 0) + N` maps
`{0, …, q − 1}^l` injectively into `ℤ^r / N`: the difference of two such vectors lies in `N` and
vanishes in the coordinates `≥ l`, so it is divisible by `q` with entries in `(−q, q)`. -/
theorem prop27_pow_le_natAbs_det {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (hS : S.det ≠ 0)
    (q l : ℕ) (hl : l ≤ r)
    (hdiv : ∀ c : Fin r → ℤ, (∀ j : Fin r, l ≤ (j : ℕ) → (Matrix.vecMul c S) j = 0) →
      ∀ j : Fin r, (j : ℕ) < l → (q : ℤ) ∣ (Matrix.vecMul c S) j) :
    q ^ l ≤ S.det.natAbs := by
  classical
  have hli : LinearIndependent ℤ (fun i => S i) := linearIndependent_of_det_ne_zero S hS
  set N : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (Set.range fun i => S i) with hN
  let bN : Module.Basis (Fin r) ℤ N := Module.Basis.span hli
  have hcard : S.det.natAbs = Nat.card ((Fin r → ℤ) ⧸ N) := by
    rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin r)) N bN]
    congr 1
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Function.comp_apply,
      Module.Basis.coe_span_apply, Matrix.transpose_apply]
  have hfin : Finite ((Fin r → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Int.natAbs_ne_zero.2 hS)
  let φ : (Fin l → Fin q) → (Fin r → ℤ) ⧸ N := fun t =>
    Submodule.Quotient.mk (fun j => if hj : (j : ℕ) < l then ((t ⟨j, hj⟩ : ℕ) : ℤ) else 0)
  have hφ : Function.Injective φ := by
    intro t t' htt'
    have hmem := (Submodule.Quotient.eq N).1 htt'
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
    set x : Fin r → ℤ := fun j => if hj : (j : ℕ) < l then ((t ⟨j, hj⟩ : ℕ) : ℤ) else 0 with hx
    set y : Fin r → ℤ := fun j => if hj : (j : ℕ) < l then ((t' ⟨j, hj⟩ : ℕ) : ℤ) else 0
      with hy
    have hvec : Matrix.vecMul c S = x - y := by
      rw [← hc]
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    have h1 : ∀ j : Fin r, l ≤ (j : ℕ) → (Matrix.vecMul c S) j = 0 := by
      intro j hj
      rw [hvec, Pi.sub_apply, hx, hy]
      dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), sub_zero]
    funext i
    have h2 := hdiv c h1 ⟨i, by omega⟩ i.isLt
    rw [hvec, Pi.sub_apply, hx, hy] at h2
    dsimp only at h2
    rw [dite_eq_left i.isLt, dite_eq_left i.isLt] at h2
    have h2' : (q : ℤ) ∣ ((t i : ℕ) : ℤ) - ((t' i : ℕ) : ℤ) := h2
    apply Fin.ext
    have hlt1 := (t i).isLt
    have hlt2 := (t' i).isLt
    have habs : |((t i : ℕ) : ℤ) - ((t' i : ℕ) : ℤ)| < q := by
      rw [abs_lt]
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h2' habs
    omega
  calc q ^ l = Nat.card (Fin l → Fin q) := by simp
    _ ≤ Nat.card ((Fin r → ℤ) ⧸ N) := Nat.card_le_card_of_injective φ hφ
    _ = S.det.natAbs := hcard.symm

/-! ### Hadamard's inequality for an integer matrix -/

/-- **Hadamard's inequality** [LLL82, (1.10)] for an integer matrix, squared:
`det(S)² ≤ ∏_i |s_i|²` for the rows `s_i` (from `LLL.gsDet_le_prod_dot` over `ℚ`). -/
theorem prop27_det_sq_le_prod {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    S.det ^ 2 ≤ ∏ i, ∑ j, S i j ^ 2 := by
  have h := ShortestVectorLIP.LLL.gsDet_le_prod_dot (K := ℚ) (fun i j => (S i j : ℚ))
  rw [ShortestVectorLIP.LLL.gsDet_eq_det_sq] at h
  have hdet : (Matrix.of fun i j => (S i j : ℚ)).det = (S.det : ℚ) := by
    rw [Int.cast_det]
    rfl
  have hprod : (∏ i, (fun i j => (S i j : ℚ)) i ⬝ᵥ (fun i j => (S i j : ℚ)) i) =
      ((∏ i, ∑ j, S i j ^ 2 : ℤ) : ℚ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dotProduct, sq]
  rw [hdet, hprod] at h
  exact_mod_cast h

/-- The squared length of a projection of `P` on consecutive coordinates `X^e, …, X^{e+r−1}` is
at most `|P|²`. -/
theorem prop27_sum_coeff_sq_le (P : ℤ[X]) (e r : ℕ) :
    ∑ j : Fin r, P.coeff (e + j) ^ 2 ≤ (polyNormSq P : ℤ) := by
  have h1 : ∑ j : Fin r, P.coeff (e + j) ^ 2 = ∑ t ∈ Finset.Ico e (e + r), P.coeff t ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range (fun j => P.coeff (e + j) ^ 2) r]
  have h2 : (polyNormSq P : ℤ) =
      ∑ t ∈ Finset.range (e + r + P.natDegree + 1), P.coeff t ^ 2 := by
    rw [polyNormSq_eq_sum_range (N := e + r + P.natDegree + 1) (by omega)]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sq_abs]
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => sq_nonneg _
  intro t ht
  rw [Finset.mem_Ico] at ht
  rw [Finset.mem_range]
  omega

/-! ### The lattice `M′` -/

/-- The polynomials whose projections are the rows of the matrix of `M′`: `f X^i` for `i < a` and
`b X^{i−a}` for `i ≥ a` (with `a = m′ − e`). -/
noncomputable def prop27Row (f b : ℤ[X]) (a i : ℕ) : ℤ[X] :=
  if i < a then f * X ^ i else b * X ^ (i - a)

/-- The integer matrix of `M′`: row `i` is the projection of `prop27Row f b a i` on the
coordinates `X^e, …, X^{e+r−1}` (entry `(i, j)` is the coefficient of `X^{e+j}`). -/
noncomputable def prop27Mat (f b : ℤ[X]) (e a r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => (prop27Row f b a i).coeff (e + j)

/-- The element `∑_i c_i (row i)` of `M`. -/
noncomputable def prop27Comb (f b : ℤ[X]) (a : ℕ) {r : ℕ} (c : Fin r → ℤ) : ℤ[X] :=
  ∑ i, C (c i) * prop27Row f b a i

/-- The integer combinations of the rows of the matrix of `M′` are the projections of the elements
of `M`: the `j`-th coordinate of `c S` is the coefficient of `X^{e+j}` in `∑_i c_i (row i)`. -/
theorem prop27_vecMul_apply (f b : ℤ[X]) (e a : ℕ) {r : ℕ} (c : Fin r → ℤ) (j : Fin r) :
    Matrix.vecMul c (prop27Mat f b e a r) j = (prop27Comb f b a c).coeff (e + j) := by
  simp [Matrix.vecMul, dotProduct, prop27Mat, prop27Comb]

/-- The elements of `M` lie in `ℤ + ℤ X + … + ℤ X^{n+m′−e−1}`. -/
theorem prop27_coeff_comb_eq_zero {f b : ℤ[X]} {e a d : ℕ} (hf : f.natDegree = e + d)
    (hb : b.natDegree = e + a) (c : Fin (a + d) → ℤ) {t : ℕ} (ht : e + (a + d) ≤ t) :
    (prop27Comb f b a c).coeff t = 0 := by
  rw [prop27Comb, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_C_mul, prop27Row]
  have hi := i.isLt
  split_ifs with h
  · rw [coeff_mul_X_pow', ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero]
  · rw [coeff_mul_X_pow', ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero]

/-- A common divisor of `f` and `b` divides every element of `M`. -/
theorem prop27_dvd_comb {f b g : ℤ[X]} (hgf : g ∣ f) (hgb : g ∣ b) (a : ℕ) {r : ℕ}
    (c : Fin r → ℤ) : g ∣ prop27Comb f b a c := by
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
  rw [prop27Row]
  split_ifs
  · exact dvd_mul_of_dvd_left hgf _
  · exact dvd_mul_of_dvd_left hgb _

/-- A common divisor of `f` and `b` modulo `q` divides every element of `M` modulo `q`. -/
theorem prop27_polyMod_dvd_comb {q : ℕ} {f b h : ℤ[X]} (hf : polyMod q h ∣ polyMod q f)
    (hb : polyMod q h ∣ polyMod q b) (a : ℕ) {r : ℕ} (c : Fin r → ℤ) :
    polyMod q h ∣ polyMod q (prop27Comb f b a c) := by
  unfold polyMod at hf hb ⊢
  rw [prop27Comb, Polynomial.map_sum]
  refine Finset.dvd_sum fun i _ => ?_
  rw [Polynomial.map_mul]
  refine dvd_mul_of_dvd_right ?_ _
  rw [prop27Row]
  split_ifs
  · rw [Polynomial.map_mul]
    exact dvd_mul_of_dvd_left hf _
  · rw [Polynomial.map_mul]
    exact dvd_mul_of_dvd_left hb _

/-- **(2.10)**: Hadamard's inequality for the matrix of `M′`,
`d(M′)² ≤ (|f|²)^{m′−e} (|b|²)^{n−e}` (projections only drop coefficients). -/
theorem prop27_det_sq_le {f b : ℤ[X]} (e a d : ℕ) :
    (prop27Mat f b e a (a + d)).det ^ 2 ≤ (polyNormSq f : ℤ) ^ a * (polyNormSq b : ℤ) ^ d := by
  refine (prop27_det_sq_le_prod _).trans ?_
  calc ∏ i, ∑ j, (prop27Mat f b e a (a + d)) i j ^ 2
      ≤ ∏ i : Fin (a + d), (polyNormSq (prop27Row f b a i) : ℤ) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          fun i _ => prop27_sum_coeff_sq_le _ e (a + d)
    _ = (polyNormSq f : ℤ) ^ a * (polyNormSq b : ℤ) ^ d := by
        rw [Fin.prod_univ_add]
        congr 1
        · rw [← Fin.prod_const a]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [prop27Row, Fin.val_castAdd, ite_eq_left i.isLt, polyNormSq_mul_X_pow]
        · rw [← Fin.prod_const d]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [prop27Row, Fin.val_natAdd, ite_eq_right (by omega), polyNormSq_mul_X_pow]

/-- **Linear independence of the projections** ([LLL82, proof of (2.7)]): "Suppose that
`λf + μb` projects to `0` in `M′` … Then `deg(λf + μb) < e`, but `g` divides `λf + μb`, so
`λf + μb = 0`. From `λ·(f/g) = −μ·(b/g)` and `gcd(f/g, b/g) = 1` it follows that `f/g` divides
`μ`. But `deg(μ) < n − e = deg(f/g)`, so `μ = 0`, and therefore also `λ = 0`." Hence the matrix
of `M′` has nonzero determinant. -/
theorem prop27_det_ne_zero {f b g f' b' : ℤ[X]} (hf : f = g * f') (hb : b = g * b')
    (hrel : IsRelPrime f' b') (hg : g ≠ 0) (hf' : f' ≠ 0) (hb' : b' ≠ 0) :
    (prop27Mat f b g.natDegree b'.natDegree (b'.natDegree + f'.natDegree)).det ≠ 0 := by
  set e := g.natDegree with he
  set a := b'.natDegree with ha
  set d := f'.natDegree with hd
  have hfdeg : f.natDegree = e + d := by rw [hf, natDegree_mul hg hf']
  have hbdeg : b.natDegree = e + a := by rw [hb, natDegree_mul hg hb']
  rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  rintro ⟨c, hc0, hc⟩
  apply hc0
  -- `λf + μb` projects to `0`, so it has degree `< e`; `g` divides it, so it is `0`
  have hcomb : prop27Comb f b a c = 0 := by
    have hlow : ∀ t, e ≤ t → (prop27Comb f b a c).coeff t = 0 := by
      intro t ht
      by_cases ht' : t < e + (a + d)
      · have := prop27_vecMul_apply f b e a c ⟨t - e, by omega⟩
        rw [hc] at this
        rw [show t = e + (t - e) by omega]
        exact this.symm
      · exact prop27_coeff_comb_eq_zero hfdeg hbdeg c (by omega)
    by_contra hne
    have h1 : e ≤ (prop27Comb f b a c).natDegree :=
      natDegree_le_of_dvd (prop27_dvd_comb ⟨f', hf⟩ ⟨b', hb⟩ a c) hne
    exact hne (leadingCoeff_eq_zero.1 (hlow _ h1))
  -- `λ` and `μ`
  set lam : ℤ[X] := ∑ i : Fin (a + d), C (if (i : ℕ) < a then c i else 0) * X ^ (i : ℕ)
    with hlam
  set mu : ℤ[X] := ∑ i : Fin (a + d), C (if (i : ℕ) < a then 0 else c i) * X ^ ((i : ℕ) - a)
    with hmu
  have hdecomp : prop27Comb f b a c = lam * f + mu * b := by
    rw [prop27Comb, hlam, hmu, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prop27Row]
    split_ifs <;> simp only [C_0] <;> ring
  -- `f/g` divides `μ`
  have hdiv : f' ∣ mu := by
    have h1 : g * (lam * f' + mu * b') = 0 := by
      rw [← hcomb, hdecomp, hf, hb]
      ring
    have h2 : lam * f' + mu * b' = 0 := (mul_eq_zero.1 h1).resolve_left hg
    have h3 : f' ∣ mu * b' := ⟨-lam, by linear_combination h2⟩
    exact hrel.dvd_of_dvd_mul_right h3
  -- `deg μ < n − e = deg(f/g)`
  have hmudeg : ∀ t, d ≤ t → mu.coeff t = 0 := by
    intro t ht
    rw [hmu, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    have := i.isLt
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  have hmu0 : mu = 0 := by
    by_contra hne
    have h1 : d ≤ mu.natDegree := natDegree_le_of_dvd hdiv hne
    exact hne (leadingCoeff_eq_zero.1 (hmudeg _ h1))
  have hlam0 : lam = 0 := by
    have h1 : lam * f = 0 := by
      have := hdecomp
      rw [hcomb, hmu0, zero_mul, add_zero] at this
      exact this.symm
    have hf0 : f ≠ 0 := by
      rw [hf]
      exact mul_ne_zero hg hf'
    exact (mul_eq_zero.1 h1).resolve_right hf0
  -- the coefficients of `λ` and `μ` are the `c_i`
  have hlamc : ∀ i : Fin (a + d), (i : ℕ) < a → lam.coeff i = c i := by
    intro i hi
    rw [hlam, finsetSum_coeff, Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_left hi]
    · intro i' _ hne
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro heq
      exact hne (Fin.ext heq.symm)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hmuc : ∀ i : Fin (a + d), a ≤ (i : ℕ) → mu.coeff ((i : ℕ) - a) = c i := by
    intro i hi
    rw [hmu, finsetSum_coeff, Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right (by omega)]
    · intro i' _ hne
      rw [coeff_C_mul_X_pow]
      split_ifs with h1 h2
      · rfl
      · exact absurd (Fin.ext (by omega)) hne
      · rfl
    · intro h
      exact absurd (Finset.mem_univ i) h
  funext i
  by_cases hi : (i : ℕ) < a
  · rw [← hlamc i hi, hlam0, coeff_zero, Pi.zero_apply]
  · rw [← hmuc i (by omega), hmu0, coeff_zero, Pi.zero_apply]

/-- **(2.11) via (2.12)**: if `(h mod p^k)` and `(g mod p^k)` are coprime, `g ∣ v`,
`(h mod p^k) ∣ (v mod p^k)` and `deg v < e + l` (`e = deg g`, `l = deg h`), then `v ≡ 0 mod p^k`.
LLL82: "`(h mod p^k)` is of degree `l` with leading coefficient `1`, while `(v/g mod p^k)` has
degree `< e + l − e = l`. Therefore `v/g ≡ 0 mod p^kℤ[X]`, so also `v ≡ 0 mod p^kℤ[X]`." -/
theorem prop27_eq_2_11 {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k) {h g v : ℤ[X]} (hh : h.Monic)
    (hcop : IsCoprime (polyMod (p ^ k) h) (polyMod (p ^ k) g)) (hg : g ≠ 0)
    (hgv : g ∣ v) (hhv : polyMod (p ^ k) h ∣ polyMod (p ^ k) v)
    (hdeg : ∀ t, g.natDegree + h.natDegree ≤ t → v.coeff t = 0) : polyMod (p ^ k) v = 0 := by
  obtain ⟨w, rfl⟩ := hgv
  by_cases hw : w = 0
  · rw [hw, mul_zero, polyMod, Polynomial.map_zero]
  have hnt : Nontrivial (ZMod (p ^ k)) := by
    have : 1 < p ^ k := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
    exact ZMod.nontrivial_iff.2 this.ne'
  have hwdeg : w.natDegree < h.natDegree := by
    have h1 : (g * w).natDegree = g.natDegree + w.natDegree := natDegree_mul hg hw
    by_contra hcon
    have h2 := hdeg (g * w).natDegree (by omega)
    exact mul_ne_zero hg hw (leadingCoeff_eq_zero.1 h2)
  -- (2.12): `(h mod p^k)` divides `(v/g mod p^k)`
  have hdw : polyMod (p ^ k) h ∣ polyMod (p ^ k) w := by
    rw [polyMod_mul] at hhv
    exact hcop.dvd_of_dvd_mul_left hhv
  have hw0 : polyMod (p ^ k) w = 0 := by
    by_contra hne
    have hmon : (polyMod (p ^ k) h).Monic := hh.map _
    have hlt : (polyMod (p ^ k) w).natDegree < (polyMod (p ^ k) h).natDegree := by
      rw [hh.natDegree_map]
      exact natDegree_map_le.trans_lt hwdeg
    exact hmon.not_dvd_of_natDegree_lt hne hlt hdw
  rw [polyMod_mul, hw0, mul_zero]

/-! ### Proposition (2.7) -/

/-- **`h₀ ∣ b` in Proposition (2.7)**, with the integer form of (2.8), for every `m` (LLL82's
proof only uses `deg(b) ≤ m`, not the standing assumption `m ≥ l` of (2.6)). -/
theorem prop27_h0_dvd {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ b : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hb : b ∈ latLPoly p k h m)
    (h28 : polyNormSq f ^ m * polyNormSq b ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) :
    h₀ ∣ b := by
  -- "We may assume that `b ≠ 0`."
  by_cases hb0 : b = 0
  · rw [hb0]
    exact dvd_zero _
  -- `g = gcd(f, b)`, `f = g · (f/g)`, `b = g · (b/g)`, `gcd(f/g, b/g) = 1`
  obtain ⟨f', b', hf', hb', hu⟩ := extract_gcd f b
  set g := gcd f b with hg
  have hrel : IsRelPrime f' b' := gcd_isUnit_iff_isRelPrime.1 hu
  have hf0 : f ≠ 0 := H.f_ne_zero
  have hg0 : g ≠ 0 := fun h' => hf0 (by rw [hf', h', zero_mul])
  have hf'0 : f' ≠ 0 := fun h' => hf0 (by rw [hf', h', mul_zero])
  have hb'0 : b' ≠ 0 := fun h' => hb0 (by rw [hb', h', mul_zero])
  -- "By (2.5) it suffices to show that `(h mod p)` divides `(g mod p)`."
  refine dvd_trans ?_ (gcd_dvd_right f b)
  refine H.h0_dvd_of_dvd h0 (gcd_dvd_left f b) ?_
  by_contra hndvd
  -- (2.9)
  have hcop : IsCoprime (polyMod p h) (polyMod p g) := H.irreducible.coprime_iff_not_dvd.2 hndvd
  have hcopk := isCoprime_polyMod_pow k hcop
  set e := g.natDegree with he
  set a := b'.natDegree with ha
  set d := f'.natDegree with hd
  set l := h.natDegree with hl
  have hfdeg : f.natDegree = e + d := by rw [hf', natDegree_mul hg0 hf'0]
  have hbdeg : b.natDegree = e + a := by rw [hb', natDegree_mul hg0 hb'0]
  -- "`e + l − 1 ≤ n + m′ − e − 1` because `g` divides `b` and `(h mod p)` divides `(f/g mod p)`"
  have hld : l ≤ d := by
    have h1 : polyMod p h ∣ polyMod p g * polyMod p f' := by
      rw [← polyMod_mul, ← hf']
      exact H.dvd_mod_p
    have h2 : polyMod p h ∣ polyMod p f' :=
      (H.irreducible.prime.dvd_or_dvd h1).resolve_left hndvd
    have h3 : polyMod p f' ≠ 0 := by
      intro h'
      apply H.polyMod_f_ne_zero
      rw [hf', polyMod_mul, h', mul_zero]
    rw [hl, ← H.natDegree_polyMod_h]
    exact (natDegree_le_of_dvd h2 h3).trans natDegree_map_le
  -- the matrix of `M′`
  set S := prop27Mat f b e a (a + d) with hS
  have hdet : S.det ≠ 0 := prop27_det_ne_zero hf' hb' hrel hg0 hf'0 hb'0
  -- (2.10)
  have h210 : S.det ^ 2 ≤ (polyNormSq f : ℤ) ^ a * (polyNormSq b : ℤ) ^ d :=
    prop27_det_sq_le e a d
  -- `d(M′) ≥ p^{kl}`, from (2.11)
  have hge : (p ^ k) ^ l ≤ S.det.natAbs := by
    refine prop27_pow_le_natAbs_det S hdet (p ^ k) l (by omega) ?_
    intro c hc j _
    rw [hS, prop27_vecMul_apply]
    have h211 : polyMod (p ^ k) (prop27Comb f b a c) = 0 := by
      refine prop27_eq_2_11 H.k_pos H.monic hcopk hg0
        (prop27_dvd_comb ⟨f', hf'⟩ ⟨b', hb'⟩ a c) (prop27_polyMod_dvd_comb H.dvd hb.2 a c) ?_
      intro t ht
      by_cases ht' : t < e + (a + d)
      · have := prop27_vecMul_apply f b e a c ⟨t - e, by omega⟩
        rw [← hS, hc ⟨t - e, by omega⟩ (show l ≤ t - e by omega)] at this
        rw [show t = e + (t - e) by omega]
        exact this.symm
      · exact prop27_coeff_comb_eq_zero hfdeg hbdeg c (by omega)
    exact (C_dvd_iff_dvd_coeff _ _).1 ((polyMod_eq_zero_iff _ _).1 h211) (e + j)
  -- the contradiction `p^{2kl} ≤ d(M′)² ≤ |f|^{2m} |b|^{2n} < p^{2kl}`
  have hF : 1 ≤ polyNormSq f := one_le_polyNormSq hf0
  have hB : 1 ≤ polyNormSq b := one_le_polyNormSq hb0
  have ham : a ≤ m := by
    have := hb.1
    omega
  have hdn : d ≤ f.natDegree := by omega
  have h1 : polyNormSq f ^ a * polyNormSq b ^ d ≤
      polyNormSq f ^ m * polyNormSq b ^ f.natDegree :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hF ham) (Nat.pow_le_pow_right hB hdn)
  have h2 : ((p ^ k) ^ l) ^ 2 ≤ S.det.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
  have h3 : S.det.natAbs ^ 2 ≤ polyNormSq f ^ a * polyNormSq b ^ d := by
    have h4 : ((S.det.natAbs ^ 2 : ℕ) : ℤ) = S.det ^ 2 := by
      push_cast
      exact sq_abs _
    exact_mod_cast h4 ▸ h210
  have h5 : (p ^ k) ^ (2 * l) = ((p ^ k) ^ l) ^ 2 := by ring
  omega

/-- **Proposition (2.7) for every `m`** (integer form of (2.8)): `h₀ ∣ b` and `gcd(f, b) ≠ 1`.
LLL82's proof does not use the standing assumption `m ≥ l` of (2.6). "In particular
`gcd(f, b) ≠ 1`": `h₀` divides `f` and `b`, hence `gcd(f, b)`, and `h₀` is not a unit. -/
theorem prop27_dvd_and_gcd_ne_one {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ b : ℤ[X]}
    (H : LLLHyp p k f h) (h0 : IsH0 p f h h₀) (hb : b ∈ latLPoly p k h m)
    (h28 : polyNormSq f ^ m * polyNormSq b ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) :
    h₀ ∣ b ∧ gcd f b ≠ 1 := by
  have hdvd : h₀ ∣ b := prop27_h0_dvd H h0 hb h28
  refine ⟨hdvd, fun h1 => ?_⟩
  have h2 : h₀ ∣ gcd f b := dvd_gcd h0.2.1 hdvd
  rw [h1] at h2
  exact h0.1.not_isUnit (isUnit_of_dvd_one h2)

/-- **Proposition (2.7)** [LLL82]: "Let `b ∈ L` satisfy (2.8) `p^{kl} > |f|^m · |b|^n`. Then `b` is
divisible by `h₀` in `ℤ[X]`, and in particular `gcd(f, b) ≠ 1`." Here (2.8) is in the integer
form `(|f|²)^m (|b|²)^n < (p^k)^{2l}` on squared lengths (`cond_2_8_iff`), `L = latLPoly p k h m`
is the lattice of (2.6), and `gcd` is the normalized gcd of `ℤ[X]`. The hypothesis `m ≥ l` of
(2.6) is not needed (`prop27_dvd_and_gcd_ne_one`). -/
theorem prop_2_7 {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ b : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (_hm : h.natDegree ≤ m) (hb : b ∈ latLPoly p k h m)
    (h28 : polyNormSq f ^ m * polyNormSq b ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) :
    h₀ ∣ b ∧ gcd f b ≠ 1 :=
  prop27_dvd_and_gcd_ne_one H h0 hb h28

/-- **Proposition (2.7)** [LLL82] with LLL82's real condition (2.8) `p^{kl} > |f|^m · |b|^n`:
then `h₀ ∣ b` and `gcd(f, b) ≠ 1`. -/
theorem prop_2_7_real {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ b : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (hb : b ∈ latLPoly p k h m)
    (h28 : √(polyNormSq f : ℝ) ^ m * √(polyNormSq b : ℝ) ^ f.natDegree <
      (p : ℝ) ^ (k * h.natDegree)) :
    h₀ ∣ b ∧ gcd f b ≠ 1 :=
  prop_2_7 H h0 hm hb
    ((cond_2_8_iff p k h.natDegree m f.natDegree (polyNormSq f) (polyNormSq b)).1 h28)

end ShortestVectorLIP.Factoring
