import SingleExponentialLIP.Cost.PointFilterClosedTailFinal
import SingleExponentialLIP.Cost.Step5Bounds

/-!
# The point filter of the final theorem in Step 5

Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, Lemma 5 and Eq. (17)) calls the point filter in
two ways, which `Step5Bounds.Step5PointFilterTimeLe` (`Cost/Step5Bounds.lean`) bounds by a
hypothesis `PB`:

* the gluing steps: the external product `extProd C₁ C₂` (metric `extGram G`, dimensions `n + n`,
  `n' + n'`) of two cosets with the bounds `CosetBd d m h₀`, filtered by the cross records
  `pairRecords` of at most `A (A + 1)` and `A + 1` points;
* the cosets `C_w`: the product `C₁.prod C₂` of cosets with the bounds `CosetBd d m h₀` and
  `CosetBd dL mL hL`, filtered by the records `pivotRecordsF` of at most `A` points and `A` pivots.

With Corollary 1's bound `time_P_le` (`Cost/PointFilterClosedTailFinal.lean`), this file
discharges the hypothesis for the point filter `h.P` of the final theorem with the explicit bound
`step5PB`, single-exponential in the ranks `d`, `dL` and polynomial in all other parameters.

## Main definitions

* `step5Ht H h₀ hL b₀ = b₀ + H + h₀ + hL + 2`: the height bound of the arguments.
* `step5Sz n n' A H d m h₀ dL mL hL b₀`: `pfSize` at the dimensions `n + n`, `n' + n'`, the rank
  `2 d + dL`, the height `step5Ht`, `A (A + 1)² + 2 A` records of arity at most `2` and
  `2 m + mL` generators.
* `step5PB h n n' A H d m h₀ dL mL hL b₀ = pfConst h (2^{2 d + dL} step5Sz …)^{pfExp h}`.

## Main results

* Sizes of the arguments: `ht_extGram_le`, `htCoset_extProd_le`, `length_gens_extProd`,
  `ht_pairRecords_le`, `length_mem_pairRecords`, `length_pivotRecordsF`, `ht_pivotRecordsF_le`.
* **`step5PointFilterTimeLe_P`**: `Step5PointFilterTimeLe h.P w G G' A H d m h₀ dL mL hL
  (step5PB h n n' A H d m h₀ dL mL hL b₀)` for positive definite `G` with entries of height at most
  `b₀`, for all values of the other parameters.
* `step5PB_eq`: `step5PB = pfConst h · 2^{(2 d + dL) pfExp h} · step5Sz^{pfExp h}`, where `step5Sz`
  is linear in `n`, `n'`, `d`, `dL`, `H`, `m`, `h₀`, `mL`, `hL`, `b₀` and cubic in `A`.
* `step5PB_le_of_rank_le`: for `d, dL ≤ n`, the bound with `2^{3 n}` and the ranks replaced by `n`.
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm Step5Bounds

variable {n n' : ℕ}

/-! ### The arguments of the point filter in Step 5 -/

section Args

/-- The entries of the external metric `diag(G, G)` have height at most `max b 2`. -/
theorem ht_extGram_le {G : Matrix (Fin n) (Fin n) ℚ} {b : ℕ} (hG : ∀ i j, ht (G i j) ≤ b)
    (i j : Fin (n + n)) : ht (extGram G i j) ≤ max b 2 := by
  rw [GlueW.extGram_val]
  split_ifs
  · exact (hG _ _).trans (le_max_left _ _)
  · rw [ht_zero]
    exact le_max_right _ _
  · rw [ht_zero]
    exact le_max_right _ _
  · exact (hG _ _).trans (le_max_left _ _)

/-- The coset with source and images embedded as first summands has the heights of `C` (and `2`,
for the zero half). -/
theorem htCoset_extL_le {C : CosetF n n'} {h : ℕ} (hC : htCoset C ≤ h) (h2 : 2 ≤ h) :
    htCoset C.extL ≤ h := by
  obtain ⟨hs, hr, hg⟩ := htCoset_le_iff.1 hC
  refine htCoset_le_iff.2 ⟨fun i k => ?_, fun i k => ?_, hg⟩
  · show ht (extInl (C.src i) k) ≤ h
    rw [extInl_apply]
    exact (step5_ht_append_zero_le (hs i) k).1.trans (max_le le_rfl h2)
  · show ht (extInl (C.rep i) k) ≤ h
    rw [extInl_apply]
    exact (step5_ht_append_zero_le (hr i) k).1.trans (max_le le_rfl h2)

/-- The coset with source and images embedded as second summands has the heights of `C` (and `2`,
for the zero half). -/
theorem htCoset_extR_le {C : CosetF n n'} {h : ℕ} (hC : htCoset C ≤ h) (h2 : 2 ≤ h) :
    htCoset C.extR ≤ h := by
  obtain ⟨hs, hr, hg⟩ := htCoset_le_iff.1 hC
  refine htCoset_le_iff.2 ⟨fun i k => ?_, fun i k => ?_, hg⟩
  · show ht (extInr (C.src i) k) ≤ h
    rw [extInr_apply]
    exact (step5_ht_append_zero_le (hs i) k).2.trans (max_le le_rfl h2)
  · show ht (extInr (C.rep i) k) ≤ h
    rw [extInr_apply]
    exact (step5_ht_append_zero_le (hr i) k).2.trans (max_le le_rfl h2)

/-- **The heights of the external product** are at most `h ≥ 2` when those of both factors are. -/
theorem htCoset_extProd_le {C₁ C₂ : CosetF n n'} {h : ℕ} (h₁ : htCoset C₁ ≤ h)
    (h₂ : htCoset C₂ ≤ h) (h2 : 2 ≤ h) : htCoset (extProd C₁ C₂) ≤ h :=
  LatticeStepBounds.htCoset_prod_le (htCoset_extL_le h₁ h2) (htCoset_extR_le h₂ h2) h2

/-- The generators of an orthogonal product: those of the two factors. -/
theorem length_gens_prod (C₁ C₂ : CosetF n n') :
    (C₁.prod C₂).gens.length = C₁.gens.length + C₂.gens.length := by
  simp [CosetF.prod]

/-- The generators of the external product: those of the two factors. -/
theorem length_gens_extProd (C₁ C₂ : CosetF n n') :
    (extProd C₁ C₂).gens.length = C₁.gens.length + C₂.gens.length :=
  length_gens_prod C₁.extL C₂.extR

/-- The vectors of the cross records have entries of height at most `max H 2`. -/
theorem ht_pairRecords_le {G : Matrix (Fin n) (Fin n) ℚ} {vals : List ℚ} {P₁ P₂ : List (Vec n)}
    {H : ℕ} (h₁ : ∀ x ∈ P₁, ∀ j, ht (x j) ≤ H) (h₂ : ∀ x ∈ P₂, ∀ j, ht (x j) ≤ H) :
    ∀ r ∈ pairRecords G vals P₁ P₂, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ max H 2 := by
  intro r hr v hv i
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_pairRecords.1 hr
  rw [List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl
  · rw [extInl_apply]
    exact (step5_ht_append_zero_le (h₁ x hx) i).1
  · rw [extInr_apply]
    exact (step5_ht_append_zero_le (h₂ y hy) i).2

/-- The cross records have two vectors. -/
theorem length_mem_pairRecords {G : Matrix (Fin n) (Fin n) ℚ} {vals : List ℚ}
    {P₁ P₂ : List (Vec n)} : ∀ r ∈ pairRecords G vals P₁ P₂, r.2.length ≤ 2 := by
  intro r hr
  obtain ⟨x, -, y, -, rfl⟩ := mem_pairRecords.1 hr
  simp

/-- The records `pivotRecordsF L zs`: `|L| + |zs|` records. -/
theorem length_pivotRecordsF (L zs : List (Vec n)) :
    (pivotRecordsF L zs).length = L.length + zs.length := by
  rw [pivotRecordsF, List.length_append, singletonRecords, List.length_map,
    Step5TuplesW.length_markRecordsF]

/-- The records `pivotRecordsF L zs` are singletons of points of `L` or of `zs`. -/
theorem mem_pivotRecordsF_vec {L zs : List (Vec n)} {r : Record n}
    (hr : r ∈ pivotRecordsF L zs) : ∃ x, (x ∈ L ∨ x ∈ zs) ∧ r.2 = [x] := by
  unfold pivotRecordsF at hr
  rcases List.mem_append.1 hr with hr | hr
  · unfold singletonRecords at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact ⟨x, Or.inl hx, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_markRecordsF.1 hr
    exact ⟨zs[i], Or.inr (List.getElem_mem hi), rfl⟩

/-- The vectors of the records `pivotRecordsF L zs` have entries of height at most `H`. -/
theorem ht_pivotRecordsF_le {L zs : List (Vec n)} {H : ℕ} (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H)
    (hz : ∀ x ∈ zs, ∀ j, ht (x j) ≤ H) :
    ∀ r ∈ pivotRecordsF L zs, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H := by
  intro r hr v hv i
  obtain ⟨x, hx, he⟩ := mem_pivotRecordsF_vec hr
  rw [he, List.mem_singleton] at hv
  subst hv
  rcases hx with hx | hx
  · exact hL _ hx i
  · exact hz _ hx i

/-- The records `pivotRecordsF L zs` have one vector. -/
theorem length_mem_pivotRecordsF_le {L zs : List (Vec n)} :
    ∀ r ∈ pivotRecordsF L zs, r.2.length ≤ 2 := by
  intro r hr
  obtain ⟨x, -, he⟩ := mem_pivotRecordsF_vec hr
  rw [he]
  simp

end Args

/-! ### The bound -/

section Bound

/-- The height bound of the point filter's arguments in Step 5: the entries of `G` (`b₀`), the
points (`H`), the two coset families (`h₀`, `hL`), and `2` (the zero entries of the external
sum). -/
def step5Ht (H h₀ hL b₀ : ℕ) : ℕ := b₀ + H + h₀ + hL + 2

/-- The size of the point filter's arguments in Step 5: `pfSize` at the dimensions `n + n`,
`n' + n'`, the rank `2 d + dL`, the height `step5Ht`, `A (A + 1)² + 2 A` records of arity at most
`2` and `2 m + mL` generators. -/
def step5Sz (n n' A H d m h₀ dL mL hL b₀ : ℕ) : ℕ :=
  pfSize (n + n) (n' + n') (2 * d + dL) (step5Ht H h₀ hL b₀) (A * (A + 1) * (A + 1) + 2 * A) 2
    (2 * m + mL)

/-- **The point filter's bound `PB` in Step 5**: Corollary 1's bound `time_P_le` at the rank
`2 d + dL` and the size `step5Sz`. -/
noncomputable def step5PB (h : CitedResults) (n n' A H d m h₀ dL mL hL b₀ : ℕ) : ℕ :=
  pfConst h * (2 ^ (2 * d + dL) * step5Sz n n' A H d m h₀ dL mL hL b₀) ^ pfExp h

/-- **`Step5PointFilterTimeLe` for the point filter of the final theorem** with the explicit bound
`step5PB`: for positive definite `G` with entries of height at most `b₀`, and all values of the
parameters `A`, `H`, `d`, `m`, `h₀`, `dL`, `mL`, `hL`, the point filter `h.P` costs at most
`step5PB h n n' A H d m h₀ dL mL hL b₀` on the gluing steps and on the cosets `C_w` of Step 5. -/
theorem step5PointFilterTimeLe_P (h : CitedResults) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    (G' : Matrix (Fin n') (Fin n') ℚ) (hG : G.PosDef) {b₀ : ℕ} (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (A H d m h₀ dL mL hL : ℕ) :
    Step5PointFilterTimeLe h.P w G G' A H d m h₀ dL mL hL
      (step5PB h n n' A H d m h₀ dL mL hL b₀) := by
  have hS2 : 2 ≤ step5Ht H h₀ hL b₀ := by unfold step5Ht; omega
  have hSb : b₀ ≤ step5Ht H h₀ hL b₀ := by unfold step5Ht; omega
  have hSH : H ≤ step5Ht H h₀ hL b₀ := by unfold step5Ht; omega
  have hSh : h₀ ≤ step5Ht H h₀ hL b₀ := by unfold step5Ht; omega
  have hShL : hL ≤ step5Ht H h₀ hL b₀ := by unfold step5Ht; omega
  refine ⟨fun C₁ C₂ P₁ P₂ P₁' P₂' hC₁ hC₂ hl₁ hl₂ hl₁' hl₂' hH₁ hH₂ hH₁' hH₂' => ?_,
    fun C₁ C₂ L zs L' ws hC₁ hC₂ hlL hlz hlL' hlw hHL hHz hHL' hHw => ?_⟩
  · -- the gluing steps
    have hP := time_P_le h w (extGram G') (G := extGram G) (C := extProd C₁ C₂)
      (X := pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (Y := pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')
      (H := step5Ht H h₀ hL b₀) (R := A * (A + 1) * (A + 1) + 2 * A) (K := 2)
      (k := 2 * m + mL) (GlueW.posDef_extGram hG)
      (fun i j => (ht_extGram_le hGH i j).trans (max_le hSb hS2))
      (htCoset_extProd_le (hC₁.ht_le.trans hSh) (hC₂.ht_le.trans hSh) hS2)
      (fun r hr v hv i => (ht_pairRecords_le hH₁ hH₂ r hr v hv i).trans (max_le hSH hS2))
      (fun r hr v hv i => (ht_pairRecords_le hH₁' hH₂' r hr v hv i).trans (max_le hSH hS2))
      (by rw [length_pairRecords]; exact (Nat.mul_le_mul hl₁ hl₂).trans (Nat.le_add_right _ _))
      (by rw [length_pairRecords]; exact (Nat.mul_le_mul hl₁' hl₂').trans (Nat.le_add_right _ _))
      length_mem_pairRecords length_mem_pairRecords
      (by
        rw [length_gens_extProd]
        have := hC₁.gens_le
        have := hC₂.gens_le
        omega)
    refine hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hd : (extProd C₁ C₂).d ≤ 2 * d + dL := by
      show C₁.d + C₂.d ≤ 2 * d + dL
      have := hC₁.d_le
      have := hC₂.d_le
      omega
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd) ?_
    unfold step5Sz pfSize
    omega
  · -- the cosets `C_w`
    have hP := time_P_le h w G' (G := G) (C := C₁.prod C₂) (X := pivotRecordsF L zs)
      (Y := pivotRecordsF L' ws) (H := step5Ht H h₀ hL b₀)
      (R := A * (A + 1) * (A + 1) + 2 * A) (K := 2) (k := 2 * m + mL) hG
      (fun i j => (hGH i j).trans hSb)
      (LatticeStepBounds.htCoset_prod_le (hC₁.ht_le.trans hSh) (hC₂.ht_le.trans hShL) hS2)
      (ht_pivotRecordsF_le (fun x hx j => (hHL x hx j).trans hSH)
        (fun x hx j => (hHz x hx j).trans hSH))
      (ht_pivotRecordsF_le (fun x hx j => (hHL' x hx j).trans hSH)
        (fun x hx j => (hHw x hx j).trans hSH))
      (by rw [length_pivotRecordsF]; omega) (by rw [length_pivotRecordsF]; omega)
      length_mem_pivotRecordsF_le length_mem_pivotRecordsF_le
      (by
        rw [length_gens_prod]
        have := hC₁.gens_le
        have := hC₂.gens_le
        omega)
    refine hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hd : (C₁.prod C₂).d ≤ 2 * d + dL := by
      show C₁.d + C₂.d ≤ 2 * d + dL
      have := hC₁.d_le
      have := hC₂.d_le
      omega
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd) ?_
    unfold step5Sz pfSize
    omega

/-- **The form of `step5PB`**: `pfConst h · 2^{(2 d + dL) pfExp h} · step5Sz^{pfExp h}`, where
`step5Sz` is linear in `n`, `n'`, `d`, `dL`, `H`, `m`, `h₀`, `mL`, `hL`, `b₀` and cubic in `A`
(single-exponential in the ranks, polynomial in the other parameters). -/
theorem step5PB_eq (h : CitedResults) (n n' A H d m h₀ dL mL hL b₀ : ℕ) :
    step5PB h n n' A H d m h₀ dL mL hL b₀ =
      pfConst h * 2 ^ ((2 * d + dL) * pfExp h) *
        step5Sz n n' A H d m h₀ dL mL hL b₀ ^ pfExp h := by
  rw [step5PB, mul_pow, ← pow_mul, Nat.mul_assoc]

/-- **`step5PB` at ranks at most `n`**: for `d, dL ≤ n`, the bound with `2^{3 n}` and the ranks
`d`, `dL` replaced by `n` in the size. -/
theorem step5PB_le_of_rank_le (h : CitedResults) {n n' A H d m h₀ dL mL hL b₀ : ℕ} (hd : d ≤ n)
    (hdL : dL ≤ n) :
    step5PB h n n' A H d m h₀ dL mL hL b₀ ≤
      pfConst h * (2 ^ (3 * n) * step5Sz n n' A H n m h₀ n mL hL b₀) ^ pfExp h := by
  unfold step5PB
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by norm_num) (by omega)) ?_) _)
  unfold step5Sz pfSize
  omega

end Bound

end SingleExponentialLIP.WordRAM.PointFilterClosed
