import ShortestVectorLIP.Final
import ShortestVectorLIP.WordRAM.Groups.PointFilter5

/-!
# The point filter's time bound: a lower bound exponential in the heights

The cost analysis of Corollary 1 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (`2^{O(d)} poly(b)` time) needs a closed form for the instruction
bound of the point filter's word-RAM code. This file shows that for the bound
`(oldP h).time = PointFilterW.ttime h.MC h.CLC (lemma10Code h.lemma10Codes)` of the first code
`oldP h = pointFilterCodeOfCodes …` **no closed form polynomial in the heights exists**, and
locates the cause. The final theorem (`Final.lean`) therefore uses the repaired code
`pointFilterCodeFixed` (`WordRAM/Groups/PointFilter5.lean`): the same program with a repaired time
bound.

## The cause

The contract bound of Lemma 10's word-RAM code, `Lemma10W.ctime K Q S`
(`WordRAM/Groups/Lemma10Exec.lean`), evaluates the costs at the digit bound
`isoL d (qBits Q)`, where `qBits Q = ∑ᵢⱼ (|num (Q i j)| + den (Q i j))` is a sum of the
*magnitudes* of the entries of `Q`, not of their bit lengths. `isoL d b` is linear in `b`
(`VecTransporterW.isoL`), and the cost of the permutation images of the generators
(`PermOf3ListW.time`, `d² (8 L + 18)` per generator) is linear in the digit bound `L`. Hence
`ctime K Q S ≥ 8 |S| d² qBits Q` (`lemma10_ctime_ge`), which is exponential in the heights of `Q`.
The point filter calls Lemma 10 on `Q = C.gram G` (stage D, `tailCost`), and `ttime` charges
`tailCost` whenever the coordinate records exist, for instance for empty record lists
(`ctime_le_ttime`).

## Main results

* `lemma10_ctime_ge`: `|S| · (d · d · (8 · qBits Q)) ≤ Lemma10W.ctime K Q S`.
* `ctime_le_ttime`: `Lemma10W.ctime K (C.gram G) C.gens ≤
  ttime MC CLC (lemma10Code K) w G G' C [] []`, for every coset `C` (no hypothesis).
* The witness family: `witnessG N = (N)` on `ℚ¹` and the coset `witnessC` of rank `1` with
  reference basis and representative image `e₁` and the generator list `[1]`. For `N > 0` it is a
  **valid** coset (`witnessC_valid`: `CosetF.Valid`), its Gram matrix is positive definite and it
  passes the guard (`posDef_witnessG`, `posDef_gram_witness`, `pfGuard_witness`): it lies in the
  domain of `PointFilter.spec`. All heights of the data are at most `k + 2` for `N ≤ 2^k`
  (`ht_witnessG_le`, `htCoset_witnessC_le`).
* **`eight_mul_le_time_witness`**:
  `8 (N + 1) ≤ (oldP h).time w (witnessG N) (witnessG N) witnessC [] []` for every
  `h : CitedResults`.
* **`not_exists_time_le_poly_ht`**: there are no `A`, `e` with
  `(oldP h).time w (witnessG N) (witnessG N) witnessC [] [] ≤ A (ht N + 1)^e` for all `N > 0`. On this
  family every size parameter of the requested closed form is constant (`n = n' = C.d = 1`, one
  generator, `htCoset witnessC ≤ 2`, no records) except the height of `G`, `G'`, which is `ht N`;
  so **no bound `A (2^{C.d} S)^e` with a size measure `S` polynomial in the heights holds**.
* **`pointFilterTimeLe_witness_ge`** and **`not_pointFilterTimeLe_closedForm`**: the hypothesis
  `LatticeStepBounds.PointFilterTimeLe (oldP h) w G G' c b₀ r PB` of the lattice step's bounds forces
  `PB ≥ 8 (N + 1)` on the witness family, and for every exponent `E` there are `b₀ ≥ 2` and a
  positive definite `G = (N)` with entries of height at most `b₀` for which it fails with
  `PB = 2^{E (n + n' + c + 1)} (b₀ + 1)^E` (`n = n' = 1`). So the lattice transitions cannot be
  bounded by `2^{E (n + n' + c + 1)} (b₀ + 1)^E` through `PointFilterTimeLe` with the present
  time function.

## The repairs (in `WordRAM/Groups/PointFilter5.lean`)

1. **Bits instead of magnitudes.** Bounding the entries of `Q` by `2^{matBits Q}`
   (`PointFilterW.Heights.matBits`, the largest `ratBits` of an entry) instead of `2^{qBits Q}`
   keeps Lemma 10's contract: `lemma10CodeBits K` is the code `lemma10Code K` (same program,
   registers and roles) with the time `ctimeBits K Q S` (`ctime` at `matBits Q`; the contract is
   `exec_citedRun_bits`), and `pointFilterCodeOfCodesBits` is `pointFilterCodeOfCodes` with this
   Lemma 10 code: **the same program** (`pointFilterCodeOfCodesBits_code`, `rfl`). The repair is
   the change `qBits ↦ matBits` in `Lemma10W.ctime` (or in `lemma10Code`).
2. **Charging the point filter under validity only when the guard holds.** `ttime` adds `vtime`
   (hence Lemma 10's bound and the transversal loop at the generators of `C`) also when the guard
   fails, where the program only writes `none`; on such cosets the generators need not be
   isometries of a positive definite form and Lemma 10's output sizes are not bounded by
   `lemma10F_spec`. `PointFilterW.ttimeG` charges `vtime` only under `pfGuard G C`
   (`ttimeG_le_ttime`, `ttimeG_of_not_guard`); `PointFilterW.texecG` is `texec` within `ttimeG`
   (the same program `tprogram`), and `PointFilterW.pointFilterCodeOfG` the total code with it.
3. Both repairs: **`pointFilterCodeFixed`** (`pointFilterCodeOfG` with `lemma10CodeBits K`), a total
   `ShellCoW.PointFilterCode` for the guarded point filter with the program of
   `pointFilterCodeOfCodes` (`pointFilterCodeFixed_code`, `rfl`) and the time
   `ttimeG MC CLC (lemma10CodeBits K)` (`pointFilterCodeFixed_time`). This is `h.P` in `Final.lean`.
-/

namespace ShortestVectorLIP.WordRAM.PointFilterClosed

open Algorithm PointFilterW

/-! ### Lemma 10's contract bound is at least linear in the magnitudes of `Q` -/

section Lemma10Lower

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The digit bound of Lemma 10's contract is at least `qBits Q`. -/
theorem qBits_le_isoL {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) :
    Lemma10W.qBits Q ≤ Lemma10W.isoL d (Lemma10W.qBits Q) := by
  unfold Lemma10W.isoL VecTransporterW.isoL
  omega

/-- The permutation image of one generator costs at least `8 d² L` for `L`-digit entries. -/
theorem permOf3Time_ge (d L : ℕ) : d * d * (8 * L) ≤ PermOf3W.time d L := by
  have h1 : 8 * L ≤ PermOf3W.redBodyTime L + 2 := by
    unfold PermOf3W.redBodyTime PermOf3W.resTime
    omega
  have h2 := Nat.mul_le_mul_left (d * d) h1
  unfold PermOf3W.time
  omega

/-- **Lemma 10's contract bound grows with the magnitudes of `Q`**: the cost of the permutation
images of the generators in stage 2 (`PermOf3ListW`) at the digit bound `isoL d (qBits Q)` gives
`|S| · d² · 8 qBits Q ≤ ctime K Q S`, where `qBits Q` is the sum of the absolute values of the
numerators and of the denominators of the entries of `Q`. -/
theorem lemma10_ctime_ge (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) :
    S.length * (d * d * (8 * Lemma10W.qBits Q)) ≤ Lemma10W.ctime K Q S := by
  have hL := qBits_le_isoL Q
  have h1 : d * d * (8 * Lemma10W.qBits Q) ≤
      d * d * (8 * Lemma10W.isoL d (Lemma10W.qBits Q)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL)
  have h2 := permOf3Time_ge d (Lemma10W.isoL d (Lemma10W.qBits Q))
  have h3 : S.length * (d * d * (8 * Lemma10W.qBits Q)) ≤
      PermOf3ListW.time S.length d (Lemma10W.isoL d (Lemma10W.qBits Q)) := by
    unfold PermOf3ListW.time
    have := Nat.mul_le_mul_left S.length (show d * d * (8 * Lemma10W.qBits Q) ≤
      PermOf3W.time d (Lemma10W.isoL d (Lemma10W.qBits Q)) + 11 by omega)
    omega
  unfold Lemma10W.ctime Lemma10W.time Lemma10W.time2
  omega

/-- **The point filter charges Lemma 10 at `Q = C.gram G`** whenever both coordinate record sets
exist, in particular for empty record lists: `ctime K (C.gram G) C.gens ≤ ttime …` for every
coset `C` (the guard is not consulted by `ttime`). -/
theorem ctime_le_ttime (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') :
    Lemma10W.ctime K (C.gram G) C.gens ≤ ttime MC CLC (lemma10Code K) w G G' C [] [] := by
  have e : ttime MC CLC (lemma10Code K) w G G' C [] [] =
      GuardW.time G C + GuardW.alloc G C +
        (CoordRecsW.time n C.d (bX C []) 0 (Heights.tupMax ([] : List (Record n))) +
          CoordRecsW.alloc n C.d (bX C []) 0 (Heights.tupMax ([] : List (Record n))) +
          CoordRecsW.time n' C.d (bY C []) 0 (Heights.tupMax ([] : List (Record n'))) +
          CoordRecsW.alloc n' C.d (bY C []) 0 (Heights.tupMax ([] : List (Record n'))) +
          tailCost MC CLC (lemma10Code K) w G C [] [] + 50) + 30 := rfl
  have e₂ : (lemma10Code K).time w (C.gram G) C.gens = Lemma10W.ctime K (C.gram G) C.gens := rfl
  rw [e]
  unfold tailCost
  rw [e₂]
  omega

end Lemma10Lower

/-! ### The witness family -/

section Witness

/-- The Gram matrix `(N)` on `ℚ¹`. -/
def witnessG (N : ℕ) : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (N : ℚ)

/-- The coset of rank `1` with reference basis and representative image `e₁` and the generator
list `[1]`. -/
def witnessC : CosetF 1 1 where
  d := 1
  src := fun _ _ => 1
  rep := fun _ _ => 1
  gens := [1]

/-- The rank of the witness coset. -/
theorem witnessC_d : witnessC.d = 1 := rfl

/-- The generators of the witness coset. -/
theorem witnessC_gens_length : witnessC.gens.length = 1 := rfl

/-- The Gram matrix of the witness coset is `(N)`. -/
theorem gram_witness (N : ℕ) (i j : Fin witnessC.d) : witnessC.gram (witnessG N) i j = N := by
  change dotProduct (fun _ : Fin 1 => (1 : ℚ))
    (Matrix.mulVec (witnessG N) fun _ : Fin 1 => (1 : ℚ)) = N
  simp [witnessG, Matrix.mulVec, dotProduct]

/-- `qBits` of the Gram matrix of the witness coset: `N + 1`. -/
theorem qBits_gram_witness (N : ℕ) : Lemma10W.qBits (witnessC.gram (witnessG N)) = N + 1 := by
  unfold Lemma10W.qBits
  simp only [gram_witness]
  change ∑ _i : Fin 1, ∑ _j : Fin 1, (((N : ℚ)).num.natAbs + ((N : ℚ)).den) = N + 1
  simp

/-- `(N)` is positive definite for `N > 0`. -/
theorem posDef_witnessG {N : ℕ} (hN : 0 < N) : (witnessG N).PosDef := by
  have e : witnessG N = Matrix.diagonal fun _ => (N : ℚ) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [witnessG]
  rw [e]
  exact Matrix.PosDef.diagonal fun _ => by exact_mod_cast hN

/-- **The witness coset is valid** (`CosetF.Valid`): a nonzero reference vector, the representative
image with the same Gram matrix, and the generator `1`. -/
theorem witnessC_valid {N : ℕ} : witnessC.Valid (witnessG N) (witnessG N) where
  linearIndependent := by
    change LinearIndependent ℚ (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ))
    rw [linearIndependent_unique_iff]
    intro h0
    have := congrFun h0 0
    simp at this
  form_rep := fun _ _ => rfl
  isQIsometry := by
    intro g hg
    have hg1 : g = 1 := List.mem_singleton.1 hg
    subst hg1
    exact CanonTransporter.isQIsometry_one' _

/-- The Gram matrix of the witness coset is positive definite for `N > 0`. -/
theorem posDef_gram_witness {N : ℕ} (hN : 0 < N) : (witnessC.gram (witnessG N)).PosDef :=
  posDef_gram_of_posDef (posDef_witnessG hN) (witnessC_valid (N := N)).linearIndependent

/-- The witness coset passes the guard of the point filter. -/
theorem pfGuard_witness {N : ℕ} : pfGuard (witnessG N) witnessC :=
  pfGuard_of_valid witnessC_valid

/-- The entries of `witnessG N` have height at most `k + 2` for `N ≤ 2^k`. -/
theorem ht_witnessG_le {N k : ℕ} (hN : N ≤ 2 ^ k) (i j : Fin 1) : ht (witnessG N i j) ≤ k + 2 := by
  have e : witnessG N i j = ((N : ℕ) : ℚ) := rfl
  rw [e]
  exact ht_natCast_le_of_le hN

/-- The height of `1` is `2`. -/
theorem ht_one_le : ht (1 : ℚ) ≤ 2 := by
  have h := ht_natCast_le_of_le (d := 1) (e := 0) (by norm_num)
  simpa using h

/-- The entries of the witness coset have height at most `2`. -/
theorem htCoset_witnessC_le : htCoset witnessC ≤ 2 := by
  rw [htCoset_le_iff]
  refine ⟨fun _ _ => ht_one_le, fun _ _ => ht_one_le, ?_⟩
  intro g hg i j
  have hg1 : g = 1 := List.mem_singleton.1 hg
  subst hg1
  have hi : i.val = 0 := by
    have := i.isLt
    change i.val < 1 at this
    omega
  have hj : j.val = 0 := by
    have := j.isLt
    change j.val < 1 at this
    omega
  have hij : i = j := Fin.ext (by rw [hi, hj])
  subst hij
  simpa using ht_one_le

end Witness

/-! ### The lower bound and the refutation of a polynomial closed form -/

section Refutation

/-- **The unrepaired point filter code** of the cited results: `pointFilterCodeOfCodes` with
the membership code, the canonical labeling code and the codes of Lemma 10. It has the program of
the point filter code `h.P` of the final theorem (`pointFilterCodeFixed_code`), but the time bound
`ttime`, which this section refutes. -/
noncomputable def oldP (h : CitedResults) : ShellCoW.PointFilterCode h.PF :=
  PointFilterW.pointFilterCodeOfCodes h.halasiMaroti h.guralnickKantor h.robinson h.MC h.CLC
    h.lemma10Codes

/-- The time of the unrepaired point filter code is `ttime` of its codes. -/
theorem time_oldP_eq (h : CitedResults) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) :
    (oldP h).time w G G' C X Y = ttime h.MC h.CLC (lemma10Code h.lemma10Codes) w G G' C X Y :=
  rfl

/-- **The lower bound on the witness family**: `8 (N + 1)` instructions are charged for the valid
coset `witnessC` of `(N)` with empty record lists. -/
theorem eight_mul_le_time_witness (h : CitedResults) (w N : ℕ) :
    8 * (N + 1) ≤ (oldP h).time w (witnessG N) (witnessG N) witnessC [] [] := by
  have h1 := lemma10_ctime_ge h.lemma10Codes (witnessC.gram (witnessG N)) witnessC.gens
  rw [qBits_gram_witness] at h1
  change 1 * (1 * 1 * (8 * (N + 1))) ≤ _ at h1
  have h2 := ctime_le_ttime h.MC h.CLC h.lemma10Codes w (witnessG N) (witnessG N) witnessC
  rw [time_oldP_eq]
  omega

/-- **Exponentials beat polynomials**: for all `A`, `e` there is `k` with `A (k + 3)^e < 2^k`. -/
theorem exists_mul_pow_lt_two_pow (A e : ℕ) : ∃ k : ℕ, A * (k + 3) ^ e < 2 ^ k := by
  have hT := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / ((A : ℝ) * 4 ^ e + 1) := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hT.eventually (gt_mem_nhds hε))
  refine ⟨max K 1, ?_⟩
  set k := max K 1 with hk
  have hk1 : 1 ≤ k := le_max_right K 1
  have hkK : K ≤ k := le_max_left K 1
  have h1 := hK k hkK
  have h2p : (0 : ℝ) < 2 ^ k := by positivity
  have hD : (0 : ℝ) < (A : ℝ) * 4 ^ e + 1 := by positivity
  rw [div_lt_div_iff₀ h2p hD, one_mul] at h1
  -- `h1 : (k : ℝ)^e * (A 4^e + 1) < 2^k`
  have h3 : ((k + 3 : ℕ) : ℝ) ^ e ≤ 4 ^ e * (k : ℝ) ^ e := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    push_cast
    linarith
  have h4 : (A : ℝ) * ((k + 3 : ℕ) : ℝ) ^ e < 2 ^ k := by
    calc (A : ℝ) * ((k + 3 : ℕ) : ℝ) ^ e ≤ (A : ℝ) * (4 ^ e * (k : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (k : ℝ) ^ e * ((A : ℝ) * 4 ^ e + 1) := by
          have : (0 : ℝ) ≤ (k : ℝ) ^ e := by positivity
          nlinarith
      _ < 2 ^ k := h1
  exact_mod_cast h4

/-- **No polynomial closed form in the heights**: there are no constants `A`, `e` with
`(oldP h).time w (witnessG N) (witnessG N) witnessC [] [] ≤ A (ht N + 1)^e` for all `N > 0`. Since all
other size parameters are constant on this family (dimensions, rank and generator count `1`,
`htCoset witnessC ≤ 2`, no records), no bound `A (2^{C.d} S)^e` with a size measure `S` polynomial
in the heights, counts and dimensions holds for the time of the point filter. -/
theorem not_exists_time_le_poly_ht (h : CitedResults) (w : ℕ) :
    ¬ ∃ A e : ℕ, ∀ N : ℕ, 0 < N →
      (oldP h).time w (witnessG N) (witnessG N) witnessC [] [] ≤ A * (ht (N : ℚ) + 1) ^ e := by
  rintro ⟨A, e, hAe⟩
  obtain ⟨k, hk⟩ := exists_mul_pow_lt_two_pow A e
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 := hAe (2 ^ k) hpos
  have h2 := eight_mul_le_time_witness h w (2 ^ k)
  have h3 : ht ((2 ^ k : ℕ) : ℚ) + 1 ≤ k + 3 := by
    have := ht_natCast_le_of_le (d := 2 ^ k) (e := k) le_rfl
    omega
  have h4 : A * (ht ((2 ^ k : ℕ) : ℚ) + 1) ^ e ≤ A * (k + 3) ^ e :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left h3 e)
  omega

/-- **The hypothesis `PointFilterTimeLe` on the witness family**: it forces `PB ≥ 8 (N + 1)` (the
witness coset has rank `1 ≤ n`, one generator, entries of height `2`, and the empty lists of
relevant vectors are admissible). -/
theorem pointFilterTimeLe_witness_ge (h : CitedResults) {w c b₀ r PB N : ℕ}
    (hPB : LatticeStepBounds.PointFilterTimeLe (oldP h) w (witnessG N) (witnessG N) c b₀ r PB) :
    8 * (N + 1) ≤ PB := by
  have hht : htCoset witnessC ≤ 2 ^ 22 * ((1 + 1) * 2 ^ 1) ^ 32 * (lipCallHt c 1 1 b₀ + 1) := by
    have h1 := htCoset_witnessC_le
    have h2 : 1 ≤ 2 ^ 22 * ((1 + 1) * 2 ^ 1) ^ 32 * (lipCallHt c 1 1 b₀ + 1) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : 2 ≤ 2 ^ 22 * ((1 + 1) * 2 ^ 1) ^ 32 * (lipCallHt c 1 1 b₀ + 1) := by
      have : 2 ≤ 2 ^ 22 := by norm_num
      have h4 : 1 ≤ ((1 + 1) * 2 ^ 1) ^ 32 * (lipCallHt c 1 1 b₀ + 1) :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      calc 2 ≤ 2 ^ 22 := this
        _ ≤ 2 ^ 22 * (((1 + 1) * 2 ^ 1) ^ 32 * (lipCallHt c 1 1 b₀ + 1)) :=
          Nat.le_mul_of_pos_right _ h4
        _ = _ := by ring
    omega
  have hP := hPB witnessC [] [] le_rfl
    (by show 1 ≤ 4 ^ (1 + 1) + 4 * (1 * 1); norm_num) hht (by simp) (by simp) (by simp) (by simp)
  have e : singletonRecords ([] : List (Vec 1)) = [] := rfl
  rw [e] at hP
  exact (eight_mul_le_time_witness h w N).trans hP

/-- **The lattice transitions cannot be bounded through `PointFilterTimeLe` in single-exponential
form**: for every exponent `E` (and all `w`, `c`, `r`) there are `b₀ ≥ 2` and `N > 0` such that
the entries of the positive definite `G = (N)` have height at most `b₀` and
`PointFilterTimeLe (oldP h) w G G c b₀ r (2^{E (1 + 1 + c + 1)} (b₀ + 1)^E)` fails. -/
theorem not_pointFilterTimeLe_closedForm (h : CitedResults) (w c r E : ℕ) :
    ∃ b₀ N : ℕ, 2 ≤ b₀ ∧ 0 < N ∧ (witnessG N).PosDef ∧ (∀ i j, ht (witnessG N i j) ≤ b₀) ∧
      ¬ LatticeStepBounds.PointFilterTimeLe (oldP h) w (witnessG N) (witnessG N) c b₀ r
        (2 ^ (E * (1 + 1 + c + 1)) * (b₀ + 1) ^ E) := by
  obtain ⟨k, hk⟩ := exists_mul_pow_lt_two_pow (2 ^ (E * (1 + 1 + c + 1))) E
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨k + 2, 2 ^ k, by omega, hpos, posDef_witnessG hpos, ht_witnessG_le le_rfl, fun hPB => ?_⟩
  have h1 := pointFilterTimeLe_witness_ge h hPB
  have e : k + 2 + 1 = k + 3 := rfl
  rw [e] at h1
  omega

end Refutation

end ShortestVectorLIP.WordRAM.PointFilterClosed
