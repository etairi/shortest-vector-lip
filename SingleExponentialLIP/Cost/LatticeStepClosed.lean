import SingleExponentialLIP.Cost.PolyB.LatticeStep

/-!
# The lattice step's transition bounds in closed form (Theorem 3, Lemma 20)

`Cost/LatticeStepBounds.lean` bounds every executed transition of the lattice step of Algorithm 1.1
of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (Lemma 3,
Theorem 2) by `latticeStepBound cV cH n n' r H PB + 40` (`lipCode_startTime_lattice_le`,
`lipCode_resumeTime_inl_le`), an explicit composition of the library's cost functions at the uniform
height `H = latticeStepHt c n n' b₀` of Lemma 20, linear in the point filter's bound `PB`. This file
puts it in closed form, with the growth classes of `Cost/PolyB.lean` and the compositional lemma
`latticeStepBound_polyB` (`Cost/PolyB/LatticeStep.lean`), on the domain `(n, n', r, H, PB)` with the
size `2^{n + n' + r} (H + 1) (PB + 1)` (`closedSize`), in which the dimensions and the rank are
logarithmic and `H`, `PB` polynomial.

## Main results

* **`latticeStepBound_closedForm`**: for all code constants `cV`, `cH` there are `A`, `e` with
  `latticeStepBound cV cH n n' r H PB ≤ A (2^{n + n'} (H + 1) (PB + 1))^e` whenever `r ≤ n + n'`;
  `latticeStepBound_closedForm_add`: `≤ A (2^{n + n'} (H + 1))^e + n PB` (the bound is linear in
  `PB`, `latticeStepBound_eq_add`). The constants are named `latticeStepConst cV cH`,
  `latticeStepExp cV cH` (`latticeStepBound_le_closedForm`, `latticeStepBound_le_closedForm_add`).
* **At the height of Lemma 20**, `H = latticeStepHt c n n' b₀` (`latticeStepHt_add_one_le`:
  `H + 1 ≤ 2^{2030 (n + n' + c + 1)} (b₀ + 1)`), with `E = latticeTransExp cV cH`:
  `latticeStepBound_add_forty_le`:
  `latticeStepBound cV cH n n' r H PB + 40 ≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E (PB + 1)^E`, and
  `latticeStepBound_add_forty_le_add`: `≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E + n PB`.
* **The lattice transitions of `lipCode`**: `lipCode_startTime_lattice_le_closedForm` and
  `lipCode_resumeTime_inl_le_closedForm` (ranks `ρ ≤ n + n'`), in both forms (`…_add`): every
  executed lattice transition costs at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E (PB + 1)^E`
  instructions (`c` the constant of the shrunk-subspace code, `E = latticeTransExp CV.c CH.c`), and
  at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E + n PB`. The additive form composes with a later bound
  on the point filter's time `PB`.

## Notes

* The constants `A`, `e` come from the existential statements of `Cost/PolyB.lean` (they are not
  computed); `latticeStepConst`, `latticeStepExp` and `latticeTransExp` choose them. They depend on
  the code constants only.
* No cost function in the closure of `latticeStepBound` grows faster than the paper allows: the
  growth analysis (`Cost/PolyB/*.lean`) finds factorials and exponentials of polynomial size only in
  magnitude bounds (Bareiss' and the Hermite normal form's entry bounds `stageEntryBound`,
  `HNFW.elimBound`, `HNFW.stageBound`, `SpanBasisW.zBound`), which enter time bounds only through
  `Nat.log`; the exponentials `2^r`, `4^{n + 1}` and `2^{c r}` in time bounds have logarithmic
  exponents (ranks and dimensions), hence are polynomial in `2^{n + n'}`.
-/

namespace SingleExponentialLIP.WordRAM.LatticeStepBounds

open Algorithm

/-! ### The domain of the closed form -/

/-- The size of the closed form on `(n, n', r, H, PB)`: `2^{n + n' + r} (H + 1) (PB + 1)`. The
dimensions `n`, `n'` and the rank `r` are logarithmic in it, the height `H` and the point filter's
bound `PB` polynomial. -/
def closedSize (a : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1)

/-- `2^k ≤ closedSize a` for `k ≤ n + n' + r`. -/
theorem two_pow_le_closedSize (a : ℕ × ℕ × ℕ × ℕ × ℕ) {k : ℕ}
    (hk : k ≤ a.1 + a.2.1 + a.2.2.1) : 2 ^ k ≤ closedSize a := by
  unfold closedSize
  calc 2 ^ k ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The dimension `n` is logarithmic in `closedSize`. -/
theorem logB_closedSize_fst : LogB closedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_closedSize a (by omega)

/-- The dimension `n'` is logarithmic in `closedSize`. -/
theorem logB_closedSize_snd : LogB closedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_closedSize a (by omega)

/-- The rank `r` is logarithmic in `closedSize`. -/
theorem logB_closedSize_rank : LogB closedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_closedSize a (by omega)

/-- The height `H` is polynomial in `closedSize`. -/
theorem polyB_closedSize_height : PolyB closedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.2.1) := by
  refine PolyB.of_le_size fun a => ?_
  unfold closedSize
  have h1 : 1 ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) := Nat.one_le_two_pow
  calc a.2.2.2.1 ≤ a.2.2.2.1 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) := Nat.le_mul_of_pos_left _ h1
    _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The point filter's bound `PB` is polynomial in `closedSize`. -/
theorem polyB_closedSize_pb : PolyB closedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.2.2) := by
  refine PolyB.of_le_size fun a => ?_
  unfold closedSize
  have h1 : 1 ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
  calc a.2.2.2.2 ≤ a.2.2.2.2 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_left _ h1

/-- **`latticeStepBound` is polynomial in `closedSize`**, for all code constants. -/
theorem latticeStepBound_polyB_closedSize (cV cH : ℕ) :
    PolyB closedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ =>
      latticeStepBound cV cH a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  latticeStepBound_polyB cV cH logB_closedSize_fst logB_closedSize_snd.polyB logB_closedSize_rank
    polyB_closedSize_height polyB_closedSize_pb

/-- `closedSize (n, n', r, H, PB) + 1 ≤ 2 (2^{n + n'} (H + 1) (PB + 1))²` for `r ≤ n + n'`. -/
theorem closedSize_add_one_le {n n' r H PB : ℕ} (hr : r ≤ n + n') :
    closedSize (n, n', r, H, PB) + 1 ≤ 2 * (2 ^ (n + n') * (H + 1) * (PB + 1)) ^ 2 := by
  unfold closedSize
  dsimp only
  set X := 2 ^ (n + n') * (H + 1) * (PB + 1) with hX
  have hX1 : 1 ≤ X := Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)) (Nat.succ_pos _)
  have hY1 : 1 ≤ (H + 1) * (PB + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : 2 ^ (n + n' + r) ≤ (2 ^ (n + n')) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (H + 1) * (PB + 1) ≤ ((H + 1) * (PB + 1)) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ hY1
  have h4 : 2 ^ (n + n' + r) * (H + 1) * (PB + 1) ≤ X ^ 2 := by
    calc 2 ^ (n + n' + r) * (H + 1) * (PB + 1) = 2 ^ (n + n' + r) * ((H + 1) * (PB + 1)) := by
          ring
      _ ≤ (2 ^ (n + n')) ^ 2 * ((H + 1) * (PB + 1)) ^ 2 := Nat.mul_le_mul h2 h3
      _ = X ^ 2 := by rw [hX]; ring
  have h5 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX1
  omega

/-! ### The closed form -/

/-- **The closed form of the lattice step's bound**: for all code constants `cV`, `cH` there are
`A`, `e` with `latticeStepBound cV cH n n' r H PB ≤ A (2^{n + n'} (H + 1) (PB + 1))^e` for all
dimensions `n`, `n'`, ranks `r ≤ n + n'`, heights `H` and point filter bounds `PB`. -/
theorem latticeStepBound_closedForm (cV cH : ℕ) : ∃ A e : ℕ, ∀ n n' r H PB : ℕ, r ≤ n + n' →
    latticeStepBound cV cH n n' r H PB ≤ A * (2 ^ (n + n') * (H + 1) * (PB + 1)) ^ e := by
  obtain ⟨A, e, h⟩ := latticeStepBound_polyB_closedSize cV cH
  refine ⟨A * 2 ^ e, 2 * e, fun n n' r H PB hr => ?_⟩
  have h1 := h (n, n', r, H, PB)
  have h2 := closedSize_add_one_le (H := H) (PB := PB) hr
  calc latticeStepBound cV cH n n' r H PB ≤ A * (closedSize (n, n', r, H, PB) + 1) ^ e := h1
    _ ≤ A * (2 * (2 ^ (n + n') * (H + 1) * (PB + 1)) ^ 2) ^ e :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left h2 e)
    _ = A * 2 ^ e * (2 ^ (n + n') * (H + 1) * (PB + 1)) ^ (2 * e) := by
        rw [mul_pow, ← pow_mul]
        ring

/-- The constant `A` of the closed form (`latticeStepBound_closedForm`), for code constants `cV`,
`cH`. -/
noncomputable def latticeStepConst (cV cH : ℕ) : ℕ :=
  (latticeStepBound_closedForm cV cH).choose

/-- The exponent `e` of the closed form (`latticeStepBound_closedForm`), for code constants `cV`,
`cH`. -/
noncomputable def latticeStepExp (cV cH : ℕ) : ℕ :=
  (latticeStepBound_closedForm cV cH).choose_spec.choose

/-- **The closed form with named constants**: for `r ≤ n + n'`,
`latticeStepBound cV cH n n' r H PB ≤ latticeStepConst cV cH · (2^{n + n'} (H + 1) (PB + 1))^e`,
`e = latticeStepExp cV cH`. -/
theorem latticeStepBound_le_closedForm (cV cH : ℕ) {n n' r : ℕ} (H PB : ℕ) (hr : r ≤ n + n') :
    latticeStepBound cV cH n n' r H PB ≤
      latticeStepConst cV cH * (2 ^ (n + n') * (H + 1) * (PB + 1)) ^ latticeStepExp cV cH :=
  (latticeStepBound_closedForm cV cH).choose_spec.choose_spec n n' r H PB hr

/-- **The closed form, linear in `PB`**: for `r ≤ n + n'`,
`latticeStepBound cV cH n n' r H PB ≤ latticeStepConst cV cH · (2^{n + n'} (H + 1))^e + n PB`,
`e = latticeStepExp cV cH`. -/
theorem latticeStepBound_le_closedForm_add (cV cH : ℕ) {n n' r : ℕ} (H PB : ℕ)
    (hr : r ≤ n + n') :
    latticeStepBound cV cH n n' r H PB ≤
      latticeStepConst cV cH * (2 ^ (n + n') * (H + 1)) ^ latticeStepExp cV cH + n * PB := by
  rw [latticeStepBound_eq_add]
  have h := latticeStepBound_le_closedForm cV cH H 0 hr
  rw [Nat.zero_add, Nat.mul_one] at h
  exact Nat.add_le_add_right h _

/-- **The closed form, linear in `PB`, with existential constants**: for all code constants there
are `A`, `e` with `latticeStepBound cV cH n n' r H PB ≤ A (2^{n + n'} (H + 1))^e + n PB` for
`r ≤ n + n'`. -/
theorem latticeStepBound_closedForm_add (cV cH : ℕ) : ∃ A e : ℕ, ∀ n n' r H PB : ℕ, r ≤ n + n' →
    latticeStepBound cV cH n n' r H PB ≤ A * (2 ^ (n + n') * (H + 1)) ^ e + n * PB :=
  ⟨latticeStepConst cV cH, latticeStepExp cV cH, fun _ _ _ H PB hr =>
    latticeStepBound_le_closedForm_add cV cH H PB hr⟩

/-! ### At the uniform height of Lemma 20 -/

/-- The exponent of the lattice transitions in single-exponential form:
`latticeStepConst cV cH + 40 + 2031 latticeStepExp cV cH`. -/
noncomputable def latticeTransExp (cV cH : ℕ) : ℕ :=
  latticeStepConst cV cH + 40 + 2031 * latticeStepExp cV cH

/-- `A x + 40 ≤ 2^{(A + 40) m} x` for `x, m ≥ 1`. -/
theorem latticeStepClosed_mul_add_forty_le {A x m : ℕ} (hx : 1 ≤ x) (hm : 1 ≤ m) :
    A * x + 40 ≤ 2 ^ ((A + 40) * m) * x := by
  have h1 : A + 40 ≤ 2 ^ ((A + 40) * m) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hm))
  calc A * x + 40 ≤ A * x + 40 * x := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hx) _
    _ = (A + 40) * x := (add_mul A 40 x).symm
    _ ≤ 2 ^ ((A + 40) * m) * x := Nat.mul_le_mul_right x h1

/-- The arithmetic of the single-exponential form: for `m ≥ 1`, `2^N ≤ 2^m` and
`H + 1 ≤ 2^{2030 m} (b₀ + 1)`,
`A (2^N (H + 1) (PB + 1))^e + 40 ≤ 2^{(A + 40 + 2031 e) m} (b₀ + 1)^e (PB + 1)^e`. -/
theorem latticeStepClosed_arith {A e m N H b₀ PB : ℕ} (hm1 : 1 ≤ m) (hN : 2 ^ N ≤ 2 ^ m)
    (hHt : H + 1 ≤ 2 ^ (2030 * m) * (b₀ + 1)) :
    A * (2 ^ N * (H + 1) * (PB + 1)) ^ e + 40 ≤
      2 ^ ((A + 40 + 2031 * e) * m) * (b₀ + 1) ^ e * (PB + 1) ^ e := by
  have hX : 2 ^ N * (H + 1) * (PB + 1) ≤ 2 ^ (2031 * m) * (b₀ + 1) * (PB + 1) := by
    calc 2 ^ N * (H + 1) * (PB + 1) ≤ 2 ^ m * (2 ^ (2030 * m) * (b₀ + 1)) * (PB + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hHt)
      _ = 2 ^ (2031 * m) * (b₀ + 1) * (PB + 1) := by
          rw [show 2031 * m = m + 2030 * m by ring, pow_add]
          ring
  have hX1 : 1 ≤ (2 ^ N * (H + 1) * (PB + 1)) ^ e :=
    Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _))
      (Nat.succ_pos _))
  calc A * (2 ^ N * (H + 1) * (PB + 1)) ^ e + 40 ≤
        2 ^ ((A + 40) * m) * (2 ^ N * (H + 1) * (PB + 1)) ^ e :=
        latticeStepClosed_mul_add_forty_le hX1 hm1
    _ ≤ 2 ^ ((A + 40) * m) * (2 ^ (2031 * m) * (b₀ + 1) * (PB + 1)) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX e)
    _ = 2 ^ ((A + 40 + 2031 * e) * m) * (b₀ + 1) ^ e * (PB + 1) ^ e := by
        rw [mul_pow, mul_pow, ← pow_mul, show (A + 40 + 2031 * e) * m = (A + 40) * m +
          2031 * m * e by ring, pow_add]
        ring

/-- **The lattice step's bound at the height of Lemma 20, in single-exponential form**: with
`H = latticeStepHt c n n' b₀` (`H + 1 ≤ 2^{2030 (n + n' + c + 1)} (b₀ + 1)`,
`latticeStepHt_add_one_le`) and `E = latticeTransExp cV cH`, for `r ≤ n + n'`:
`latticeStepBound cV cH n n' r H PB + 40 ≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E (PB + 1)^E`. -/
theorem latticeStepBound_add_forty_le (cV cH c : ℕ) {n n' r : ℕ} (b₀ PB : ℕ) (hr : r ≤ n + n') :
    latticeStepBound cV cH n n' r (latticeStepHt c n n' b₀) PB + 40 ≤
      2 ^ (latticeTransExp cV cH * (n + n' + c + 1)) * (b₀ + 1) ^ latticeTransExp cV cH *
        (PB + 1) ^ latticeTransExp cV cH := by
  have h1 := latticeStepBound_le_closedForm cV cH (latticeStepHt c n n' b₀) PB hr
  have h3 := latticeStepClosed_arith (A := latticeStepConst cV cH) (e := latticeStepExp cV cH)
    (PB := PB) (by omega : 1 ≤ n + n' + c + 1)
    (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (n + n') ≤ 2 ^ (n + n' + c + 1))
    (latticeStepHt_add_one_le c n n' b₀)
  have heE : latticeStepExp cV cH ≤ latticeTransExp cV cH := by
    unfold latticeTransExp
    omega
  calc latticeStepBound cV cH n n' r (latticeStepHt c n n' b₀) PB + 40 ≤
        latticeStepConst cV cH * (2 ^ (n + n') * (latticeStepHt c n n' b₀ + 1) * (PB + 1)) ^
          latticeStepExp cV cH + 40 := Nat.add_le_add_right h1 40
    _ ≤ 2 ^ (latticeTransExp cV cH * (n + n' + c + 1)) * (b₀ + 1) ^ latticeStepExp cV cH *
        (PB + 1) ^ latticeStepExp cV cH := h3
    _ ≤ 2 ^ (latticeTransExp cV cH * (n + n' + c + 1)) * (b₀ + 1) ^ latticeTransExp cV cH *
        (PB + 1) ^ latticeTransExp cV cH :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) heE))
          (Nat.pow_le_pow_right (Nat.succ_pos _) heE)

/-- **The lattice step's bound at the height of Lemma 20, linear in `PB`**: with
`E = latticeTransExp cV cH`, for `r ≤ n + n'`:
`latticeStepBound cV cH n n' r (latticeStepHt c n n' b₀) PB + 40 ≤
2^{E (n + n' + c + 1)} (b₀ + 1)^E + n PB`. -/
theorem latticeStepBound_add_forty_le_add (cV cH c : ℕ) {n n' r : ℕ} (b₀ PB : ℕ)
    (hr : r ≤ n + n') :
    latticeStepBound cV cH n n' r (latticeStepHt c n n' b₀) PB + 40 ≤
      2 ^ (latticeTransExp cV cH * (n + n' + c + 1)) * (b₀ + 1) ^ latticeTransExp cV cH +
        n * PB := by
  have h := latticeStepBound_add_forty_le cV cH c b₀ 0 hr
  rw [Nat.zero_add, one_pow, Nat.mul_one] at h
  rw [latticeStepBound_eq_add]
  omega

/-! ### The lattice transitions of `lipCode` -/

variable {n n' : ℕ} {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Theorem 3, the start transitions of the lattice step in closed form**: under the hypotheses of
`lipCode_startTime_lattice_le`, every executed start transition of `lipCode` on a lattice request
costs at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E (PB + 1)^E` instructions, where `c = SO.c` is the
constant of the shrunk-subspace code and `E = latticeTransExp CV.c CH.c` depends only on the
constants of the [MV13] and [KB79] codes. -/
theorem lipCode_startTime_lattice_le_closedForm (BS : BalancedSplit) (MO : MembershipOracle)
    {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w PB : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.lattice B B')) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).startTime w (.lattice B B') ≤
      2 ^ (latticeTransExp CV.c CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ latticeTransExp CV.c CH.c *
        (PB + 1) ^ latticeTransExp CV.c CH.c :=
  (lipCode_startTime_lattice_le BS MO CV CH CS CG P S hG hG' h2 hGH hGH' w PB h).trans
    (latticeStepBound_add_forty_le CV.c CH.c SO.c b₀ PB (max_le (Nat.le_add_right n n')
      (Nat.le_add_left n' n)))

/-- **The start transitions of the lattice step in closed form, linear in `PB`**: under the
hypotheses of `lipCode_startTime_lattice_le`, at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E + n PB`
instructions (`c = SO.c`, `E = latticeTransExp CV.c CH.c`). -/
theorem lipCode_startTime_lattice_le_closedForm_add (BS : BalancedSplit) (MO : MembershipOracle)
    {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w PB : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.lattice B B')) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).startTime w (.lattice B B') ≤
      2 ^ (latticeTransExp CV.c CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ latticeTransExp CV.c CH.c +
        n * PB :=
  (lipCode_startTime_lattice_le BS MO CV CH CS CG P S hG hG' h2 hGH hGH' w PB h).trans
    (latticeStepBound_add_forty_le_add CV.c CH.c SO.c b₀ PB (max_le (Nat.le_add_right n n')
      (Nat.le_add_left n' n)))

/-- **Theorem 3, the resume transitions of the lattice step in closed form**: under the hypotheses
of `lipCode_resumeTime_inl_le` with a rank bound `n ≤ ρ ≤ n + n'` (for example `ρ = n`), every
executed resume transition of a suspended lattice step costs at most
`2^{E (n + n' + c + 1)} (b₀ + 1)^E (PB + 1)^E` instructions (`c = SO.c`,
`E = latticeTransExp CV.c CH.c`), where `PB` bounds the point filter's time on the backward pass's
arguments (`PointFilterTimeLe`). -/
theorem lipCode_resumeTime_inl_le_closedForm (BS : BalancedSplit) (MO : MembershipOracle)
    {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {ρ PB : ℕ} (hnρ : n ≤ ρ) (hρ : ρ ≤ n + n') (hPB : PointFilterTimeLe P w G G' SO.c b₀ ρ PB)
    {r'' : Req n n'} {s : LatticeCoState n n'} {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) a) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).resumeTime w (Sum.inl s) a ≤
      2 ^ (latticeTransExp CV.c CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ latticeTransExp CV.c CH.c *
        (PB + 1) ^ latticeTransExp CV.c CH.c :=
  (lipCode_resumeTime_inl_le BS MO CV CH CS CG P S hPV hPF hG hG' h2 hGH hGH' w hnρ hPB h).trans
    (latticeStepBound_add_forty_le CV.c CH.c SO.c b₀ PB hρ)

/-- **The resume transitions of the lattice step in closed form, linear in `PB`**: under the
hypotheses of `lipCode_resumeTime_inl_le` with `n ≤ ρ ≤ n + n'`, at most
`2^{E (n + n' + c + 1)} (b₀ + 1)^E + n PB` instructions (`c = SO.c`,
`E = latticeTransExp CV.c CH.c`). -/
theorem lipCode_resumeTime_inl_le_closedForm_add (BS : BalancedSplit) (MO : MembershipOracle)
    {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {ρ PB : ℕ} (hnρ : n ≤ ρ) (hρ : ρ ≤ n + n') (hPB : PointFilterTimeLe P w G G' SO.c b₀ ρ PB)
    {r'' : Req n n'} {s : LatticeCoState n n'} {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) a) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).resumeTime w (Sum.inl s) a ≤
      2 ^ (latticeTransExp CV.c CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ latticeTransExp CV.c CH.c +
        n * PB :=
  (lipCode_resumeTime_inl_le BS MO CV CH CS CG P S hPV hPF hG hG' h2 hGH hGH' w hnρ hPB h).trans
    (latticeStepBound_add_forty_le_add CV.c CH.c SO.c b₀ PB hρ)

end SingleExponentialLIP.WordRAM.LatticeStepBounds
