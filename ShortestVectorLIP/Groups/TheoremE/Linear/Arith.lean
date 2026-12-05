import ShortestVectorLIP.Groups.TheoremE.Interfaces

/-!
# Theorem E: the arithmetic facts (A1) and (A2) (M10, work package D)

The two numerical inequalities of `docs/notes/M10-study.md`, §5.2, stated in
`Groups/TheoremE/Interfaces.lean` as `ArithA1` and `ArithA2`: for every prime `q` and `m ≥ 1`,

* **(A1)** `q^m |GL_m(q)| ≤ 60^{q^m − 1}` (`arithA1_holds`), used in the primitive affine case of
  statement (B);
* **(A2)** `|GL_{2m}(q)| ≤ 60^{q^m − 1}` (`arithA2_holds`), used in the primitive case with
  `F(G) > Z(G)` of statement (A).

The study checked both numerically in a finite range; here they are proved for all `q` and `m`.

## Proof

Both follow from `q^{4m²} ≤ 60^{q^m − 1}` (`pow_four_mul_sq_le_sixty_pow`), since
`|GL_k(q)| ≤ q^{k²}` (an invertible matrix is determined by its `k²` entries,
`natCard_GL_zmod_le_pow`) and `q^m q^{m²} ≤ q^{4m²}`. That inequality reduces to the case `q = 2`:

* `q ≤ 2^{q−1}`, so `q^{4m²} ≤ (2^{4m²})^{q−1}`;
* `2^{4m²} ≤ 60^{2^m − 1}` (`two_pow_four_mul_sq_le_sixty_pow`; `16 ≤ 60` for `m = 1`,
  `65536 ≤ 216000` for `m = 2`, and induction on `m ≥ 2` with `2^{8m+4} ≤ 32^{2^m}`);
* `(2^m − 1)(q − 1) ≤ q^m − 1` (`two_pow_sub_one_mul_sub_one_le`: the geometric sums
  `∑_{i<m} 2^i ≤ ∑_{i<m} q^i`).

The bound `q^{4m²}` is crude but enough, as `60` leaves room: the tightest instance of the chain
is `q = 2`, `m = 2` (`2^{16} = 65536 ≤ 60^3 = 216000`).

## References

* `docs/notes/M10-study.md`, §5.2 (the statements (A1), (A2)) and §8 (the numerical check).
-/

open Matrix

namespace ShortestVectorLIP.TheoremE

/-- `|GL_k(ℤ/q)| ≤ q^{k²}`: an invertible matrix is determined by its entries. -/
theorem natCard_GL_zmod_le_pow (k q : ℕ) [NeZero q] :
    Nat.card (GL (Fin k) (ZMod q)) ≤ q ^ (k * k) := by
  have hinj : Function.Injective
      (fun g : GL (Fin k) (ZMod q) => (g : Matrix (Fin k) (Fin k) (ZMod q))) :=
    fun a b h => Units.ext h
  calc Nat.card (GL (Fin k) (ZMod q))
      ≤ Nat.card (Matrix (Fin k) (Fin k) (ZMod q)) := Nat.card_le_card_of_injective _ hinj
    _ = q ^ (k * k) := by rw [Matrix.card_matrix, Nat.card_zmod, Nat.card_fin]

/-- `q ≤ 2^{q−1}` for `q ≥ 1`. -/
theorem le_two_pow_sub_one_of_one_le {q : ℕ} (hq : 1 ≤ q) : q ≤ 2 ^ (q - 1) := by
  have := (q - 1).lt_two_pow_self
  omega

/-- `(2^m − 1)(q − 1) + 1 ≤ q^m` for `q ≥ 2`: the geometric sum `∑_{i<m} q^i` is at least
`∑_{i<m} 2^i`. -/
theorem two_pow_sub_one_mul_sub_one_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (2 ^ m - 1) * (q - 1) + 1 ≤ q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ m = a + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have h2 : 2 ^ (m + 1) - 1 = 2 * a + 1 := by rw [pow_succ, ha]; omega
    rw [ha, show a + 1 - 1 = a by omega, show p + 2 - 1 = p + 1 by omega] at ih
    rw [h2, show p + 2 - 1 = p + 1 by omega, pow_succ]
    nlinarith [Nat.mul_le_mul_right (p + 2) ih, Nat.zero_le (a * (p + 1) * p)]

/-- `8m + 4 ≤ 5 · 2^m` for `m ≥ 2`. -/
theorem eight_mul_add_four_le_five_mul_two_pow {m : ℕ} (hm : 2 ≤ m) : 8 * m + 4 ≤ 5 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hm)
    rw [pow_succ]
    omega

/-- `2^{4m²} ≤ 60^{2^m − 1}` for `m ≥ 1`: the case `q = 2` of
`pow_four_mul_sq_le_sixty_pow`. -/
theorem two_pow_four_mul_sq_le_sixty_pow {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (4 * m * m) ≤ 60 ^ (2 ^ m - 1) := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    norm_num
  clear hm
  induction m, hm2 using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hexp : 8 * m + 4 ≤ 5 * 2 ^ m := eight_mul_add_four_le_five_mul_two_pow hm
    have hstep : 2 ^ (8 * m + 4) ≤ 60 ^ 2 ^ m :=
      calc 2 ^ (8 * m + 4) ≤ 2 ^ (5 * 2 ^ m) := Nat.pow_le_pow_right two_pos hexp
        _ = 32 ^ 2 ^ m := by rw [pow_mul]; norm_num
        _ ≤ 60 ^ 2 ^ m := Nat.pow_le_pow_left (by norm_num) _
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ two_pos
    calc 2 ^ (4 * (m + 1) * (m + 1)) = 2 ^ (4 * m * m) * 2 ^ (8 * m + 4) := by
          rw [← pow_add]; ring_nf
      _ ≤ 60 ^ (2 ^ m - 1) * 60 ^ 2 ^ m := Nat.mul_le_mul ih hstep
      _ = 60 ^ (2 ^ (m + 1) - 1) := by
          rw [← pow_add, pow_succ]
          congr 1
          omega

/-- **The key inequality** `q^{4m²} ≤ 60^{q^m − 1}` for `q ≥ 2` and `m ≥ 1`. With `q ≤ 2^{q−1}`,
`q^{4m²} ≤ (2^{4m²})^{q−1} ≤ 60^{(2^m − 1)(q − 1)} ≤ 60^{q^m − 1}`. -/
theorem pow_four_mul_sq_le_sixty_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    q ^ (4 * m * m) ≤ 60 ^ (q ^ m - 1) := by
  have hgeom := two_pow_sub_one_mul_sub_one_le hq m
  calc q ^ (4 * m * m) ≤ (2 ^ (q - 1)) ^ (4 * m * m) :=
        Nat.pow_le_pow_left (le_two_pow_sub_one_of_one_le (by omega)) _
    _ = (2 ^ (4 * m * m)) ^ (q - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (60 ^ (2 ^ m - 1)) ^ (q - 1) :=
        Nat.pow_le_pow_left (two_pow_four_mul_sq_le_sixty_pow hm) _
    _ = 60 ^ ((2 ^ m - 1) * (q - 1)) := by rw [← pow_mul]
    _ ≤ 60 ^ (q ^ m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **(A1)** (`docs/notes/M10-study.md`, §5.2): `q^m |GL_m(q)| ≤ 60^{q^m − 1}` for every prime
`q` and `m ≥ 1`. -/
theorem arithA1_holds : ArithA1 := by
  intro q m hq hm
  have : NeZero q := ⟨hq.ne_zero⟩
  have hmm : m ≤ m * m := Nat.le_mul_of_pos_left m (by omega)
  calc q ^ m * Nat.card (GL (Fin m) (ZMod q)) ≤ q ^ m * q ^ (m * m) :=
        Nat.mul_le_mul_left _ (natCard_GL_zmod_le_pow m q)
    _ = q ^ (m + m * m) := (pow_add _ _ _).symm
    _ ≤ q ^ (4 * m * m) := Nat.pow_le_pow_right hq.pos (by nlinarith)
    _ ≤ 60 ^ (q ^ m - 1) := pow_four_mul_sq_le_sixty_pow hq.two_le hm

/-- **(A2)** (`docs/notes/M10-study.md`, §5.2): `|GL_{2m}(q)| ≤ 60^{q^m − 1}` for every prime `q`
and `m ≥ 1`. -/
theorem arithA2_holds : ArithA2 := by
  intro q m hq hm
  have : NeZero q := ⟨hq.ne_zero⟩
  calc Nat.card (GL (Fin (2 * m)) (ZMod q)) ≤ q ^ (2 * m * (2 * m)) :=
        natCard_GL_zmod_le_pow (2 * m) q
    _ = q ^ (4 * m * m) := by ring_nf
    _ ≤ 60 ^ (q ^ m - 1) := pow_four_mul_sq_le_sixty_pow hq.two_le hm

end ShortestVectorLIP.TheoremE
