import ShortestVectorLIP.Groups.Degree.Special.Orbit
import ShortestVectorLIP.Groups.Degree.Special.SmallFields

/-!
# `L₃(4)`: the `3² : Q₈` certificate for covers with kernel prime to `3` (M10 data plan §5)

`R₆₀(L₃(4)) = 5`. For the covers whose kernel has odd order, cf-d1's Heisenberg bound gives `12`
(`le_finrank_typeA_of_odd_ker`, CFSG mode); if `6` divides the kernel, the center lemma gives
`6 ∣ dim W`. This file treats the remaining covers, those whose kernel has order prime to `3`
(plan §5, row `L₃(4)`, `|Z| ∈ {2, 4}`): in `PSL₃(4)` the images `ā`, `b̄` of `a = diag(1, ω, ω²)`
and of the permutation matrix `b` of `(0 1 2)` generate a `3²` (in `SL₃(4)` they commute up to
the scalar `ω`), and eight elements `t i` of `SL₃(4)` (a transversal of `3²` in `3² : Q₈ =
U₃(2)`) act on it by the eight elements of `Q₈ ≤ GL₂(3)`, which act fixed-point-freely on the
nonzero vectors (`l34Lin`, `l34_fpf`, checked by `decide`). The fixed-point-free orbit bound
(`card_le_finrank_of_fpf_of_cover`) gives `8 ≤ dim W` (`eight_le_finrank_of_l34`).

The statement is for any group `X` with a homomorphism `φ : SL₃(FF4) →* X` whose kernel is the
scalars, e.g. `SL₃(4) → PSL₃(K)` for any field `K` of order `4` (CFSG mode,
`Degree/Special/L34.lean`).

## References

* `docs/notes/M10-data-plan.md`, §5 (row `L₃(4)`); `docs/notes/M10-phase0b.md`, Table B
  (`U₃(2) = 3²:Q₈ ≤ L₃(4)`).
-/

namespace ShortestVectorLIP.Degree

open Matrix Module

/-- `a = diag(1, ω, ω²)`. -/
def l34A : Matrix (Fin 3) (Fin 3) FF4 := listMat 3 FF4.of [[1, 0, 0], [0, 2, 0], [0, 0, 3]]

/-- The permutation matrix `b` of `(0 1 2)`. -/
def l34B : Matrix (Fin 3) (Fin 3) FF4 := listMat 3 FF4.of [[0, 0, 1], [1, 0, 0], [0, 1, 0]]

/-- The transversal `t i` of `3²` in its normalizer `3² : Q₈`. -/
def l34T : Fin 8 → Matrix (Fin 3) (Fin 3) FF4 := ![
  listMat 3 FF4.of [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  listMat 3 FF4.of [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
  listMat 3 FF4.of [[3, 3, 2], [2, 1, 2], [2, 3, 3]],
  listMat 3 FF4.of [[2, 3, 2], [3, 2, 2], [3, 3, 1]],
  listMat 3 FF4.of [[1, 3, 2], [2, 2, 2], [3, 1, 2]],
  listMat 3 FF4.of [[3, 2, 2], [2, 3, 2], [3, 3, 1]],
  listMat 3 FF4.of [[3, 1, 2], [3, 3, 3], [3, 2, 1]],
  listMat 3 FF4.of [[1, 2, 2], [3, 2, 3], [3, 3, 2]]]

/-- The inverses of the `t i`. -/
def l34Ti : Fin 8 → Matrix (Fin 3) (Fin 3) FF4 := ![
  listMat 3 FF4.of [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  listMat 3 FF4.of [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
  listMat 3 FF4.of [[2, 3, 3], [2, 1, 2], [3, 3, 2]],
  listMat 3 FF4.of [[3, 2, 2], [2, 3, 2], [3, 3, 1]],
  listMat 3 FF4.of [[1, 3, 2], [2, 3, 1], [3, 3, 3]],
  listMat 3 FF4.of [[2, 3, 2], [3, 2, 2], [3, 3, 1]],
  listMat 3 FF4.of [[2, 2, 2], [1, 2, 3], [3, 2, 1]],
  listMat 3 FF4.of [[1, 2, 2], [3, 3, 2], [3, 2, 3]]]

/-- `t i⁻¹ a t i = sA i • a ^ xA i * b ^ yA i`: the scalar. -/
def l34SA : Fin 8 → ℕ := ![1, 2, 1, 1, 2, 3, 2, 2]

/-- `t i⁻¹ b t i = sB i • a ^ xB i * b ^ yB i`: the scalar. -/
def l34SB : Fin 8 → ℕ := ![1, 1, 1, 3, 3, 1, 1, 3]

/-- Exponent of `a` in `t i⁻¹ a t i`. -/
def l34XA : Fin 8 → ℕ := ![1, 2, 2, 2, 0, 1, 0, 1]

/-- Exponent of `b` in `t i⁻¹ a t i`. -/
def l34YA : Fin 8 → ℕ := ![0, 0, 2, 1, 1, 2, 2, 1]

/-- Exponent of `a` in `t i⁻¹ b t i`. -/
def l34XB : Fin 8 → ℕ := ![0, 0, 2, 1, 2, 2, 1, 1]

/-- Exponent of `b` in `t i⁻¹ b t i`. -/
def l34YB : Fin 8 → ℕ := ![1, 2, 1, 1, 0, 2, 0, 2]

/-- The action of `t i` on the exponent vectors `(x, y)` of `a ^ x * b ^ y` (an element of
`Q₈ ≤ GL₂(3)`). -/
def l34Lin (i : Fin 8) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  ((l34XA i : ZMod 3) * v.1 + (l34XB i : ZMod 3) * v.2,
    (l34YA i : ZMod 3) * v.1 + (l34YB i : ZMod 3) * v.2)

theorem l34A_det : l34A.det = 1 := by decide +kernel

theorem l34B_det : l34B.det = 1 := by decide +kernel

theorem l34T_det : ∀ i, (l34T i).det = 1 := by decide +kernel

theorem l34T_mul_l34Ti : ∀ i, l34T i * l34Ti i = 1 := by decide +kernel

theorem l34A_pow_three : l34A ^ 3 = 1 := by decide +kernel

theorem l34B_pow_three : l34B ^ 3 = 1 := by decide +kernel

theorem l34A_mul_l34B : l34A * l34B = FF4.of 2 • (l34B * l34A) := by decide +kernel

theorem l34T_conj_A : ∀ i, l34Ti i * l34A * l34T i =
    FF4.of (l34SA i) • (l34A ^ l34XA i * l34B ^ l34YA i) := by decide +kernel

theorem l34T_conj_B : ∀ i, l34Ti i * l34B * l34T i =
    FF4.of (l34SB i) • (l34A ^ l34XB i * l34B ^ l34YB i) := by decide +kernel

theorem l34_not_scalar : ∀ x y : ZMod 3, (x, y) ≠ (0, 0) →
    ∀ c : FF4, l34A ^ x.val * l34B ^ y.val ≠ c • 1 := by decide +kernel

theorem l34_fpf : ∀ i j : Fin 8, i ≠ j → ∀ v : ZMod 3 × ZMod 3, l34Lin i v = l34Lin j v →
    v = 0 := by decide

theorem l34_scalar_det : ∀ n : ℕ, n < 4 → n ≠ 0 →
    (FF4.of n • (1 : Matrix (Fin 3) (Fin 3) FF4)).det = 1 := by
  decide +kernel

theorem l34Ti_det : ∀ i, (l34Ti i).det = 1 := by decide +kernel

theorem l34_three_nsmul : ∀ v : ZMod 3 × ZMod 3, (3 : ℕ) • v = 0 := by decide

theorem l34_exp_lt : ∀ i, l34XA i < 3 ∧ l34YA i < 3 ∧ l34XB i < 3 ∧ l34YB i < 3 ∧
    l34SA i < 4 ∧ l34SA i ≠ 0 ∧ l34SB i < 4 ∧ l34SB i ≠ 0 := by decide

/-- The scalar matrix `FF4.of n • 1` as an element of `SL₃(FF4)`. -/
def l34Scalar (n : ℕ) (h : (FF4.of n • (1 : Matrix (Fin 3) (Fin 3) FF4)).det = 1) :
    Matrix.SpecialLinearGroup (Fin 3) FF4 :=
  ⟨FF4.of n • 1, h⟩

/-! ## The exponent parametrization of a commuting pair -/

section Pair

variable {X : Type*} [Group X] {a b : X}

/-- `(x, y) ↦ a ^ x * b ^ y` on exponents modulo `3`. -/
def l34Pe (a b : X) (v : ZMod 3 × ZMod 3) : X := a ^ v.1.val * b ^ v.2.val

theorem l34_pow_val_add (ha : a ^ 3 = 1) (x y : ZMod 3) :
    a ^ (x + y).val = a ^ x.val * a ^ y.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ ha]

theorem l34Pe_add (hab : a * b = b * a) (ha : a ^ 3 = 1) (hb : b ^ 3 = 1)
    (v w : ZMod 3 × ZMod 3) : l34Pe a b (v + w) = l34Pe a b v * l34Pe a b w := by
  have hc : Commute a b := hab
  simp only [l34Pe, Prod.fst_add, Prod.snd_add, l34_pow_val_add ha, l34_pow_val_add hb]
  calc a ^ v.1.val * a ^ w.1.val * (b ^ v.2.val * b ^ w.2.val) =
        a ^ v.1.val * (a ^ w.1.val * b ^ v.2.val) * b ^ w.2.val := by group
    _ = a ^ v.1.val * (b ^ v.2.val * a ^ w.1.val) * b ^ w.2.val := by
        rw [(hc.pow_pow w.1.val v.2.val).eq]
    _ = a ^ v.1.val * b ^ v.2.val * (a ^ w.1.val * b ^ w.2.val) := by group

theorem l34Pe_zero : l34Pe a b 0 = 1 := by simp [l34Pe]

/-- The parametrization as a homomorphism. -/
def l34PeHom (hab : a * b = b * a) (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) :
    Multiplicative (ZMod 3 × ZMod 3) →* X where
  toFun v := l34Pe a b (Multiplicative.toAdd v)
  map_one' := l34Pe_zero
  map_mul' v w := l34Pe_add hab ha hb (Multiplicative.toAdd v) (Multiplicative.toAdd w)

theorem l34Pe_nsmul (hab : a * b = b * a) (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (n : ℕ)
    (v : ZMod 3 × ZMod 3) : l34Pe a b (n • v) = l34Pe a b v ^ n := by
  induction n with
  | zero => simp [l34Pe_zero]
  | succ n ih => rw [succ_nsmul, l34Pe_add hab ha hb, ih, pow_succ]

theorem l34Pe_natCast {x y : ℕ} (hx : x < 3) (hy : y < 3) :
    l34Pe a b ((x : ZMod 3), (y : ZMod 3)) = a ^ x * b ^ y := by
  simp only [l34Pe, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

end Pair

/-! ## The bound -/

/-- **`8 ≤ dim W` for the covers of `L₃(4)` with kernel prime to `3`** (plan §5, row `L₃(4)`):
let `φ : SL₃(FF4) →* X` have exactly the scalar matrices as kernel. For every central extension
`π : L →* X` of a finite group whose kernel has order prime to `3`, and every faithful complex
representation `ρ` of `L`, `8 ≤ dim W` (the fixed-point-free orbit bound for `3² : Q₈`). -/
theorem eight_le_finrank_of_l34 {X : Type*} [Group X]
    (φ : Matrix.SpecialLinearGroup (Fin 3) FF4 →* X)
    (hφ : ∀ A, φ A = 1 ↔ ∃ c : FF4, (A : Matrix (Fin 3) (Fin 3) FF4) = c • 1)
    {L : Type*} [Group L] [Finite L] {π : L →* X} (hπ : IsCoprimeCentralExt π 3)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : 8 ≤ finrank ℂ W := by
  let a₀ : Matrix.SpecialLinearGroup (Fin 3) FF4 := ⟨l34A, l34A_det⟩
  let b₀ : Matrix.SpecialLinearGroup (Fin 3) FF4 := ⟨l34B, l34B_det⟩
  let t₀ : Fin 8 → Matrix.SpecialLinearGroup (Fin 3) FF4 := fun i => ⟨l34T i, l34T_det i⟩
  let ti₀ : Fin 8 → Matrix.SpecialLinearGroup (Fin 3) FF4 := fun i => ⟨l34Ti i, l34Ti_det i⟩
  have hsc : ∀ (n : ℕ) (hn : (FF4.of n • (1 : Matrix (Fin 3) (Fin 3) FF4)).det = 1),
      φ (l34Scalar n hn) = 1 := fun n hn => (hφ _).mpr ⟨FF4.of n, rfl⟩
  have hti : ∀ i, (t₀ i)⁻¹ = ti₀ i := fun i =>
    inv_eq_of_mul_eq_one_right (Subtype.ext (l34T_mul_l34Ti i))
  set A := φ a₀
  set B := φ b₀
  set t : Fin 8 → X := fun i => φ (t₀ i)
  have hA3 : A ^ 3 = 1 := by
    rw [← map_pow, show a₀ ^ 3 = 1 from Subtype.ext l34A_pow_three, map_one]
  have hB3 : B ^ 3 = 1 := by
    rw [← map_pow, show b₀ ^ 3 = 1 from Subtype.ext l34B_pow_three, map_one]
  have hAB : A * B = B * A := by
    have h1 : a₀ * b₀ = l34Scalar 2 (l34_scalar_det 2 (by norm_num) (by norm_num)) * (b₀ * a₀) :=
      Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_mul]
        show l34A * l34B = (FF4.of 2 • 1) * (l34B * l34A)
        rw [smul_mul_assoc, one_mul]
        exact l34A_mul_l34B)
    rw [← map_mul, h1, map_mul, hsc, one_mul, map_mul]
  have hconjA : ∀ i, (t i)⁻¹ * A * t i = A ^ l34XA i * B ^ l34YA i := by
    intro i
    obtain ⟨-, -, -, -, hs1, hs2, -, -⟩ := l34_exp_lt i
    have h1 : ti₀ i * a₀ * t₀ i = l34Scalar (l34SA i) (l34_scalar_det _ hs1 hs2) *
        (a₀ ^ l34XA i * b₀ ^ l34YA i) :=
      Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow]
        show l34Ti i * l34A * l34T i = (FF4.of (l34SA i) • 1) * (l34A ^ l34XA i * l34B ^ l34YA i)
        rw [smul_mul_assoc, one_mul]
        exact l34T_conj_A i)
    show (φ (t₀ i))⁻¹ * φ a₀ * φ (t₀ i) = φ a₀ ^ l34XA i * φ b₀ ^ l34YA i
    rw [← map_inv, hti, ← map_mul, ← map_mul, h1, map_mul, hsc, one_mul, map_mul, map_pow,
      map_pow]
  have hconjB : ∀ i, (t i)⁻¹ * B * t i = A ^ l34XB i * B ^ l34YB i := by
    intro i
    obtain ⟨-, -, -, -, -, -, hs1, hs2⟩ := l34_exp_lt i
    have h1 : ti₀ i * b₀ * t₀ i = l34Scalar (l34SB i) (l34_scalar_det _ hs1 hs2) *
        (a₀ ^ l34XB i * b₀ ^ l34YB i) :=
      Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow]
        show l34Ti i * l34B * l34T i = (FF4.of (l34SB i) • 1) * (l34A ^ l34XB i * l34B ^ l34YB i)
        rw [smul_mul_assoc, one_mul]
        exact l34T_conj_B i)
    show (φ (t₀ i))⁻¹ * φ b₀ * φ (t₀ i) = φ a₀ ^ l34XB i * φ b₀ ^ l34YB i
    rw [← map_inv, hti, ← map_mul, ← map_mul, h1, map_mul, hsc, one_mul, map_mul, map_pow,
      map_pow]
  -- the parametrization is injective
  have hpe1 : ∀ d : ZMod 3 × ZMod 3, l34Pe A B d = 1 → d = 0 := by
    intro d hd
    by_contra hne
    have h2 : φ (a₀ ^ d.1.val * b₀ ^ d.2.val) = 1 := by rw [map_mul, map_pow, map_pow]; exact hd
    obtain ⟨c, hc⟩ := (hφ _).mp h2
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow,
      Matrix.SpecialLinearGroup.coe_pow] at hc
    exact l34_not_scalar d.1 d.2 (by rw [Prod.mk.eta]; exact hne) c hc
  have hpeinj : ∀ u u' : ZMod 3 × ZMod 3, l34Pe A B u = l34Pe A B u' → u = u' := by
    intro u u' h
    have h1 : l34Pe A B (u - u') = 1 := by
      have h2 := l34Pe_add hAB hA3 hB3 (u - u') u'
      rw [sub_add_cancel, h] at h2
      exact (mul_eq_right.mp h2.symm)
    exact sub_eq_zero.mp (hpe1 _ h1)
  -- the subgroup `E = 3²`
  set E := (l34PeHom hAB hA3 hB3).range
  have hmemE : ∀ e ∈ E, ∃ v, e = l34Pe A B v := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Multiplicative.toAdd v, rfl⟩
  have hpeE : ∀ v, l34Pe A B v ∈ E := fun v => ⟨Multiplicative.ofAdd v, rfl⟩
  have hconj : ∀ i v, (t i)⁻¹ * l34Pe A B v * t i = l34Pe A B (l34Lin i v) := by
    intro i v
    obtain ⟨hxa, hya, hxb, hyb, -⟩ := l34_exp_lt i
    have hlin : l34Lin i v = v.1.val • ((l34XA i : ZMod 3), (l34YA i : ZMod 3)) +
        v.2.val • ((l34XB i : ZMod 3), (l34YB i : ZMod 3)) := by
      ext <;> simp [l34Lin, nsmul_eq_mul, mul_comm]
    rw [hlin, l34Pe_add hAB hA3 hB3, l34Pe_nsmul hAB hA3 hB3, l34Pe_nsmul hAB hA3 hB3,
      l34Pe_natCast hxa hya, l34Pe_natCast hxb hyb, ← hconjA, ← hconjB]
    simp only [l34Pe]
    have e1 : ∀ (g x : X) (n : ℕ), (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
      intro g x n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, pow_succ]; group
    rw [e1, e1]
    group
  -- apply the fixed-point-free bound
  have hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := by
    intro x hx y hy
    obtain ⟨v, rfl⟩ := hmemE x hx
    obtain ⟨w, rfl⟩ := hmemE y hy
    rw [← l34Pe_add hAB hA3 hB3, ← l34Pe_add hAB hA3 hB3, add_comm]
  have hEp : ∀ x ∈ E, IsPElement 3 x := by
    intro x hx
    obtain ⟨v, rfl⟩ := hmemE x hx
    refine ⟨1, ?_⟩
    rw [pow_one, ← l34Pe_nsmul hAB hA3 hB3]
    have h3 : (3 : ℕ) • v = 0 := l34_three_nsmul v
    rw [h3, l34Pe_zero]
  have hA1 : A ≠ 1 := by
    intro h
    have h1 : l34Pe A B ((1 : ℕ), (0 : ℕ)) = 1 := by
      rw [l34Pe_natCast (by norm_num) (by norm_num), pow_one, pow_zero, mul_one, h]
    have h2 := hpe1 _ h1
    simp [Prod.ext_iff] at h2
  have hAE : A ∈ E := by
    have h1 := hpeE ((1 : ℕ), (0 : ℕ))
    rwa [l34Pe_natCast (by norm_num) (by norm_num), pow_one, pow_zero, mul_one] at h1
  have h := card_le_finrank_of_fpf_of_cover hπ ρ hρ E hE hEp hAE hA1 t
    (fun i e he => by
      obtain ⟨v, rfl⟩ := hmemE e he
      rw [hconj]
      exact hpeE _)
    (fun i j hij w hw hw' => by
      obtain ⟨v, rfl⟩ := hmemE w hw
      rw [hconj, hconj] at hw'
      rw [l34_fpf i j hij v (hpeinj _ _ hw'), l34Pe_zero])
  simpa using h

end ShortestVectorLIP.Degree
