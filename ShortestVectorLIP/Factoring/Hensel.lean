import ShortestVectorLIP.Factoring.PolyList

/-!
# Hensel lifting

The third step of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82] calls
algorithm (3.3), which starts by lifting a factorization modulo a prime `p` to a factorization
modulo `p^k`: "we modify `h`, without changing `(h mod p)`, in such a way that (2.2) holds for the
value of `k` just calculated … This can be accomplished by the use of Hensel's lemma, see
[7, Exercise 4.6.2.22; 13; 14; 15]" ([LLL82, (3.3)]), and "a very crude estimate for Hensel's
lemma will do" ([LLL82, proof of (3.4)]). This module gives that lift as a computable function
with correctness, uniqueness, operation-count and size bounds.

## The algorithm (linear lifting)

Input: `f h g : List ℤ`, a prime `p`, `k ≥ 1`, with `h` monic, `f ≡ h g (mod p)`, and
`h̄ = h mod p`, `ḡ = g mod p` coprime in `𝔽ₚ[X]`.

* **Start** (`henselInit`): `h₁`, `g₁` are the representatives in `[0, p)` of `h mod p`, `g mod p`
  (`h` is trimmed first, so `h₁` has exactly `deg h + 1` entries); `t = invModF ḡ h̄` is the inverse
  of `ḡ` modulo `h̄` (`t ḡ ≡ 1 (mod h̄)`, `deg t < deg h̄`).
* **Step** `j → j + 1` (`henselStep`, state `(p^j, h_j, g_j)`): `e = (f − h_j g_j) / p^j`
  coefficientwise (exact), `ē = e mod p`, `a = (t ē) mod h̄`, `b = (ē − a ḡ) / h̄` (exact quotient
  by the monic `h̄`), and `h_{j+1} = h_j + p^j a`, `g_{j+1} = g_j + p^j b`, with `a`, `b` lifted to
  `[0, p)`. This is the linear (one `p`-adic digit at a time) form of the Hensel step of
  [vzGG, Sect. 15.4, (3) and Algorithm 15.10 step 1]: since `a ḡ + b h̄ = ē`,
  `f − h_{j+1} g_{j+1} = p^j (e − a g_j − b h_j) − p^{2j} a b ≡ 0 (mod p^{j+1})`.
* **Lift** (`henselLift`): `k − 1` steps from `(p, h₁, g₁)`.

## Main results

* `henselLift_dvd`: `p^k ∣ f − h_k g_k` (coefficientwise, `C (p^k) ∣ …` in `ℤ[X]`), and
  `henselLift_map_dvd`, LLL82's (2.2): `(h_k mod p^k) ∣ (f mod p^k)` in `(ℤ/p^kℤ)[X]`.
* `henselLift_monic`, `henselLift_natDegree`: `h_k` is monic of degree `deg h`;
  `henselLift_congr_fst`, `henselLift_congr_snd`: `h_k ≡ h`, `g_k ≡ g (mod p)`.
* `henselLift_bounds`, `henselLift_length_fst`, `henselLift_length_snd`: the entries of `h_k`,
  `g_k` lie in `[0, p^k)`; `h_k` has `deg h + 1` entries and `g_k` at most
  `max (max |g| (|f| − deg h)) 1` (list lengths).
* **Uniqueness** ([vzGG, Thm. 15.14]; used by [LLL82, (2.5)]): `hensel_unique` — two lifts with
  monic first factors that agree modulo `p` agree modulo `p^k`; `hensel_unique_of_irreducible` —
  LLL82's setting: monic `h₁ ≡ h₂ (mod p)` with `h̄₁` irreducible and `h̄₁² ∤ f̄`, each dividing `f`
  modulo `p^k`, agree modulo `p^k`; `hensel_dvd_map_iff` translates "divides `f mod p^k`";
  `hensel_unique_mod_pow` is the statement in `(ℤ/p^kℤ)[X]`, and `henselLift_unique` says that
  `h_k` is the unique monic lift. `hensel_isCoprime_of_irreducible`: in LLL82's setting ((2.3),
  (2.4)) the coprimality hypothesis of the lift holds.
* **Sizes** (`henselStep_sizes`): in the step from `p^j`, every integer computed has absolute value
  at most `B + (deg h + 1) p^{2j}` for coefficients of `f` bounded by `B` (the product `h_j g_j`:
  `(deg h + 1) p^{2j}`; `f − h_j g_j`: `B + (deg h + 1) p^{2j}`; `e`: `B + (deg h + 1) p^j`; the
  updates `p^j a`, `p^j b` and the new entries: `[0, p^{j+1})`); all other values are residues
  modulo `p`.
* **Operations** (`henselOps`, `henselOps_le`, `henselStep_lengths`): at most
  `160 (k + N + 1) (N + 1)²` arithmetic operations (on integers and on residues modulo `p`) for
  any `N ≥ |f| + |h| + |g|` (list lengths): `O(N³)` for the inverse `t` and `O(N²)` per step.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534; Sect. 2, (2.1)–(2.5), Sect. 3, (3.3)–(3.4).
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013; Sect. 15.4 (Hensel lifting): (3), Lemma 15.9, Algorithm 15.10, Theorems 15.11,
  15.12 (Hensel's lemma) and 15.14 (uniqueness of Hensel lifting).
* [LLL82]'s own references for Hensel's lemma: [7] D. E. Knuth, *The Art of Computer Programming*,
  Vol. 2, Exercise 4.6.2.22; [13] D. Y. Y. Yun, *The Hensel lemma in algebraic manipulation*;
  [14] H. Zassenhaus, *On Hensel factorization I*; [15] H. Zassenhaus, *A remark on the Hensel
  factorization method*.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### Congruences modulo `m` -/

section Congruence

/-- `C m ∣ P` in `ℤ[X]` iff `P` vanishes modulo `m`. -/
theorem hensel_C_dvd_iff_map_eq_zero (m : ℕ) (P : ℤ[X]) :
    C (m : ℤ) ∣ P ↔ P.map (Int.castRingHom (ZMod m)) = 0 := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext n
    rw [coeff_map, coeff_zero, eq_intCast, CharP.intCast_eq_zero_iff (ZMod m) m]
    exact h n
  · intro h n
    have := congrArg (fun Q => Q.coeff n) h
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (CharP.intCast_eq_zero_iff (ZMod m) m _).1 this

/-- Two integer polynomials agree modulo `m` iff `C m` divides their difference. -/
theorem hensel_map_eq_map_iff (m : ℕ) (P Q : ℤ[X]) :
    P.map (Int.castRingHom (ZMod m)) = Q.map (Int.castRingHom (ZMod m)) ↔ C (m : ℤ) ∣ P - Q := by
  rw [hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, sub_eq_zero]

/-- Congruence modulo `p^i` follows from congruence modulo `p^j` for `i ≤ j`. -/
theorem hensel_C_pow_dvd_of_le {p : ℤ} {i j : ℕ} (hij : i ≤ j) {P : ℤ[X]} (h : C (p ^ j) ∣ P) :
    C (p ^ i) ∣ P :=
  (_root_.map_dvd C (pow_dvd_pow p hij)).trans h

end Congruence

/-! ### List helpers -/

section ListHelpers

variable {R : Type*} [Semiring R]

/-- Entries of a sum of lists. -/
theorem hensel_getD_add (a b : List R) (i : ℕ) : (add a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  rw [← coeff_toPoly, toPoly_add, coeff_add, coeff_toPoly, coeff_toPoly]

/-- Entries of a scalar multiple of a list. -/
theorem hensel_getD_smul (c : R) (l : List R) (i : ℕ) : (smul c l).getD i 0 = c * l.getD i 0 := by
  rw [← coeff_toPoly, toPoly_smul, coeff_C_mul, coeff_toPoly]

/-- The length of a product list: `|a| + |b| − 1`, or `|a|` when `b` is empty. -/
theorem hensel_length_mul_le (a b : List R) :
    (mul a b).length ≤ max a.length (a.length + b.length - 1) := by
  by_cases hb : b = []
  · subst hb
    have := length_mul_le a ([] : List R)
    simp only [List.length_nil, add_zero] at this
    omega
  · have := length_mul_le' a b hb
    omega

/-- A list with at most `d + 1` entries and entry `1` at `d` is monic of degree `d`. -/
theorem hensel_monic_of_getD [Nontrivial R] {l : List R} {d : ℕ} (hlen : l.length ≤ d + 1)
    (hd : l.getD d 0 = 1) : (toPoly l).Monic ∧ (toPoly l).natDegree = d := by
  have hcoeff : (toPoly l).coeff d = 1 := by rw [coeff_toPoly, hd]
  have hdeg : (toPoly l).natDegree = d := by
    refine le_antisymm ((natDegree_toPoly_le l).trans (by omega)) (le_natDegree_of_ne_zero ?_)
    rw [hcoeff]
    exact one_ne_zero
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩

end ListHelpers

/-- Coefficientwise division by `m`: exact when `m` divides every entry. -/
def henselDivZ (m : ℤ) (l : List ℤ) : List ℤ := l.map (· / m)

/-- `henselDivZ` keeps the length. -/
@[simp] theorem length_henselDivZ (m : ℤ) (l : List ℤ) : (henselDivZ m l).length = l.length := by
  simp [henselDivZ]

/-- Entries of `henselDivZ m l`. -/
theorem henselDivZ_getD (m : ℤ) (l : List ℤ) (i : ℕ) :
    (henselDivZ m l).getD i 0 = l.getD i 0 / m := by
  rw [henselDivZ, getD_map_of_eq (fun x => x / m) (a := 0) (Int.zero_ediv m)]

/-- **Exact coefficientwise division.** -/
theorem toPoly_henselDivZ {m : ℤ} {l : List ℤ} (h : C m ∣ toPoly l) :
    toPoly l = C m * toPoly (henselDivZ m l) := by
  rw [C_dvd_iff_dvd_coeff] at h
  ext n
  rw [coeff_C_mul, coeff_toPoly, coeff_toPoly, henselDivZ_getD]
  have := h n
  rw [coeff_toPoly] at this
  rw [Int.mul_ediv_cancel' this]

/-! ### The algorithm -/

section Algorithm

variable (p : ℕ)

/-- The error term `ē = ((f − h_j g_j) / p^j) mod p` of a step from the state `(p^j, h_j, g_j)`. -/
def henselE (f : List ℤ) (s : ℤ × List ℤ × List ℤ) : List (ZMod p) :=
  toZMod p (henselDivZ s.1 (sub f (mul s.2.1 s.2.2)))

/-- The correction `a = (t ē) mod h̄` of the first factor. -/
def henselA (f : List ℤ) (hb t : List (ZMod p)) (s : ℤ × List ℤ × List ℤ) : List (ZMod p) :=
  modMonic (mul t (henselE p f s)) hb

/-- The correction `b = (ē − a ḡ) / h̄` of the second factor (an exact quotient). -/
def henselB (f : List ℤ) (hb gb t : List (ZMod p)) (s : ℤ × List ℤ × List ℤ) : List (ZMod p) :=
  (divModMonic (sub (henselE p f s) (mul (henselA p f hb t s) gb)) hb).1

/-- **One linear Hensel step** on the state `(p^j, h_j, g_j)`:
`(p^{j+1}, h_j + p^j a, g_j + p^j b)`, with `a`, `b` lifted to `[0, p)`. -/
def henselStep (f : List ℤ) (hb gb t : List (ZMod p)) (s : ℤ × List ℤ × List ℤ) :
    ℤ × List ℤ × List ℤ :=
  let e := henselE p f s
  let a := modMonic (mul t e) hb
  let b := (divModMonic (sub e (mul a gb)) hb).1
  (s.1 * p, add s.2.1 (smul s.1 (ofZMod a)), add s.2.2 (smul s.1 (ofZMod b)))

/-- `henselStep` in terms of `henselA` and `henselB`. -/
theorem henselStep_eq (f : List ℤ) (hb gb t : List (ZMod p)) (s : ℤ × List ℤ × List ℤ) :
    henselStep p f hb gb t s = (s.1 * p, add s.2.1 (smul s.1 (ofZMod (henselA p f hb t s))),
      add s.2.2 (smul s.1 (ofZMod (henselB p f hb gb t s)))) := rfl

/-- The starting state `(p, h₁, g₁)`: the representatives in `[0, p)` of `h mod p` (with `h`
trimmed) and `g mod p`. -/
def henselInit (h g : List ℤ) : ℤ × List ℤ × List ℤ :=
  ((p : ℤ), ofZMod (toZMod p (trim h)), ofZMod (toZMod p g))

/-- **Hensel lifting** of `f ≡ h g (mod p)` to `f ≡ h_k g_k (mod p^k)`: `k − 1` linear steps
from `henselInit`, with `t = invModF ḡ h̄`. Returns `(h_k, g_k)`. -/
def henselLift [Fact p.Prime] (f h g : List ℤ) (k : ℕ) : List ℤ × List ℤ :=
  ((henselStep p f (toZMod p (trim h)) (toZMod p g)
      (invModF (toZMod p g) (toZMod p (trim h))))^[k - 1] (henselInit p h g)).2

end Algorithm

/-! ### Correctness -/

section Correctness

variable {p : ℕ} [hp : Fact p.Prime]

local notation "φ" => Int.castRingHom (ZMod p)

/-- The invariant of the lifting loop at level `j`, for the state `s = (p^j, h_j, g_j)`. -/
structure HenselInv (p : ℕ) (f h g : List ℤ) (j : ℕ) (s : ℤ × List ℤ × List ℤ) : Prop where
  pow_eq : s.1 = (p : ℤ) ^ j
  dvd : C ((p : ℤ) ^ j) ∣ toPoly f - toPoly s.2.1 * toPoly s.2.2
  monic : (toPoly s.2.1).Monic
  natDegree_eq : (toPoly s.2.1).natDegree = (toPoly h).natDegree
  congr_fst : C (p : ℤ) ∣ toPoly s.2.1 - toPoly h
  congr_snd : C (p : ℤ) ∣ toPoly s.2.2 - toPoly g
  bound_fst : ∀ i, 0 ≤ s.2.1.getD i 0 ∧ s.2.1.getD i 0 < (p : ℤ) ^ j
  bound_snd : ∀ i, 0 ≤ s.2.2.getD i 0 ∧ s.2.2.getD i 0 < (p : ℤ) ^ j
  length_fst : s.2.1.length = (toPoly h).natDegree + 1
  length_snd : s.2.2.length ≤ max (max g.length (f.length - (toPoly h).natDegree)) 1

/-- The lifted residues lie in `[0, p)`. -/
theorem hensel_ofZMod_getD_bounds {l : List (ZMod p)} (i : ℕ) :
    0 ≤ (ofZMod l).getD i 0 ∧ (ofZMod l).getD i 0 < p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ofZMod, getD_map_of_eq (fun x : ZMod p => (x.val : ℤ)) (a := 0) (by simp)]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

/-- Lifting the reduction modulo `p` changes nothing modulo `p`. -/
theorem hensel_map_toPoly_ofZMod_toZMod (l : List ℤ) :
    (toPoly (ofZMod (toZMod p l))).map φ = (toPoly l).map φ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [map_toPoly_ofZMod, toPoly_toZMod]

/-- **Start of the loop.** -/
theorem henselInv_init {f h g : List ℤ} (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g) :
    HenselInv p f h g 1 (henselInit p h g) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1 : 1 < p := hp.out.one_lt
  have hmh : (toPoly (ofZMod (toZMod p (trim h)))).map φ = (toPoly h).map φ := by
    rw [hensel_map_toPoly_ofZMod_toZMod, toPoly_trim]
  have hmg : (toPoly (ofZMod (toZMod p g))).map φ = (toPoly g).map φ :=
    hensel_map_toPoly_ofZMod_toZMod g
  have hh0 : toPoly h ≠ 0 := hh.ne_zero
  have hlen : (trim h).length = (toPoly h).natDegree + 1 := by
    rw [length_trim_of_ne_zero hh0, deg_eq]
  -- the entry of `h₁` at `deg h` is `1`
  have htop : (ofZMod (toZMod p (trim h))).getD (toPoly h).natDegree 0 = 1 := by
    rw [ofZMod, getD_map_of_eq (fun x : ZMod p => (x.val : ℤ)) (a := 0) (by simp), toZMod,
      getD_map_of_eq (Int.castRingHom (ZMod p)) (a := 0) (map_zero _), ← coeff_toPoly,
      toPoly_trim, hh.coeff_natDegree, map_one, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hp1, Nat.cast_one]
  have hlen1 : (ofZMod (toZMod p (trim h))).length = (toPoly h).natDegree + 1 := by
    rw [length_ofZMod, length_toZMod, hlen]
  obtain ⟨hmon, hdeg⟩ := hensel_monic_of_getD hlen1.le htop
  unfold henselInit
  refine ⟨(pow_one _).symm, ?_, hmon, hdeg, ?_, ?_, ?_, ?_, hlen1, ?_⟩
  · rw [pow_one, hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul, hmh, hmg,
      ← Polynomial.map_mul, ← Polynomial.map_sub, ← hensel_C_dvd_iff_map_eq_zero]
    exact hfac
  · rw [← hensel_map_eq_map_iff]
    exact hmh
  · rw [← hensel_map_eq_map_iff]
    exact hmg
  · intro i
    rw [pow_one]
    exact hensel_ofZMod_getD_bounds i
  · intro i
    rw [pow_one]
    exact hensel_ofZMod_getD_bounds i
  · rw [length_ofZMod, length_toZMod]
    omega

/-- The facts about the reductions `h̄`, `ḡ` and the inverse `t` used by every step. -/
theorem hensel_setup {h g : List ℤ} (hh : (toPoly h).Monic)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    toPoly (toZMod p (trim h)) = (toPoly h).map φ ∧ toPoly (toZMod p g) = (toPoly g).map φ ∧
      (toPoly (toZMod p (trim h))).Monic ∧ deg (toZMod p (trim h)) = (toPoly h).natDegree ∧
      toPoly (toZMod p (trim h)) ∣
        toPoly (invModF (toZMod p g) (toZMod p (trim h))) * toPoly (toZMod p g) - 1 ∧
      (invModF (toZMod p g) (toZMod p (trim h))).length ≤ (toPoly h).natDegree := by
  have hbP : toPoly (toZMod p (trim h)) = (toPoly h).map φ := by
    rw [toPoly_toZMod, toPoly_trim]
  have gbP : toPoly (toZMod p g) = (toPoly g).map φ := toPoly_toZMod p g
  have hbmon : (toPoly (toZMod p (trim h))).Monic := by
    rw [hbP]
    exact hh.map φ
  have hdeg : deg (toZMod p (trim h)) = (toPoly h).natDegree := by
    rw [deg_eq, hbP, hh.natDegree_map]
  have hcop' : IsCoprime (toPoly (toZMod p g)) (toPoly (toZMod p (trim h))) := by
    rw [hbP, gbP]
    exact hcop.symm
  obtain ⟨h1, h2⟩ := invModF_spec (g := toZMod p g) (h := toZMod p (trim h)) hbmon hcop'
  exact ⟨hbP, gbP, hbmon, hdeg, h1, hdeg ▸ h2⟩

/-- **The key identity of a step**: `ē − a ḡ = b h̄` (the division by `h̄` is exact). -/
theorem hensel_key {f h g : List ℤ} (hh : (toPoly h).Monic)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) (s : ℤ × List ℤ × List ℤ) :
    toPoly (henselE p f s) -
        toPoly (henselA p f (toZMod p (trim h)) (invModF (toZMod p g) (toZMod p (trim h))) s) *
          toPoly (toZMod p g) =
      toPoly (henselB p f (toZMod p (trim h)) (toZMod p g)
          (invModF (toZMod p g) (toZMod p (trim h))) s) * toPoly (toZMod p (trim h)) := by
  obtain ⟨-, -, hbmon, -, htinv, -⟩ := hensel_setup hh hcop
  set hb := toZMod p (trim h)
  set gb := toZMod p g
  set t := invModF gb hb
  set e := henselE p f s
  have haP : toPoly (henselA p f hb t s) = (toPoly t * toPoly e) %ₘ toPoly hb := by
    rw [henselA, toPoly_modMonic hbmon, toPoly_mul]
  have hrem : toPoly (divModMonic (sub e (mul (henselA p f hb t s) gb)) hb).2 = 0 := by
    rw [toPoly_divModMonic_snd hbmon, modByMonic_eq_zero_iff_dvd hbmon, toPoly_sub, toPoly_mul,
      haP, modByMonic_eq_sub_mul_div]
    obtain ⟨w, hw⟩ := htinv
    exact ⟨-(toPoly e) * w + ((toPoly t * toPoly e) /ₘ toPoly hb) * toPoly gb, by
      linear_combination (-(toPoly e)) * hw⟩
  have hinv := divModMonic_inv (sub e (mul (henselA p f hb t s) gb)) hb
  rw [hrem, add_zero, toPoly_sub, toPoly_mul] at hinv
  rw [henselB]
  exact hinv

/-- **One step preserves the invariant** (from level `j ≥ 1` to `j + 1`). -/
theorem henselInv_step {f h g : List ℤ} (hh : (toPoly h).Monic)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) {j : ℕ} (hj : 1 ≤ j)
    {s : ℤ × List ℤ × List ℤ} (hI : HenselInv p f h g j s) :
    HenselInv p f h g (j + 1) (henselStep p f (toZMod p (trim h)) (toZMod p g)
      (invModF (toZMod p g) (toZMod p (trim h))) s) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨hbP, gbP, hbmon, hdeg, -, -⟩ := hensel_setup hh hcop
  have hkey := hensel_key (f := f) hh hcop s
  set hb := toZMod p (trim h) with hhb
  set gb := toZMod p g with hgb
  set t := invModF gb hb with ht
  set d := (toPoly h).natDegree with hd
  set a := henselA p f hb t s with ha
  set b := henselB p f hb gb t s with hb'
  rw [henselStep_eq, ← ha, ← hb']
  -- the pieces
  have hmpow : s.1 = (p : ℤ) ^ j := hI.pow_eq
  have hDP : toPoly (sub f (mul s.2.1 s.2.2)) = toPoly f - toPoly s.2.1 * toPoly s.2.2 := by
    rw [toPoly_sub, toPoly_mul]
  have hDdvd : C s.1 ∣ toPoly (sub f (mul s.2.1 s.2.2)) := by
    rw [hDP, hmpow]
    exact hI.dvd
  have hE := toPoly_henselDivZ hDdvd
  have heP : toPoly (henselE p f s) = (toPoly (henselDivZ s.1 (sub f (mul s.2.1 s.2.2)))).map φ := by
    rw [henselE, toPoly_toZMod]
  have hAm : (toPoly (ofZMod a)).map φ = toPoly a := map_toPoly_ofZMod a
  have hBm : (toPoly (ofZMod b)).map φ = toPoly b := map_toPoly_ofZMod b
  have hGm : (toPoly s.2.2).map φ = toPoly gb := by
    rw [gbP]
    exact (hensel_map_eq_map_iff p _ _).2 hI.congr_snd
  have hHm : (toPoly s.2.1).map φ = toPoly hb := by
    rw [hbP]
    exact (hensel_map_eq_map_iff p _ _).2 hI.congr_fst
  have hmz : φ s.1 = 0 := by
    rw [hmpow, map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega)]
  have hpm : C (p : ℤ) ∣ C s.1 := by
    rw [hmpow]
    exact _root_.map_dvd C (dvd_pow_self _ (by omega))
  have halen : a.length ≤ d := by
    rw [← hdeg]
    exact length_modMonic_le hbmon
  have hsmA : (toPoly (smul s.1 (ofZMod a))).degree < (toPoly s.2.1).degree := by
    rw [degree_eq_natDegree hI.monic.ne_zero, hI.natDegree_eq]
    refine (degree_toPoly_lt _).trans_le ?_
    rw [length_smul, length_ofZMod]
    exact_mod_cast halen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the modulus
    rw [hmpow, pow_succ]
  · -- the factorization modulo `p^{j+1}`
    rw [toPoly_add, toPoly_add, toPoly_smul, toPoly_smul]
    have hfac : toPoly f - (toPoly s.2.1 + C s.1 * toPoly (ofZMod a)) *
        (toPoly s.2.2 + C s.1 * toPoly (ofZMod b)) =
        C s.1 * (toPoly (henselDivZ s.1 (sub f (mul s.2.1 s.2.2))) -
          toPoly (ofZMod a) * toPoly s.2.2 - toPoly (ofZMod b) * toPoly s.2.1 -
          C s.1 * toPoly (ofZMod a) * toPoly (ofZMod b)) := by
      linear_combination hDP.symm.trans hE
    rw [hfac, pow_succ, C_mul]
    refine mul_dvd_mul (dvd_of_eq (by rw [hmpow])) ?_
    rw [hensel_C_dvd_iff_map_eq_zero]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hAm, hBm, hGm, hHm, hmz,
      C_0, zero_mul, sub_zero, ← heP]
    linear_combination hkey
  · -- monic
    rw [toPoly_add]
    exact hI.monic.add_of_left hsmA
  · -- degree
    rw [toPoly_add, natDegree_add_eq_left_of_degree_lt hsmA, hI.natDegree_eq]
  · -- congruent to `h`
    rw [toPoly_add, add_sub_right_comm]
    refine dvd_add hI.congr_fst ?_
    rw [toPoly_smul]
    exact hpm.mul_right _
  · -- congruent to `g`
    rw [toPoly_add, add_sub_right_comm]
    refine dvd_add hI.congr_snd ?_
    rw [toPoly_smul]
    exact hpm.mul_right _
  · -- entries of `h_{j+1}`
    intro i
    rw [hensel_getD_add, hensel_getD_smul, hmpow]
    obtain ⟨h1, h2⟩ := hI.bound_fst i
    obtain ⟨h3, h4⟩ := hensel_ofZMod_getD_bounds (l := a) i
    have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have h5 : (p : ℤ) ^ j * (ofZMod a).getD i 0 ≤ (p : ℤ) ^ j * ((p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hp0
    constructor
    · positivity
    · rw [pow_succ]
      nlinarith
  · -- entries of `g_{j+1}`
    intro i
    rw [hensel_getD_add, hensel_getD_smul, hmpow]
    obtain ⟨h1, h2⟩ := hI.bound_snd i
    obtain ⟨h3, h4⟩ := hensel_ofZMod_getD_bounds (l := b) i
    have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have h5 : (p : ℤ) ^ j * (ofZMod b).getD i 0 ≤ (p : ℤ) ^ j * ((p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hp0
    constructor
    · positivity
    · rw [pow_succ]
      nlinarith
  · -- length of `h_{j+1}`
    rw [length_add, length_smul, length_ofZMod, hI.length_fst]
    omega
  · -- length of `g_{j+1}`
    rw [length_add, length_smul, length_ofZMod]
    have hb1 : b.length ≤ (sub (henselE p f s) (mul a gb)).length - deg hb :=
      length_divModMonic_fst_le _ _
    have he1 : (henselE p f s).length = max f.length (mul s.2.1 s.2.2).length := by
      rw [henselE, length_toZMod, length_henselDivZ, length_sub]
    rw [length_sub, he1, hdeg] at hb1
    have hm1 := hensel_length_mul_le s.2.1 s.2.2
    have hm2 := hensel_length_mul_le a gb
    have hgl : gb.length = g.length := by rw [hgb, length_toZMod]
    have hH := hI.length_fst
    have hG := hI.length_snd
    omega

/-- The invariant at level `i + 1` after `i` steps. -/
theorem henselInv_iterate {f h g : List ℤ} (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) (i : ℕ) :
    HenselInv p f h g (i + 1) ((henselStep p f (toZMod p (trim h)) (toZMod p g)
      (invModF (toZMod p g) (toZMod p (trim h))))^[i] (henselInit p h g)) := by
  induction i with
  | zero => exact henselInv_init hh hfac
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact henselInv_step hh hcop (by omega) ih

/-- The invariant at level `k` for the state returned by `henselLift`. -/
theorem henselLift_inv {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    HenselInv p f h g k ((henselStep p f (toZMod p (trim h)) (toZMod p g)
      (invModF (toZMod p g) (toZMod p (trim h))))^[k - 1] (henselInit p h g)) := by
  have := henselInv_iterate hh hfac hcop (k - 1)
  rwa [Nat.sub_add_cancel hk] at this

/-- **Hensel lifting is correct**: `f ≡ h_k g_k (mod p^k)` ([vzGG, Thm. 15.12]). -/
theorem henselLift_dvd {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    C ((p : ℤ) ^ k) ∣
      toPoly f - toPoly (henselLift p f h g k).1 * toPoly (henselLift p f h g k).2 :=
  (henselLift_inv hk hh hfac hcop).dvd

/-- The lifted first factor is monic. -/
theorem henselLift_monic {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    (toPoly (henselLift p f h g k).1).Monic :=
  (henselLift_inv hk hh hfac hcop).monic

/-- The lifted first factor has the degree of `h`. -/
theorem henselLift_natDegree {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    (toPoly (henselLift p f h g k).1).natDegree = (toPoly h).natDegree :=
  (henselLift_inv hk hh hfac hcop).natDegree_eq

/-- The lifted first factor is congruent to `h` modulo `p`. -/
theorem henselLift_congr_fst {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    C (p : ℤ) ∣ toPoly (henselLift p f h g k).1 - toPoly h :=
  (henselLift_inv hk hh hfac hcop).congr_fst

/-- The lifted second factor is congruent to `g` modulo `p`. -/
theorem henselLift_congr_snd {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    C (p : ℤ) ∣ toPoly (henselLift p f h g k).2 - toPoly g :=
  (henselLift_inv hk hh hfac hcop).congr_snd

/-- **The stored integers**: the entries of `h_k` and `g_k` lie in `[0, p^k)`. -/
theorem henselLift_bounds {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) (i : ℕ) :
    (0 ≤ (henselLift p f h g k).1.getD i 0 ∧ (henselLift p f h g k).1.getD i 0 < (p : ℤ) ^ k) ∧
      (0 ≤ (henselLift p f h g k).2.getD i 0 ∧ (henselLift p f h g k).2.getD i 0 < (p : ℤ) ^ k) :=
  ⟨(henselLift_inv hk hh hfac hcop).bound_fst i, (henselLift_inv hk hh hfac hcop).bound_snd i⟩

/-- The lifted first factor has `deg h + 1` entries. -/
theorem henselLift_length_fst {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    (henselLift p f h g k).1.length = (toPoly h).natDegree + 1 :=
  (henselLift_inv hk hh hfac hcop).length_fst

/-- The lifted second factor has at most `max (max |g| (|f| − deg h)) 1` entries. -/
theorem henselLift_length_snd {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    (henselLift p f h g k).2.length ≤ max (max g.length (f.length - (toPoly h).natDegree)) 1 :=
  (henselLift_inv hk hh hfac hcop).length_snd

/-- **[LLL82, (2.2)]**: `(h_k mod p^k)` divides `(f mod p^k)` in `(ℤ/p^kℤ)[X]`. -/
theorem henselLift_map_dvd {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) :
    (toPoly (henselLift p f h g k).1).map (Int.castRingHom (ZMod (p ^ k))) ∣
      (toPoly f).map (Int.castRingHom (ZMod (p ^ k))) := by
  have h1 := henselLift_dvd hk hh hfac hcop
  have hc : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
  rw [← hc, hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul,
    sub_eq_zero] at h1
  exact ⟨_, h1⟩

/-- **Uniqueness of Hensel lifting** ([vzGG, Thm. 15.14]; used in [LLL82, (2.5)]): two
factorizations of `f` modulo `p^k` with monic first factors, agreeing modulo `p` and coprime
modulo `p`, agree modulo `p^k`. -/
theorem hensel_unique {k : ℕ} {f h₁ g₁ h₂ g₂ : ℤ[X]} (hh₁ : h₁.Monic) (hh₂ : h₂.Monic)
    (h1 : C ((p : ℤ) ^ k) ∣ f - h₁ * g₁) (h2 : C ((p : ℤ) ^ k) ∣ f - h₂ * g₂)
    (hh : C (p : ℤ) ∣ h₁ - h₂) (hg : C (p : ℤ) ∣ g₁ - g₂)
    (hcop : IsCoprime (h₁.map φ) (g₁.map φ)) :
    C ((p : ℤ) ^ k) ∣ h₁ - h₂ ∧ C ((p : ℤ) ^ k) ∣ g₁ - g₂ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, C_1]
    exact ⟨one_dvd _, one_dvd _⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hmh : h₁.map φ = h₂.map φ := (hensel_map_eq_map_iff p _ _).2 hh
  have hmg : g₁.map φ = g₂.map φ := (hensel_map_eq_map_iff p _ _).2 hg
  have hdeg : h₁.natDegree = h₂.natDegree := by
    rw [← hh₁.natDegree_map φ, ← hh₂.natDegree_map φ, hmh]
  have hlt : (h₁ - h₂).degree < h₁.degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree hh₁.ne_zero, degree_eq_natDegree hh₂.ne_zero, hdeg]
    · exact hh₁.ne_zero
    · rw [hh₁.leadingCoeff, hh₂.leadingCoeff]
  have h12 : C ((p : ℤ) ^ k) ∣ h₁ * g₁ - h₂ * g₂ := by
    have := dvd_sub h2 h1
    rwa [show f - h₂ * g₂ - (f - h₁ * g₁) = h₁ * g₁ - h₂ * g₂ by ring] at this
  have key : ∀ j, 1 ≤ j → j ≤ k → C ((p : ℤ) ^ j) ∣ h₁ - h₂ ∧ C ((p : ℤ) ^ j) ∣ g₁ - g₂ := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => intro _; rw [pow_one]; exact ⟨hh, hg⟩
    | succ j hj ih =>
      intro hjk
      obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := ih (by omega)
      have hPne : C ((p : ℤ) ^ j) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ hp0)
      -- the product congruence modulo `p^{j+1}`
      have hprod : h₁ * g₁ - h₂ * g₂ =
          C ((p : ℤ) ^ j) * (A * g₂ + B * h₂ + C ((p : ℤ) ^ j) * A * B) := by
        rw [show h₁ = h₂ + C ((p : ℤ) ^ j) * A by rw [← hA]; ring,
          show g₁ = g₂ + C ((p : ℤ) ^ j) * B by rw [← hB]; ring]
        ring
      have h3 : C ((p : ℤ) ^ (j + 1)) ∣ h₁ * g₁ - h₂ * g₂ := hensel_C_pow_dvd_of_le hjk h12
      rw [hprod, pow_succ, C_mul] at h3
      have h4 := (mul_dvd_mul_iff_left hPne).1 h3
      have h5 : C (p : ℤ) ∣ C ((p : ℤ) ^ j) * A * B := by
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (_root_.map_dvd C (dvd_pow_self _ ?_)) _) _
        omega
      have h6 : C (p : ℤ) ∣ A * g₂ + B * h₂ := by
        have := dvd_sub h4 h5
        rwa [add_sub_cancel_right] at this
      rw [hensel_C_dvd_iff_map_eq_zero, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_mul, ← hmh, ← hmg] at h6
      -- `h̄₁ ∣ Ā`, and `deg Ā < deg h̄₁`
      have h7 : h₁.map φ ∣ A.map φ * g₁.map φ := by
        refine ⟨-(B.map φ), ?_⟩
        linear_combination h6
      have h8 : h₁.map φ ∣ A.map φ := hcop.dvd_of_dvd_mul_right h7
      have hAdeg : A.degree < h₁.degree := by
        have : (C ((p : ℤ) ^ j) * A).degree = A.degree :=
          degree_C_mul (pow_ne_zero _ hp0)
        rw [← this, ← hA]
        exact hlt
      have hA0 : A.map φ = 0 := by
        refine eq_zero_of_dvd_of_degree_lt h8 ?_
        rw [hh₁.degree_map]
        exact (degree_map_le).trans_lt hAdeg
      have hB0 : B.map φ = 0 := by
        rw [hA0, zero_mul, zero_add] at h6
        exact (mul_eq_zero.1 h6).resolve_right (hh₁.map φ).ne_zero
      rw [← hensel_C_dvd_iff_map_eq_zero] at hA0 hB0
      rw [pow_succ, C_mul, hA, hB]
      exact ⟨mul_dvd_mul_left _ hA0, mul_dvd_mul_left _ hB0⟩
  exact key k hk le_rfl

/-- **Uniqueness in [LLL82]'s setting** ((2.3), (2.4), (2.5)): if `h₁`, `h₂` are monic, agree modulo
`p`, `h̄₁` is irreducible and `h̄₁²` does not divide `f̄`, and both divide `f` modulo `p^k`
(`k ≥ 1`), then they agree modulo `p^k`, and so do the cofactors. -/
theorem hensel_unique_of_irreducible {k : ℕ} (hk : 1 ≤ k) {f h₁ g₁ h₂ g₂ : ℤ[X]}
    (hh₁ : h₁.Monic) (hh₂ : h₂.Monic) (hh : C (p : ℤ) ∣ h₁ - h₂)
    (hirr : Irreducible (h₁.map φ)) (hsq : ¬ (h₁.map φ) ^ 2 ∣ f.map φ)
    (h1 : C ((p : ℤ) ^ k) ∣ f - h₁ * g₁) (h2 : C ((p : ℤ) ^ k) ∣ f - h₂ * g₂) :
    C ((p : ℤ) ^ k) ∣ h₁ - h₂ ∧ C ((p : ℤ) ^ k) ∣ g₁ - g₂ := by
  have hp1 : ∀ {P : ℤ[X]}, C ((p : ℤ) ^ k) ∣ P → C (p : ℤ) ∣ P := fun hP => by
    have := hensel_C_pow_dvd_of_le hk hP
    rwa [pow_one] at this
  have hf1 : f.map φ = h₁.map φ * g₁.map φ := by
    have := (hensel_C_dvd_iff_map_eq_zero p _).1 (hp1 h1)
    rwa [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at this
  have hf2 : f.map φ = h₂.map φ * g₂.map φ := by
    have := (hensel_C_dvd_iff_map_eq_zero p _).1 (hp1 h2)
    rwa [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at this
  have hmh : h₁.map φ = h₂.map φ := (hensel_map_eq_map_iff p _ _).2 hh
  have hmg : g₁.map φ = g₂.map φ := by
    rw [hf2, ← hmh] at hf1
    exact (mul_left_cancel₀ hirr.ne_zero hf1).symm
  have hcop : IsCoprime (h₁.map φ) (g₁.map φ) := by
    rw [hirr.coprime_iff_not_dvd]
    rintro ⟨c, hc⟩
    apply hsq
    rw [hf1, hc]
    exact ⟨c, by ring⟩
  exact hensel_unique hh₁ hh₂ h1 h2 hh ((hensel_map_eq_map_iff p _ _).1 hmg) hcop

/-- "`h` divides `f` modulo `m`" in `(ℤ/mℤ)[X]` is "`f ≡ h g (mod m)` for some `g ∈ ℤ[X]`". -/
theorem hensel_dvd_map_iff (m : ℕ) (f h : ℤ[X]) :
    h.map (Int.castRingHom (ZMod m)) ∣ f.map (Int.castRingHom (ZMod m)) ↔
      ∃ g : ℤ[X], C (m : ℤ) ∣ f - h * g := by
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod m))
      ZMod.intCast_surjective Q
    refine ⟨g, ?_⟩
    rw [hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul, hQ, sub_self]
  · rintro ⟨g, hg⟩
    rw [hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at hg
    exact ⟨_, hg⟩

/-- **[LLL82, (2.5)], uniqueness modulo `p^k`**: a monic `h'` with `h' ≡ h (mod p)` such that
`(h' mod p^k)` divides `(f mod p^k)` agrees with `h` modulo `p^k`, when `h` is monic, `(h mod p^k)`
divides `(f mod p^k)`, `h̄` is irreducible and `h̄²` does not divide `f̄` (`k ≥ 1`). -/
theorem hensel_unique_mod_pow {k : ℕ} (hk : 1 ≤ k) {f h h' : ℤ[X]} (hhm : h.Monic)
    (hh'm : h'.Monic) (hcong : C (p : ℤ) ∣ h - h')
    (hirr : Irreducible (h.map φ)) (hsq : ¬ (h.map φ) ^ 2 ∣ f.map φ)
    (hdvd : h.map (Int.castRingHom (ZMod (p ^ k))) ∣ f.map (Int.castRingHom (ZMod (p ^ k))))
    (hdvd' : h'.map (Int.castRingHom (ZMod (p ^ k))) ∣ f.map (Int.castRingHom (ZMod (p ^ k)))) :
    h.map (Int.castRingHom (ZMod (p ^ k))) = h'.map (Int.castRingHom (ZMod (p ^ k))) := by
  have hc : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
  obtain ⟨g, hg⟩ := (hensel_dvd_map_iff _ _ _).1 hdvd
  obtain ⟨g', hg'⟩ := (hensel_dvd_map_iff _ _ _).1 hdvd'
  rw [hc] at hg hg'
  have := (hensel_unique_of_irreducible hk hhm hh'm hcong hirr hsq hg hg').1
  rw [hensel_map_eq_map_iff, hc]
  exact this

/-- In [LLL82]'s setting the coprimality hypothesis holds: if `f ≡ h g (mod p)`, `h̄` is
irreducible and `h̄²` does not divide `f̄`, then `h̄` and `ḡ` are coprime ((2.3), (2.4)). -/
theorem hensel_isCoprime_of_irreducible {f h g : ℤ[X]} (hfac : C (p : ℤ) ∣ f - h * g)
    (hirr : Irreducible (h.map φ)) (hsq : ¬ (h.map φ) ^ 2 ∣ f.map φ) :
    IsCoprime (h.map φ) (g.map φ) := by
  have hf : f.map φ = h.map φ * g.map φ := by
    have := (hensel_C_dvd_iff_map_eq_zero p _).1 hfac
    rwa [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at this
  rw [hirr.coprime_iff_not_dvd]
  rintro ⟨c, hc⟩
  apply hsq
  rw [hf, hc]
  exact ⟨c, by ring⟩

/-- **The computed lift is the unique monic lift** ([LLL82, (2.5)]; [vzGG, Thm. 15.14]): if `h̄` is
irreducible and `h̄²` does not divide `f̄`, every monic `h' ≡ h (mod p)` whose reduction divides
`f` modulo `p^k` agrees with `h_k` modulo `p^k`. -/
theorem henselLift_unique {f h g : List ℤ} {k : ℕ} (hk : 1 ≤ k) (hh : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hirr : Irreducible ((toPoly h).map φ)) (hsq : ¬ ((toPoly h).map φ) ^ 2 ∣ (toPoly f).map φ)
    {h' : ℤ[X]} (hh' : h'.Monic) (hcong : C (p : ℤ) ∣ h' - toPoly h)
    (hdvd : h'.map (Int.castRingHom (ZMod (p ^ k))) ∣
      (toPoly f).map (Int.castRingHom (ZMod (p ^ k)))) :
    (toPoly (henselLift p f h g k).1).map (Int.castRingHom (ZMod (p ^ k))) =
      h'.map (Int.castRingHom (ZMod (p ^ k))) := by
  have hcop := hensel_isCoprime_of_irreducible hfac hirr hsq
  have hc1 := henselLift_congr_fst hk hh hfac hcop
  have hm : (toPoly (henselLift p f h g k).1).map φ = (toPoly h).map φ :=
    (hensel_map_eq_map_iff p _ _).2 hc1
  refine hensel_unique_mod_pow hk (henselLift_monic hk hh hfac hcop) hh' ?_ (hm ▸ hirr)
    (hm ▸ hsq) (henselLift_map_dvd hk hh hfac hcop) hdvd
  have := dvd_sub hc1 hcong
  rwa [sub_sub_sub_cancel_right] at this

/-! ### Sizes of the integers computed in a step -/

/-- A coefficient of a product is at most `m A B` when the first factor has at most `m` nonzero
coefficients, all bounded by `A`, and the second has coefficients bounded by `B`. -/
theorem hensel_abs_coeff_mul_le {P Q : ℤ[X]} {A B : ℤ} {m : ℕ} (hP : ∀ i, |P.coeff i| ≤ A)
    (hPm : ∀ i, m ≤ i → P.coeff i = 0) (hQ : ∀ i, |Q.coeff i| ≤ B) (n : ℕ) :
    |(P * Q).coeff n| ≤ m * (A * B) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hP 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQ 0)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  calc |∑ i ∈ Finset.range (n + 1), P.coeff i * Q.coeff (n - i)|
      ≤ ∑ i ∈ Finset.range (n + 1), |P.coeff i * Q.coeff (n - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (if i < m then A * B else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · rw [abs_mul]
          exact mul_le_mul (hP i) (hQ _) (abs_nonneg _) hA
        · rw [hPm i (not_lt.1 hi), zero_mul, abs_zero]
    _ = ∑ i ∈ (Finset.range (n + 1)).filter (· < m), A * B := (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ Finset.range m, A * B := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
          (fun _ _ _ => mul_nonneg hA hB)
        rw [Finset.mem_filter] at hi
        exact Finset.mem_range.2 hi.2
    _ = m * (A * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The sizes of the integers in a step** from level `j ≥ 1`, for coefficients of `f` bounded
by `B`: the product `h_j g_j` has coefficients at most `(deg h + 1) p^{2j}`, the difference
`f − h_j g_j` at most `B + (deg h + 1) p^{2j}`, the quotient `e` at most `B + (deg h + 1) p^j`,
and the updates `p^j a`, `p^j b` lie in `[0, p^{j+1})` (as do the new entries, by
`HenselInv.bound_fst`, `HenselInv.bound_snd`). The remaining values are residues modulo `p`. -/
theorem henselStep_sizes {f h g : List ℤ} {j : ℕ} {s : ℤ × List ℤ × List ℤ}
    (hI : HenselInv p f h g j s) {B : ℤ} (hB : ∀ i, |f.getD i 0| ≤ B)
    (hb gb t : List (ZMod p)) (n : ℕ) :
    |(mul s.2.1 s.2.2).getD n 0| ≤ ((toPoly h).natDegree + 1) * ((p : ℤ) ^ j) ^ 2 ∧
    |(sub f (mul s.2.1 s.2.2)).getD n 0| ≤ B + ((toPoly h).natDegree + 1) * ((p : ℤ) ^ j) ^ 2 ∧
    |(henselDivZ s.1 (sub f (mul s.2.1 s.2.2))).getD n 0| ≤
      B + ((toPoly h).natDegree + 1) * (p : ℤ) ^ j ∧
    (0 ≤ (smul s.1 (ofZMod (henselA p f hb t s))).getD n 0 ∧
      (smul s.1 (ofZMod (henselA p f hb t s))).getD n 0 < (p : ℤ) ^ (j + 1)) ∧
    (0 ≤ (smul s.1 (ofZMod (henselB p f hb gb t s))).getD n 0 ∧
      (smul s.1 (ofZMod (henselB p f hb gb t s))).getD n 0 < (p : ℤ) ^ (j + 1)) := by
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmul : ∀ n, |(mul s.2.1 s.2.2).getD n 0| ≤ ((toPoly h).natDegree + 1) * ((p : ℤ) ^ j) ^ 2 := by
    intro n
    rw [← coeff_toPoly, toPoly_mul, sq]
    have := hensel_abs_coeff_mul_le (P := toPoly s.2.1) (Q := toPoly s.2.2) (A := (p : ℤ) ^ j)
      (B := (p : ℤ) ^ j) (m := (toPoly h).natDegree + 1)
      (fun i => by
        rw [coeff_toPoly, abs_of_nonneg (hI.bound_fst i).1]
        exact (hI.bound_fst i).2.le)
      (fun i hi => coeff_toPoly_eq_zero (by rw [hI.length_fst]; exact hi))
      (fun i => by
        rw [coeff_toPoly, abs_of_nonneg (hI.bound_snd i).1]
        exact (hI.bound_snd i).2.le) n
    exact_mod_cast this
  have hsub : ∀ n, |(sub f (mul s.2.1 s.2.2)).getD n 0| ≤
      B + ((toPoly h).natDegree + 1) * ((p : ℤ) ^ j) ^ 2 := by
    intro n
    rw [← coeff_toPoly, toPoly_sub, coeff_sub, coeff_toPoly, coeff_toPoly]
    exact (abs_sub _ _).trans (add_le_add (hB n) (hmul n))
  have hsmul : ∀ (l : List (ZMod p)) (n : ℕ), 0 ≤ (smul s.1 (ofZMod l)).getD n 0 ∧
      (smul s.1 (ofZMod l)).getD n 0 < (p : ℤ) ^ (j + 1) := by
    intro l n
    rw [hensel_getD_smul, hI.pow_eq]
    obtain ⟨h1, h2⟩ := hensel_ofZMod_getD_bounds (l := l) n
    have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have h5 : (p : ℤ) ^ j * (ofZMod l).getD n 0 ≤ (p : ℤ) ^ j * ((p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by omega) hp0
    refine ⟨by positivity, ?_⟩
    rw [pow_succ]
    nlinarith
  refine ⟨hmul n, hsub n, ?_, hsmul _ n, hsmul _ n⟩
  -- the exact quotient by `p^j`
  have hdvd : (p : ℤ) ^ j ∣ (sub f (mul s.2.1 s.2.2)).getD n 0 := by
    have := (C_dvd_iff_dvd_coeff _ _).1 hI.dvd n
    rwa [← toPoly_mul, ← toPoly_sub, coeff_toPoly] at this
  rw [henselDivZ_getD, hI.pow_eq]
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Int.mul_ediv_cancel_left _ (by positivity)]
  have h1 := hsub n
  rw [hc, abs_mul, abs_of_pos (by positivity)] at h1
  have hP : (0 : ℤ) < (p : ℤ) ^ j := by positivity
  by_contra hlt
  push Not at hlt
  have : (B + ((toPoly h).natDegree + 1) * (p : ℤ) ^ j) * (p : ℤ) ^ j < |c| * (p : ℤ) ^ j :=
    mul_lt_mul_of_pos_right hlt hP
  nlinarith


/-- **The list lengths in a step** from level `j`, for `N ≥ |f| + |h| + |g|` (list lengths): the
lists `h_j`, `g_j`, `t`, `a`, `b`, `h̄` have at most `N` entries, `h_j g_j`, `f − h_j g_j`, `ē`,
`a ḡ` at most `2 N`, and `t ē`, `ē − a ḡ` at most `3 N`. These are the lengths charged by
`henselStepOps N` and `henselSetupOps N`. -/
theorem henselStep_lengths {f h g : List ℤ} (hh : (toPoly h).Monic)
    (hcop : IsCoprime ((toPoly h).map φ) ((toPoly g).map φ)) {j : ℕ}
    {s : ℤ × List ℤ × List ℤ} (hI : HenselInv p f h g j s) {N : ℕ}
    (hN : f.length + h.length + g.length ≤ N) :
    s.2.1.length ≤ N ∧ s.2.2.length ≤ N ∧ (toZMod p (trim h)).length ≤ N ∧
    (toZMod p g).length ≤ N ∧ (invModF (toZMod p g) (toZMod p (trim h))).length ≤ N ∧
    (mul s.2.1 s.2.2).length ≤ 2 * N ∧ (sub f (mul s.2.1 s.2.2)).length ≤ 2 * N ∧
    (henselE p f s).length ≤ 2 * N ∧
    (mul (invModF (toZMod p g) (toZMod p (trim h))) (henselE p f s)).length ≤ 3 * N ∧
    (henselA p f (toZMod p (trim h)) (invModF (toZMod p g) (toZMod p (trim h))) s).length ≤ N ∧
    (mul (henselA p f (toZMod p (trim h)) (invModF (toZMod p g) (toZMod p (trim h))) s)
      (toZMod p g)).length ≤ 2 * N ∧
    (sub (henselE p f s) (mul (henselA p f (toZMod p (trim h))
      (invModF (toZMod p g) (toZMod p (trim h))) s) (toZMod p g))).length ≤ 3 * N ∧
    (henselB p f (toZMod p (trim h)) (toZMod p g)
      (invModF (toZMod p g) (toZMod p (trim h))) s).length ≤ N := by
  obtain ⟨-, -, hbmon, hdeg, -, htlen⟩ := hensel_setup hh hcop
  set hb := toZMod p (trim h) with hhb
  set gb := toZMod p g with hgb
  set t := invModF gb hb with ht
  set d := (toPoly h).natDegree with hd
  set a := henselA p f hb t s with ha
  set b := henselB p f hb gb t s with hb'
  have hh0 : toPoly h ≠ 0 := hh.ne_zero
  have hhne : h ≠ [] := by
    rintro rfl
    exact hh0 toPoly_nil
  have hdh : d + 1 ≤ h.length := by
    have := natDegree_toPoly_le h
    have := List.length_pos_iff.2 hhne
    omega
  have hbl : hb.length = d + 1 := by
    rw [hhb, length_toZMod, length_trim_of_ne_zero hh0, deg_eq]
  have hgl : gb.length = g.length := by rw [hgb, length_toZMod]
  have hH := hI.length_fst
  have hG := hI.length_snd
  have halen : a.length ≤ d := by
    rw [← hdeg]
    exact length_modMonic_le hbmon
  have he1 : (henselE p f s).length = max f.length (mul s.2.1 s.2.2).length := by
    rw [henselE, length_toZMod, length_henselDivZ, length_sub]
  have hm1 := hensel_length_mul_le s.2.1 s.2.2
  have hm1' := length_mul_le s.2.1 s.2.2
  have hm2 := hensel_length_mul_le a gb
  have hm2' := length_mul_le a gb
  have hm3 := length_mul_le t (henselE p f s)
  have hb1 : b.length ≤ (sub (henselE p f s) (mul a gb)).length - deg hb :=
    length_divModMonic_fst_le _ _
  rw [length_sub, he1, hdeg] at hb1
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega,
    by omega, by omega, ?_, by omega⟩
  · rw [length_sub]
    omega
  · rw [length_sub, he1]
    omega

end Correctness

/-! ### Operation counts -/

section Operations

/-- Operation count of `mul` on lists of lengths at most `A` and `B`: for each of the `A` rows, a
scalar multiple (`B` products) and a sum of lists of length at most `A + B`. -/
def henselMulOps (A B : ℕ) : ℕ := A * (A + 2 * B)

/-- Operation count of one lifting step when every list length involved is at most `2 N` for
`h_j g_j`, `f − h_j g_j`, `e`, `a ḡ` and at most `3 N` for `t ē` and `ē − a ḡ`
(`henselStep_lengths`): the product `h_j g_j`, the difference (negation and sum), the division by
`p^j` and the reduction modulo `p`, the product `t ē` and its remainder modulo `h̄`, the product
`a ḡ`, the difference and the exact quotient by `h̄`, the lifts, scalings and sums of the updates,
and `p^j · p`. -/
def henselStepOps (N : ℕ) : ℕ :=
  henselMulOps N N + 4 * (2 * N) + henselMulOps N (2 * N) + modMonicOps (3 * N) N +
    henselMulOps N N + 2 * (3 * N) + divModMonicOps (3 * N) N + 6 * (3 * N) + 1

/-- Operation count of the set-up for lists of lengths at most `N`: trimming `h`, reducing `h` and
`g` modulo `p`, the inverse `t = invModF ḡ h̄`, and the initial lifts. -/
def henselSetupOps (N : ℕ) : ℕ := N + 2 * N + invModFOps N N + 2 * N

/-- **Operation count of `henselLift`** for any `N ≥ |f| + |h| + |g|` (list lengths; see
`henselStep_lengths`) and `k`: the set-up and `k − 1` steps. -/
def henselOps (N k : ℕ) : ℕ := henselSetupOps N + (k - 1) * henselStepOps N

/-- One step costs `O(N²)` operations. -/
theorem henselStepOps_le (N : ℕ) : henselStepOps N ≤ 160 * (N + 1) ^ 2 := by
  unfold henselStepOps henselMulOps modMonicOps divModMonicOps divStepOps
  nlinarith [sq_nonneg N]

/-- The set-up (dominated by the inverse `t`) costs `O(N³)` operations. -/
theorem henselSetupOps_le (N : ℕ) : henselSetupOps N ≤ 160 * (N + 1) * (N + 1) ^ 2 := by
  unfold henselSetupOps invModFOps modMonicOps divModFOps divModMonicOps divStepOps
  nlinarith [sq_nonneg N, pow_pos (Nat.succ_pos N) 3]

/-- **Explicit operation bound**: `henselOps N k ≤ 160 (k + N + 1) (N + 1)²`. -/
theorem henselOps_le (N k : ℕ) : henselOps N k ≤ 160 * (k + N + 1) * (N + 1) ^ 2 := by
  unfold henselOps
  have h1 := henselStepOps_le N
  have h2 := henselSetupOps_le N
  have h3 : (k - 1) * henselStepOps N ≤ k * (160 * (N + 1) ^ 2) :=
    Nat.mul_le_mul (Nat.sub_le _ _) h1
  nlinarith

end Operations


end ShortestVectorLIP.Factoring
