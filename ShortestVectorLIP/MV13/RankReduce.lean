import ShortestVectorLIP.MV13.GSBridge
import ShortestVectorLIP.MV13.Algorithms

/-!
# MV13.RankReduce

[MV13, §4.2]: correctness of `RankReduce` (Algorithm 2) on integer data, and [MV13, Lemma 4.7].
Adapted from the superlattice-svp formalization (`ExactCVP/RankReduce.lean`): there `RankReduce`
is a real-RAM `Costed` program; here it is the computable `rankReduceZ` of `MV13.Algorithms`
(rational Gram–Schmidt data from `ShortestVectorLIP.LLL`), and their proof of the loop
(`rrLoop_spec`) runs on the images in `Euclidean m` through `MV13.GSBridge`.

> **Algorithm 2.** `RankReduce(t, B_n, cvp(·))`: `τ = ‖π⊥_{B_n}(t)‖`; `α = ⟨t, b*_n⟩/⟨b*_n, b*_n⟩`;
> `r ← t`; for `i ∈ ℤ` sorted by `|i + α|` do: `ℓᵢ² = ((i + α)‖b*_n‖)² + τ²`; if `ℓᵢ² < ‖r‖²` then
> `r' = cvp(t + i bₙ)`; if `‖r'‖ < ‖r‖` then `r ← r'`; else return `r`.

The basis is `B : Fin (r + 1) → Fin m → ℤ` (`B_n`, `bₙ = B (Fin.last r)`), linearly independent
over `ℤ`, its sublattice `L(B_{n−1}) = latOf (rowsE B ∘ Fin.castSucc)`, and `cvp` returns a
shortest vector of `s + L(B_{n−1})` for every integer `s`.

* `rrChooseQ_far`: every unvisited integer is at least as far from `a = −α` as the chosen one.
* `rrTargetsZ`: the list of the targets `t + i bₙ` passed to `cvp`, in order (the calls of the
  loop, for the word-RAM cost); `rrLoopZ_spec`: their loop invariant, with the potential bounding
  the number of calls.
* `lemma_4_7`: `RankReduce` returns a shortest vector of `t + L(B_n)`; it makes at most
  `h = 1 + ⌊2μ(Λ_n)/‖b*_n‖⌋` calls to `cvp` (`rrCalls`), every call on a target `t + i bₙ` with
  `(i + α)²‖b*_n‖² ≤ μ(Λ_n)²`; and the fuel `rrFuel B` never runs out (it exceeds `h`, by
  `4μ² ≤ Σ ‖b*ᵢ‖²`).
-/

noncomputable section

open Set Submodule InnerProductSpace

namespace ShortestVectorLIP.MV13

open ShortestVectorLIP.LLL (toK vecK gso gsNormSq proj)

variable {m r : ℕ}

/-! ## The enumeration of the layers -/

theorem rrChooseQ_mem (a : ℚ) (lo hi : ℤ) : rrChooseQ a lo hi = hi ∨ rrChooseQ a lo hi = lo := by
  unfold rrChooseQ; split_ifs <;> simp

/-- Every unvisited integer is at least as far from `a` as the chosen one. -/
theorem rrChooseQ_far {a : ℚ} {lo hi j : ℤ} (hlo : (lo : ℚ) ≤ a) (hhi : a ≤ hi)
    (hj : j ≤ lo ∨ hi ≤ j) : ((rrChooseQ a lo hi : ℚ) - a) ^ 2 ≤ ((j : ℚ) - a) ^ 2 := by
  rw [sq_le_sq]
  have hlo' : |(lo : ℚ) - a| = a - lo := by rw [abs_of_nonpos (by linarith)]; ring
  have hhi' : |(hi : ℚ) - a| = hi - a := abs_of_nonneg (by linarith)
  have hjd : |(hi : ℚ) - a| ≤ |(j : ℚ) - a| ∨ |(lo : ℚ) - a| ≤ |(j : ℚ) - a| := by
    rcases hj with hj | hj
    · have : (j : ℚ) ≤ lo := by exact_mod_cast hj
      right; rw [hlo', abs_of_nonpos (by linarith)]; linarith
    · have : (hi : ℚ) ≤ j := by exact_mod_cast hj
      left; rw [hhi', abs_of_nonneg (by linarith)]; linarith
  unfold rrChooseQ
  split_ifs with h
  · rcases hjd with h' | h'
    · exact h'
    · exact h.trans h'
  · push Not at h
    rcases hjd with h' | h'
    · exact h.le.trans h'
    · exact h'

/-- The visited integers lie within `R/G` of `a`, so there are at most `⌊2R/G⌋ + 1` of them. -/
theorem rr_count {a G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {lo hi : ℤ}
    (h : ∀ i : ℤ, lo < i → i < hi → ((i : ℝ) - a) ^ 2 * G ^ 2 ≤ R ^ 2) :
    hi - lo - 1 ≤ (⌊2 * R / G⌋₊ : ℤ) + 1 := by
  by_cases hc : hi - lo - 1 ≤ 0
  · have : (0 : ℤ) ≤ (⌊2 * R / G⌋₊ : ℤ) := by positivity
    omega
  push Not at hc
  have hd : ∀ i : ℤ, lo < i → i < hi → |(i : ℝ) - a| ≤ R / G := by
    intro i h1 h2
    have h3 := h i h1 h2
    rw [le_div_iff₀ hG]
    refine (sq_le_sq₀ (by positivity) hR).mp ?_
    rw [mul_pow, sq_abs]; exact h3
  have h1 := hd (lo + 1) (by omega) (by omega)
  have h2 := hd (hi - 1) (by omega) (by omega)
  have h3 : ((hi - lo - 2 : ℤ) : ℝ) ≤ 2 * R / G := by
    have e : ((hi - lo - 2 : ℤ) : ℝ) = ((hi - 1 : ℤ) : ℝ) - a - (((lo + 1 : ℤ) : ℝ) - a) := by
      push_cast; ring
    rw [e]
    have := abs_le.mp h1
    have := abs_le.mp h2
    rw [show 2 * R / G = R / G + R / G by ring]
    linarith
  have h4 : (hi - lo - 2).toNat ≤ ⌊2 * R / G⌋₊ := by
    apply Nat.le_floor
    have : (((hi - lo - 2).toNat : ℤ) : ℝ) = ((hi - lo - 2 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    push_cast at this ⊢
    rw [this]; push_cast at h3; exact h3
  omega

/-! ## The calls of the loop -/

/-- **The targets passed to `cvp` by the loop of `RankReduce`**, in order (the same recursion as
`rrLoopZ`): one target `t + i bₙ` per searched layer. -/
def rrTargetsZ (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) (a g τ2 : ℚ) :
    ℕ → ℤ → ℤ → (Fin m → ℤ) → List (Fin m → ℤ)
  | 0, _, _, _ => []
  | f + 1, lo, hi, x =>
    if ((rrChooseQ a lo hi : ℚ) - a) ^ 2 * g + τ2 < ((x ⬝ᵥ x : ℤ) : ℚ) then
      (t + rrChooseQ a lo hi • bn) :: rrTargetsZ cvp t bn a g τ2 f
        (if rrChooseQ a lo hi = hi then lo else lo - 1)
        (if rrChooseQ a lo hi = hi then hi + 1 else hi)
        (if cvp (t + rrChooseQ a lo hi • bn) ⬝ᵥ cvp (t + rrChooseQ a lo hi • bn) < x ⬝ᵥ x then
          cvp (t + rrChooseQ a lo hi • bn) else x)
    else []

/-- **The loop of `RankReduce`** (MV13, proof of Lemma 4.7), for abstract `L(B_n) = L`,
`L(B_{n−1}) = L'`: the invariant (the integers strictly between `lo` and `hi` are the visited
layers, `x` is at least as short as all their points, `x ∈ t + L`, `‖x‖ ≤ ‖t‖`), and the potential
`k`: every layer visited without returning lies within `R/G` of `a`, so at most
`K = ⌊2R/G⌋ + 1` calls are made, each on a target `t + i bₙ` with `(i − a)²G² ≤ R²`. Their proof,
on integer data. -/
theorem rrLoopZ_spec (L L' : Submodule ℤ (Euclidean m)) {cvp : (Fin m → ℤ) → (Fin m → ℤ)}
    {t bn : Fin m → ℤ} {a g τ2 : ℚ}
    (hcvp : ∀ s, IsShortestIn L' (toE s) (toE (cvp s)))
    (hL' : L' ≤ L) (hbn : toE bn ∈ L) {G : ℝ} (hG : 0 < G) (hg : (g : ℝ) = G ^ 2)
    (hlayer : ∀ (j : ℤ) (p : Euclidean m), p - (toE t + (j : ℝ) • toE bn) ∈ L' →
      ((j : ℝ) - a) ^ 2 * G ^ 2 + τ2 ≤ ‖p‖ ^ 2)
    (hsplit : ∀ u, u - toE t ∈ L → ∃ j : ℤ, u - (toE t + (j : ℝ) • toE bn) ∈ L')
    {R : ℝ} (hR : 0 ≤ R) {K : ℕ} (hK : K = ⌊2 * R / G⌋₊ + 1)
    (hgo : ∀ (lo hi : ℤ) (x : Fin m → ℤ), (lo : ℝ) ≤ a → (a : ℝ) ≤ hi →
      (∀ i : ℤ, lo < i → i < hi → ∀ p, p - (toE t + (i : ℝ) • toE bn) ∈ L' →
        ‖toE x‖ ≤ ‖p‖) → ‖toE x‖ ≤ ‖toE t‖ →
      ((rrChooseQ a lo hi : ℝ) - a) ^ 2 * G ^ 2 + τ2 < ‖toE x‖ ^ 2 →
      ((rrChooseQ a lo hi : ℝ) - a) ^ 2 * G ^ 2 ≤ R ^ 2) :
    ∀ (f : ℕ) (lo hi : ℤ) (x : Fin m → ℤ) (k : ℕ),
      (lo : ℝ) ≤ a → (a : ℝ) ≤ hi → lo < hi → toE x - toE t ∈ L →
      (∀ i : ℤ, lo < i → i < hi → ∀ p, p - (toE t + (i : ℝ) • toE bn) ∈ L' →
        ‖toE x‖ ≤ ‖p‖) → ‖toE x‖ ≤ ‖toE t‖ →
      (∀ i : ℤ, lo < i → i < hi → ((i : ℝ) - a) ^ 2 * G ^ 2 ≤ R ^ 2) →
      hi - lo - 1 + k = K → k < f →
      IsShortestIn L (toE t) (toE (rrLoopZ cvp t bn a g τ2 f lo hi x)) ∧
      ‖toE (rrLoopZ cvp t bn a g τ2 f lo hi x)‖ ≤ ‖toE t‖ ∧
      (rrTargetsZ cvp t bn a g τ2 f lo hi x).length ≤ k ∧
      ∀ s ∈ rrTargetsZ cvp t bn a g τ2 f lo hi x, ∃ i : ℤ, s = t + i • bn ∧
        ((i : ℝ) - a) ^ 2 * G ^ 2 ≤ R ^ 2 := by
  intro f
  induction f with
  | zero => intro lo hi x k _ _ _ _ _ _ _ _ hk; omega
  | succ f ih =>
  intro lo hi x k hlo hhi hlh hx hvis hxt hvisR hpot hkf
  have hloQ : (lo : ℚ) ≤ a := by exact_mod_cast hlo
  have hhiQ : a ≤ (hi : ℚ) := by exact_mod_cast hhi
  set i := rrChooseQ a lo hi with hieq
  have hchoose : i = hi ∨ i = lo := rrChooseQ_mem a lo hi
  have hfar : ∀ j : ℤ, (j ≤ lo ∨ hi ≤ j) → ((i : ℝ) - a) ^ 2 ≤ ((j : ℝ) - a) ^ 2 := by
    intro j hj
    have := rrChooseQ_far hloQ hhiQ hj
    exact_mod_cast this
  have hcondiff : ((i : ℚ) - a) ^ 2 * g + τ2 < ((x ⬝ᵥ x : ℤ) : ℚ) ↔
      ((i : ℝ) - a) ^ 2 * G ^ 2 + τ2 < ‖toE x‖ ^ 2 := by
    rw [norm_sq_toE, ← hg]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  by_cases hgo' : ((i : ℝ) - a) ^ 2 * G ^ 2 + τ2 < ‖toE x‖ ^ 2
  · -- a layer is searched: `x' = cvp(t + i bₙ)`
    have hcond : ((i : ℚ) - a) ^ 2 * g + τ2 < ((x ⬝ᵥ x : ℤ) : ℚ) := hcondiff.mpr hgo'
    have hR' : ((i : ℝ) - a) ^ 2 * G ^ 2 ≤ R ^ 2 := hgo lo hi x hlo hhi hvis hxt hgo'
    set x' := cvp (t + i • bn) with hx'
    obtain ⟨hx'1, hx'2⟩ := hcvp (t + i • bn)
    rw [← hx', toE_add, toE_zsmul] at hx'1
    rw [toE_add, toE_zsmul] at hx'2
    set x'' := if x' ⬝ᵥ x' < x ⬝ᵥ x then x' else x with hx''
    have hx''x : ‖toE x''‖ ≤ ‖toE x‖ ∧ ‖toE x''‖ ≤ ‖toE x'‖ := by
      by_cases hb : x' ⬝ᵥ x' < x ⬝ᵥ x
      · rw [hx'', ite_eq_left hb]
        have : ‖toE x'‖ ^ 2 < ‖toE x‖ ^ 2 := by
          rw [norm_sq_toE, norm_sq_toE]; exact_mod_cast hb
        exact ⟨((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this).le, le_rfl⟩
      · rw [hx'', ite_eq_right hb]
        push Not at hb
        have : ‖toE x‖ ^ 2 ≤ ‖toE x'‖ ^ 2 := by
          rw [norm_sq_toE, norm_sq_toE]; exact_mod_cast hb
        exact ⟨le_rfl, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this⟩
    have hx''t : toE x'' - toE t ∈ L := by
      by_cases hb : x' ⬝ᵥ x' < x ⬝ᵥ x
      · rw [hx'', ite_eq_left hb]
        have e : toE x' - toE t = (toE x' - (toE t + (i : ℝ) • toE bn)) + (i : ℝ) • toE bn := by
          abel
        rw [e]
        refine L.add_mem (hL' hx'1) ?_
        rw [Int.cast_smul_eq_zsmul]; exact L.smul_mem i hbn
      · rw [hx'', ite_eq_right hb]; exact hx
    -- the new pointers
    obtain ⟨lo', hi', hlo'eq, hhi'eq, hvisset, hlo', hhi', hlh'⟩ : ∃ lo' hi' : ℤ,
        lo' = (if i = hi then lo else lo - 1) ∧ hi' = (if i = hi then hi + 1 else hi) ∧
        (∀ j : ℤ, lo' < j → j < hi' → (lo < j ∧ j < hi) ∨ j = i) ∧
        (lo' : ℝ) ≤ a ∧ (a : ℝ) ≤ hi' ∧ lo' < hi' := by
      rcases hchoose with h | h
      · refine ⟨lo, hi + 1, by simp [h], by simp [h], fun j h1 h2 => ?_, hlo, ?_, by omega⟩
        · by_cases hj : j = hi
          · right; rw [hj, h]
          · left; omega
        · push_cast; linarith
      · have hne : i ≠ hi := by rw [h]; exact ne_of_lt hlh
        refine ⟨lo - 1, hi, by simp [hne], by simp [hne], fun j h1 h2 => ?_, ?_, hhi, by omega⟩
        · by_cases hj : j = lo
          · right; rw [hj, h]
          · left; omega
        · push_cast; linarith
    have hvis' : ∀ j : ℤ, lo' < j → j < hi' → ∀ p, p - (toE t + (j : ℝ) • toE bn) ∈ L' →
        ‖toE x''‖ ≤ ‖p‖ := by
      intro j h1 h2 p hp
      rcases hvisset j h1 h2 with hj | rfl
      · exact hx''x.1.trans (hvis j hj.1 hj.2 p hp)
      · exact hx''x.2.trans (hx'2 p hp)
    have hvisR' : ∀ j : ℤ, lo' < j → j < hi' → ((j : ℝ) - a) ^ 2 * G ^ 2 ≤ R ^ 2 := by
      intro j h1 h2
      rcases hvisset j h1 h2 with hj | rfl
      · exact hvisR j hj.1 hj.2
      · exact hR'
    have hcnt := rr_count hG hR hvisR'
    have hcnt' : hi' - lo' - 1 = hi - lo := by
      rcases hchoose with h | h
      · simp only [hlo'eq, hhi'eq, h, ↓reduceIte]; ring
      · have hne : i ≠ hi := by rw [h]; exact ne_of_lt hlh
        simp only [hlo'eq, hhi'eq, hne, ↓reduceIte]; ring
    have hk1 : 1 ≤ k := by
      have : (K : ℤ) = (⌊2 * R / G⌋₊ : ℤ) + 1 := by rw [hK]; push_cast; ring
      omega
    obtain ⟨h1, h2, h3, h4⟩ := ih lo' hi' x'' (k - 1) hlo' hhi' hlh' hx''t hvis'
      (hx''x.1.trans hxt) hvisR' (by omega) (by omega)
    rw [hlo'eq, hhi'eq] at h1 h2 h3 h4
    rw [rrLoopZ, ite_eq_left hcond, rrTargetsZ, ite_eq_left hcond]
    refine ⟨h1, h2, ?_, ?_⟩
    · have h3' : (rrTargetsZ cvp t bn a g τ2 f (if i = hi then lo else lo - 1)
          (if i = hi then hi + 1 else hi) x'').length + 1 ≤ k := by omega
      exact h3'
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨i, rfl, hR'⟩
      · exact h4 s hs
  · -- `ℓᵢ² ≥ ‖x‖²`: return `x`
    have hcond : ¬ (((i : ℚ) - a) ^ 2 * g + τ2 < ((x ⬝ᵥ x : ℤ) : ℚ)) :=
      fun h => hgo' (hcondiff.mp h)
    rw [rrLoopZ, ite_eq_right hcond, rrTargetsZ, ite_eq_right hcond]
    refine ⟨⟨hx, fun u hu => ?_⟩, hxt, by simp, by simp⟩
    obtain ⟨j, hj⟩ := hsplit u hu
    by_cases hjv : lo < j ∧ j < hi
    · exact hvis j hjv.1 hjv.2 u hj
    · have hj' : j ≤ lo ∨ hi ≤ j := by omega
      have h1 := hlayer j u hj
      have h2 := hfar j hj'
      push Not at hgo'
      have h3 : ((i : ℝ) - a) ^ 2 * G ^ 2 ≤ ((j : ℝ) - a) ^ 2 * G ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-! ## Lemma 4.7 -/

/-- The number of calls of Lemma 4.7: `h = 1 + ⌊2μ(Λ_n)/‖b*_n‖⌋`. -/
def rrCalls (B : Fin (r + 1) → Fin m → ℤ) : ℕ :=
  ⌊2 * coveringRadius (rowsE B) / ‖gramSchmidt ℝ (rowsE B) (Fin.last r)‖⌋₊ + 1

/-- The targets passed to `cvp` by `RankReduce`. -/
def rankReduceTargets (B : Fin (r + 1) → Fin m → ℤ) (cvp : (Fin m → ℤ) → (Fin m → ℤ))
    (t : Fin m → ℤ) : List (Fin m → ℤ) :=
  rrTargetsZ cvp t (B (Fin.last r)) (rrCenter B t)
    (gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r)) (rrTau2 B t) (rrFuel B)
    ⌊rrCenter B t⌋ (⌊rrCenter B t⌋ + 1) t

/-- `⌊y⌋ ≤ ⌊√⌈Q⌉⌋` when `y² ≤ Q`, `y ≥ 0`. -/
theorem floor_le_sqrt_ceil {y : ℝ} {Q : ℚ} (hy : 0 ≤ y) (h : y ^ 2 ≤ Q) :
    ⌊y⌋₊ ≤ Nat.sqrt ⌈Q⌉₊ := by
  rw [Nat.le_sqrt]
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h2 : (Q : ℝ) ≤ ((⌈Q⌉₊ : ℚ) : ℝ) := by exact_mod_cast Nat.le_ceil Q
  have h3 : ((⌊y⌋₊ * ⌊y⌋₊ : ℕ) : ℝ) ≤ ((⌈Q⌉₊ : ℕ) : ℝ) := by
    push_cast
    have : ((⌈Q⌉₊ : ℚ) : ℝ) = ((⌈Q⌉₊ : ℕ) : ℝ) := by push_cast; rfl
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]
  exact_mod_cast h3

/-- **[MV13, Lemma 4.7]** On input a basis `B_n` (`B`, linearly independent over `ℤ`), a target
vector `t`, and a function `cvp` that on input a vector `s` returns a shortest vector in
`s + L(B_{n−1})`, `RankReduce` finds a shortest vector in `t + L(B_n)` (at most as long as `t`),
making at most `h = 1 + ⌊2μ(Λ_n)/‖b*_n‖⌋` calls to `cvp` (`rankReduceTargets` lists them), each on
a target `t + i bₙ` with `(i + α)²‖b*_n‖² ≤ μ(Λ_n)²`, and at most `rrFuel B − 1` iterations
(the fuel never runs out). MV13's proof. -/
theorem lemma_4_7 {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {cvp : (Fin m → ℤ) → (Fin m → ℤ)}
    (hcvp : ∀ s, IsShortestIn (latOf (rowsE B ∘ Fin.castSucc)) (toE s) (toE (cvp s)))
    (t : Fin m → ℤ) :
    IsShortestIn (latOf (rowsE B)) (toE t) (toE (rankReduceZ B cvp t)) ∧
      ‖toE (rankReduceZ B cvp t)‖ ≤ ‖toE t‖ ∧
      (rankReduceTargets B cvp t).length ≤ rrCalls B ∧
      rrCalls B < rrFuel B ∧
      ∀ s ∈ rankReduceTargets B cvp t, ∃ i : ℤ, s = t + i • B (Fin.last r) ∧
        ((i : ℝ) - rrCenter B t) ^ 2 * ‖gramSchmidt ℝ (rowsE B) (Fin.last r)‖ ^ 2 ≤
          coveringRadius (rowsE B) ^ 2 := by
  have hb := linearIndependent_rowsE hB
  set b := rowsE B with hbdef
  -- the precomputed quantities
  obtain ⟨G, hGdef⟩ : ∃ G, G = ‖gramSchmidt ℝ b (Fin.last r)‖ := ⟨_, rfl⟩
  have hG : 0 < G := hGdef ▸ norm_pos_iff.mpr (gs_ne_zero hb _)
  have hg : ((gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r) : ℚ) : ℝ) = G ^ 2 := by
    rw [hGdef, norm_sq_gramSchmidt_rowsE]
  have ha : ((rrCenter B t : ℚ) : ℝ) = -gsc b (Fin.last r) (toE t) := by
    rw [hbdef, gsc_rowsE, rrCenter]; push_cast; ring
  have hτ : ((rrTau2 B t : ℚ) : ℝ) = ‖perp b (toE t)‖ ^ 2 := by
    rw [hbdef, norm_sq_perp_rowsE, rrTau2]
  have hμ0 := coveringRadius_nonneg hb
  obtain ⟨R, hRdef⟩ : ∃ R, R = min ‖toE t‖ (coveringRadius b) := ⟨_, rfl⟩
  have hR : 0 ≤ R := hRdef ▸ le_min (norm_nonneg _) hμ0
  have hRμ : R ≤ coveringRadius b := hRdef ▸ min_le_right _ _
  obtain ⟨K, hKdef⟩ : ∃ K, K = ⌊2 * R / G⌋₊ + 1 := ⟨_, rfl⟩
  have hlayer : ∀ (j : ℤ) (p : Euclidean m), p - (toE t + (j : ℝ) • toE (B (Fin.last r))) ∈
      latOf (b ∘ Fin.castSucc) →
      ((j : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 + ((rrTau2 B t : ℚ) : ℝ) ≤ ‖p‖ ^ 2 := by
    intro j p hp
    rw [ha, hτ, sub_neg_eq_add, hGdef]
    exact layer_norm_sq_ge hb hp
  have hsplit : ∀ u, u - toE t ∈ latOf b → ∃ j : ℤ,
      u - (toE t + (j : ℝ) • toE (B (Fin.last r))) ∈ latOf (b ∘ Fin.castSucc) := by
    intro u hu
    obtain ⟨j, hj⟩ := exists_layer b hu
    exact ⟨j, by rwa [sub_sub] at hj⟩
  have hgo : ∀ (lo hi : ℤ) (x : Fin m → ℤ), (lo : ℝ) ≤ (rrCenter B t : ℚ) →
      ((rrCenter B t : ℚ) : ℝ) ≤ hi →
      (∀ i : ℤ, lo < i → i < hi → ∀ p, p - (toE t + (i : ℝ) • toE (B (Fin.last r))) ∈
        latOf (b ∘ Fin.castSucc) → ‖toE x‖ ≤ ‖p‖) → ‖toE x‖ ≤ ‖toE t‖ →
      ((rrChooseQ (rrCenter B t) lo hi : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 +
        ((rrTau2 B t : ℚ) : ℝ) < ‖toE x‖ ^ 2 →
      ((rrChooseQ (rrCenter B t) lo hi : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 ≤ R ^ 2 := by
    intro lo hi x hlo hhi hvis hxt hgo'
    have hp0 : 0 ≤ ((rrTau2 B t : ℚ) : ℝ) := by rw [hτ]; positivity
    have hxt2 := pow_le_pow_left₀ (norm_nonneg _) hxt 2
    -- `≤ ‖t‖²`: `‖x‖ ≤ ‖t‖`
    have h1 : ((rrChooseQ (rrCenter B t) lo hi : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 ≤
        ‖toE t‖ ^ 2 := by linarith
    -- `≤ μ²`: otherwise the layer of a shortest vector was visited, and the loop stops
    have h2 : ((rrChooseQ (rrCenter B t) lo hi : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 ≤
        coveringRadius b ^ 2 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, humin⟩ := exists_shortest hb (toE t)
      have hu2 := norm_sq_le_coveringRadius hb humin
      rw [← hτ] at hu2
      obtain ⟨j, hj⟩ := hsplit u hu
      have hj1 := hlayer j u hj
      by_cases hjv : lo < j ∧ j < hi
      · have := hvis j hjv.1 hjv.2 u hj
        have := pow_le_pow_left₀ (norm_nonneg _) this 2
        linarith
      · have hloQ : (lo : ℚ) ≤ rrCenter B t := by exact_mod_cast hlo
        have hhiQ : rrCenter B t ≤ (hi : ℚ) := by exact_mod_cast hhi
        have hfar := rrChooseQ_far hloQ hhiQ (j := j) (by omega)
        have hfar' : ((rrChooseQ (rrCenter B t) lo hi : ℝ) - (rrCenter B t : ℚ)) ^ 2 ≤
            ((j : ℝ) - (rrCenter B t : ℚ)) ^ 2 := by exact_mod_cast hfar
        have : ((rrChooseQ (rrCenter B t) lo hi : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 ≤
            ((j : ℝ) - (rrCenter B t : ℚ)) ^ 2 * G ^ 2 :=
          mul_le_mul_of_nonneg_right hfar' (by positivity)
        linarith
    rw [hRdef]
    rcases min_cases ‖toE t‖ (coveringRadius b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  -- the calls: `K ≤ h`
  have hKh : K ≤ rrCalls B := by
    rw [hKdef, rrCalls, ← hbdef, ← hGdef]
    have : ⌊2 * R / G⌋₊ ≤ ⌊2 * coveringRadius b / G⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hG.le)
    omega
  -- the fuel suffices: `h < rrFuel B`, by `4μ² ≤ Σ ‖b*ᵢ‖²`
  have hhF : rrCalls B < rrFuel B := by
    rw [rrCalls, rrFuel, ← hbdef, ← hGdef]
    have hfl := floor_le_sqrt_ceil (y := 2 * coveringRadius b / G)
      (Q := (∑ i, gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) i) /
        gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r)) (by positivity) (by
      have hcov := coveringRadius_sq_le_rowsE hB
      rw [← hbdef] at hcov
      rw [div_pow, Rat.cast_div, hg]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    omega
  -- the loop from the initial state `lo = ⌊a⌋`, `hi = ⌊a⌋ + 1`, `x = t`
  have hfloor : ((⌊rrCenter B t⌋ : ℤ) : ℝ) ≤ (rrCenter B t : ℚ) := by
    exact_mod_cast Int.floor_le (rrCenter B t)
  have hceil : ((rrCenter B t : ℚ) : ℝ) ≤ ((⌊rrCenter B t⌋ + 1 : ℤ) : ℝ) := by
    exact_mod_cast (Int.lt_floor_add_one (rrCenter B t)).le
  obtain ⟨h1, h2, h3, h4⟩ := rrLoopZ_spec (latOf b) (latOf (b ∘ Fin.castSucc)) hcvp
    (latOf_castSucc_le b) (rowsE_mem_latOf B (Fin.last r)) hG hg hlayer hsplit hR hKdef hgo
    (rrFuel B) ⌊rrCenter B t⌋ (⌊rrCenter B t⌋ + 1) t K hfloor hceil (by omega) (by simp)
    (fun i h1 h2 => absurd h2 (by omega)) le_rfl (fun i h1 h2 => absurd h2 (by omega))
    (by ring) (by omega)
  refine ⟨h1, h2, h3.trans hKh, hhF, fun s hs => ?_⟩
  obtain ⟨i, hi, hiR⟩ := h4 s hs
  refine ⟨i, hi, ?_⟩
  rw [← hGdef]
  have hR2 : R ^ 2 ≤ coveringRadius b ^ 2 := pow_le_pow_left₀ hR hRμ 2
  linarith

end ShortestVectorLIP.MV13

end
