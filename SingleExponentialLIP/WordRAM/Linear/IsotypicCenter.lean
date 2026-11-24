import SingleExponentialLIP.WordRAM.Linear.IsotypicAlg

/-!
# The center of the algebra of Lemma 15 on the word RAM

Lemma 15 of the paper (*isotypic summands*) needs a basis of the center of `ℚ[gens]`. At Level F
(`Algorithm/Isotypic.lean`) this is `centerBasis gens`: the kernel (cslib-frontier's
`ratKernelBasis`, `kerOfFn`) of the linear commutator equations `[x, g] = 0` (`commFn`), in the
coordinates of the algebra basis `B = algBasis gens`, mapped back to matrices by `comb B`. This file
computes `centerBasis gens` on the word RAM (`IsoCenterW`), refining Level F exactly (same
matrices, same order), with the heights of all intermediate values. No numbered statement of the
paper is proved here.

## Level F

* `IsoAlg.words_algBasis`: the members of `algBasis gens` are words of length at most `d² + 1`.
* `IsoAlg.Scaled.sub`, `Scaled.scale`, `IsWord.scaled`: a word of length at most `L` is
  `Scaled A (D ^ L) (wordBound d D N L)`; the commutator `[b, g]` of a word `b` of length at most `L`
  with a generator is `Scaled (D ^ (L + 1)) (2 · wordBound d D N (L + 1))`
  (`scaled_commutator`), so its numerators and denominators are at most
  `2 ^ (wordBits d D N (L + 1) + 1)` (`commutator_num_den_le`).
* `IsoComm.tab_commFn`: the table of `commFn gens B` (the input of `kerOfFn` in `centerBasis`) is
  `IsoMat.tab (commFn gens B)`; its entry `(a d² + k, i)` is the entry `k` of the flattened
  commutator `B[i] g_a - g_a B[i]`.
* `IsoComm.centerBasis_eq`: `centerBasis gens` is `(IsoKer.vecs T).map (comb B)` for that table
  `T` (by definition).
* Heights, for generators with `IsoAlg.Scaled g D N` and `wbits d D N = wordBits d D N (d² + 2)`:
  `IsoComm.word_bound` (words of length at most `d² + 2`), `tab_commFn_bound` (the table, with
  `wbits + 1` bits), `vecs_entry_bound` (the kernel vectors, at most `stageEntryBound` by
  `rationalElim_entry_bounds`), and `ratBits_le_of_le`; `kerBound` and `centerBeta` collect them.

## Programs

* `IsoCommW` (135 registers; `IsoMatMulW` and `VecSubW` in the bank `0, …, 106`): the table of
  `commFn gens B`. Phase 1 computes the `|B| |gens|` flattened commutators (two products and a
  difference each) and stores their addresses in an array reserved at the frontier; phase 2 gathers
  the pointers of their entries into the table (row-major, `(a d² + k) |B| + i`).
* `IsoCombAllW` (121 registers; `LinComb` in the bank): the list of the matrices `comb B c` for
  the coefficient vectors `c` of a list (`MatListAt`), in order.
* `IsoCenterW` (186 registers): `IsoAlgBasisW`, `IsoCommW`, `IsoKerW` and `IsoCombAllW` in turn;
  `IsoCenterW.exec` leaves `centerBasis gens` in `res` (`MatListAt`), and `exec_rename`.

## Costs

With `β = 2 (b + 1)` for words of numerators and denominators at most `2 ^ b`:
`IsoCommW.time d nb ng b = nb ng (bodyTime d b + 2) + gatherTime d nb ng + 30` with
`bodyTime d b = 2 IsoMatMulW.time d β β + VecSubW.time (d²) β β + 40`, and
`IsoCommW.alloc d nb ng b = nb ng (1 + 2 IsoMatMulW.alloc d β β + VecSubW.alloc (d²) β β) +
ng d² nb + ng d² + d² + 2`. `IsoCombAllW.time d n m β = m (LinComb.time (d²) n β β + 17) + 15`
and `IsoCombAllW.alloc d n m β = 2 + m + m LinComb.alloc (d²) n β β + d²`. With `ng = |gens|`,
`nb = |algBasis gens|`, `m = |centerBasis gens|` and `b₂ = wbits d D N`:
`IsoCenterW.time d ng nb m D N = IsoAlgBasisW.time d ng b₂ + IsoCommW.time d nb ng b₂ +
IsoKerW.time (ng d²) nb (b₂ + 1) + IsoCombAllW.time d nb m (centerBeta d ng nb D N) + 40`, and
`IsoCenterW.alloc` is the sum of the four allocations.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm.Isotypic

/-! ### Level F: words of the algebra basis and heights of commutators -/

namespace IsoAlg

variable {d : ℕ}

/-- `algBasisAux` keeps words, `n` longer at most. -/
theorem words_algBasisAux (gens : List (Mat d)) (n : ℕ) {B : List (Mat d)} {L : ℕ}
    (hB : ∀ A ∈ B, IsWord gens L A) : ∀ A ∈ algBasisAux gens n B, IsWord gens (L + n) A := by
  induction n generalizing B L with
  | zero => intro A hA; simpa [algBasisAux] using hB A hA
  | succ n ih =>
    simp only [algBasisAux]
    split_ifs
    · exact fun A hA => (hB A hA).mono (by omega)
    · intro A hA
      have := ih (words_basisRound hB) A hA
      exact this.mono (by omega)

/-- **The algebra basis is made of words of length at most `d² + 1`.** -/
theorem words_algBasis (gens : List (Mat d)) :
    ∀ A ∈ algBasis gens, IsWord gens (d * d + 1) A := by
  intro A hA
  have := words_algBasisAux gens (d * d + 1) (words_start gens) A hA
  exact this.mono (by omega)

/-- The algebra basis is free. -/
theorem free_algBasis (gens : List (Mat d)) : Free (algBasis gens) :=
  free_algBasisAux gens _ free_start

/-- Raising the numerator bound. -/
theorem Scaled.mono {A : Mat d} {D N N' : ℕ} (h : Scaled A D N) (hN : N ≤ N') : Scaled A D N' :=
  fun i j => let ⟨z, hz, hzN⟩ := h i j; ⟨z, hz, hzN.trans hN⟩

/-- **Differences.** -/
theorem Scaled.sub {A B : Mat d} {D N₁ N₂ : ℕ} (hA : Scaled A D N₁) (hB : Scaled B D N₂) :
    Scaled (A - B) D (N₁ + N₂) := by
  intro i j
  obtain ⟨za, hza, hzaN⟩ := hA i j
  obtain ⟨zb, hzb, hzbN⟩ := hB i j
  refine ⟨za - zb, ?_, (Int.natAbs_sub_le _ _).trans (by omega)⟩
  rw [Matrix.sub_apply, mul_sub, hza, hzb]
  push_cast
  ring

/-- **Scaling the denominator.** -/
theorem Scaled.scale {A : Mat d} {D N : ℕ} (h : Scaled A D N) (k : ℕ) :
    Scaled A (D * k) (N * k) := by
  intro i j
  obtain ⟨z, hz, hzN⟩ := h i j
  refine ⟨z * k, ?_, ?_⟩
  · push_cast
    rw [← hz]
    ring
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ hzN

/-- **Words are scaled uniformly.** A word of length at most `L` is
`Scaled A (D ^ L) (wordBound d D N L)`. -/
theorem IsWord.scaled {gens : List (Mat d)} {L D N : ℕ} {A : Mat d} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, Scaled g D N) (h : IsWord gens L A) :
    Scaled A (D ^ L) (wordBound d D N L) := by
  obtain ⟨l, hl, hgs, rfl⟩ := h
  have hs := (scaled_prod fun g hg => hgen g (hgs g hg)).scale (D ^ (L - l.length))
  rw [← pow_add, Nat.add_sub_cancel' hl] at hs
  refine hs.mono ?_
  unfold wordBound
  have h₁ : d * N ≤ D * (d * N + 1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hD)
  have h₂ : D ≤ D * (d * N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc (d * N) ^ l.length * D ^ (L - l.length)
      ≤ (D * (d * N + 1)) ^ l.length * (D * (d * N + 1)) ^ (L - l.length) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₂ _)
    _ = (D * (d * N + 1)) ^ L := by rw [← pow_add, Nat.add_sub_cancel' hl]

/-- **Commutators with a generator.** -/
theorem scaled_commutator {gens : List (Mat d)} {L D N : ℕ} {b g : Mat d} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, Scaled g D N) (hb : IsWord gens L b) (hg : g ∈ gens) :
    Scaled (b * g - g * b) (D ^ (L + 1)) (2 * wordBound d D N (L + 1)) := by
  have hs := hb.scaled hD hgen
  have h₁ := hs.mul (hgen g hg)
  have h₂ := (hgen g hg).mul hs
  rw [show D * D ^ L = D ^ L * D by ring] at h₂
  have := h₁.sub h₂
  rw [← pow_succ] at this
  refine this.mono ?_
  have hW : d * wordBound d D N L * N ≤ wordBound d D N (L + 1) := by
    unfold wordBound
    rw [pow_succ]
    calc d * (D * (d * N + 1)) ^ L * N = (D * (d * N + 1)) ^ L * (d * N) := by ring
      _ ≤ (D * (d * N + 1)) ^ L * (D * (d * N + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hD))
  have hW' : d * N * wordBound d D N L ≤ wordBound d D N (L + 1) := by
    calc d * N * wordBound d D N L = d * wordBound d D N L * N := by ring
      _ ≤ _ := hW
  omega

/-- **Heights of commutators.** -/
theorem commutator_num_den_le {gens : List (Mat d)} {L D N : ℕ} {b g : Mat d} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, Scaled g D N) (hb : IsWord gens L b) (hg : g ∈ gens) (i j : Fin d) :
    ((b * g - g * b) i j).num.natAbs ≤ 2 ^ (wordBits d D N (L + 1) + 1) ∧
      ((b * g - g * b) i j).den ≤ 2 ^ (wordBits d D N (L + 1) + 1) := by
  obtain ⟨h₁, h₂⟩ := (scaled_commutator hD hgen hb hg).num_den_le (pow_pos hD _) i j
  have hW := wordBound_le d D N (L + 1)
  have hD' : D ^ (L + 1) ≤ wordBound d D N (L + 1) := by
    unfold wordBound
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _
  rw [pow_succ]
  constructor <;> omega

/-- A generator is a word of length one. -/
theorem IsWord.of_mem {gens : List (Mat d)} {g : Mat d} (hg : g ∈ gens) : IsWord gens 1 g :=
  ⟨[g], le_rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact hg, by simp⟩

/-- A generator times a word is a word. -/
theorem IsWord.gen_mul {gens : List (Mat d)} {L : ℕ} {A g : Mat d} (h : IsWord gens L A)
    (hg : g ∈ gens) : IsWord gens (L + 1) (g * A) := by
  obtain ⟨l, hl, hgs, rfl⟩ := h
  refine ⟨g :: l, by simp; omega, fun x hx => ?_, by simp⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hgs x hx

end IsoAlg

/-! ### Level F: the table of the commutator equations -/

namespace IsoComm

variable {d : ℕ}

/-- The table of `commFn gens B` is `IsoMat.tab (commFn gens B)` (by definition). -/
theorem centerBasis_eq (gens : List (Mat d)) :
    centerBasis gens = (IsoKer.vecs (IsoMat.tab (commFn gens (algBasis gens)))).map
      (comb (algBasis gens)) := rfl

/-- The entries of `commFn`: the entry `(a d² + k, i)` is the entry `k` of the flattened
commutator `B[i] g_a - g_a B[i]`. -/
theorem commFn_apply (gens B : List (Mat d)) (r : Fin (gens.length * (d * d)))
    (i : Fin B.length) :
    commFn gens B r i = flatEquiv d (B.get i * gens.get r.divNat - gens.get r.divNat * B.get i)
      r.modNat := by
  unfold commFn
  rw [finProdFinEquiv_symm_apply]

end IsoComm

/-! ### The commutator table -/

namespace IsoCommW

/-- The first matrix of `IsoMatMulW` (bank register `IsoMatMulW.pa`). -/
abbrev mmPa : Fin 136 := 90
/-- The second matrix of `IsoMatMulW` (bank register `IsoMatMulW.pb`). -/
abbrev mmPb : Fin 136 := 91
/-- The dimension of `IsoMatMulW` (bank register `IsoMatMulW.dd`). -/
abbrev mmDd : Fin 136 := 92
/-- The radix of `IsoMatMulW` (bank register `IsoMatMulW.beta`). -/
abbrev mmBeta : Fin 136 := 93
/-- The half width of `IsoMatMulW` (bank register `IsoMatMulW.half`). -/
abbrev mmHalf : Fin 136 := 94
/-- The frontier of `IsoMatMulW` (bank register `IsoMatMulW.frontier`). -/
abbrev mmFrontier : Fin 136 := 95
/-- The result of `IsoMatMulW` (bank register `IsoMatMulW.res`). -/
abbrev mmRes : Fin 136 := 96
/-- The first vector of `VecSubW` (bank register `VecSubW.pa`). -/
abbrev vsPa : Fin 136 := 77
/-- The second vector of `VecSubW` (bank register `VecSubW.pb`). -/
abbrev vsPb : Fin 136 := 78
/-- The radix of `VecSubW` (bank register `VecSubW.beta`). -/
abbrev vsBeta : Fin 136 := 79
/-- The half width of `VecSubW` (bank register `VecSubW.half`). -/
abbrev vsHalf : Fin 136 := 80
/-- The frontier of `VecSubW` (bank register `VecSubW.frontier`). -/
abbrev vsFrontier : Fin 136 := 81
/-- The result of `VecSubW` (bank register `VecSubW.res`). -/
abbrev vsRes : Fin 136 := 82
/-- The address of the list of generators (preserved). -/
abbrev pg : Fin 136 := 107
/-- The address of the list `B` (preserved). -/
abbrev pb : Fin 136 := 108
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 136 := 109
/-- The radix (preserved). -/
abbrev beta : Fin 136 := 110
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 136 := 111
/-- The frontier. -/
abbrev frontier : Fin 136 := 112
/-- The result: the address of the table. -/
abbrev res : Fin 136 := 113
/-- The number of generators. -/
abbrev ng : Fin 136 := 114
/-- The length of `B`. -/
abbrev nb : Fin 136 := 115
/-- The number `|B| |gens|` of commutators. -/
abbrev tot : Fin 136 := 116
/-- The commutator index `e = i |gens| + a`. -/
abbrev e : Fin 136 := 117
/-- The index `i` in `B`. -/
abbrev ii : Fin 136 := 118
/-- The index `a` of the generator. -/
abbrev aa : Fin 136 := 119
/-- Scratch. -/
abbrev t : Fin 136 := 120
/-- The address of the array of commutators. -/
abbrev slot : Fin 136 := 121
/-- The address of `B[i] g_a`. -/
abbrev p1 : Fin 136 := 122
/-- The address of `g_a B[i]`. -/
abbrev p2 : Fin 136 := 123
/-- The address of `B[i]`. -/
abbrev pbi : Fin 136 := 124
/-- The address of `g_a`. -/
abbrev pga : Fin 136 := 125
/-- Constant one. -/
abbrev one : Fin 136 := 126
/-- Constant two. -/
abbrev two : Fin 136 := 127
/-- `d²`. -/
abbrev dsq : Fin 136 := 128
/-- The number `|gens| d²` of rows of the table. -/
abbrev rows : Fin 136 := 129
/-- The index of the gathering loop. -/
abbrev idx : Fin 136 := 130
/-- The row `r = idx / |B|`. -/
abbrev rr : Fin 136 := 131
/-- The entry `k = r % d²` of the commutator. -/
abbrev kk : Fin 136 := 132
/-- Scratch. -/
abbrev s : Fin 136 := 133
/-- The gathered pointer. -/
abbrev cv : Fin 136 := 134
/-- The number of entries `rows |B|` of the table. -/
abbrev tot2 : Fin 136 := 135

/-- Commutator `e`: `B[i] g_a - g_a B[i]` (two products and a difference), stored in the array. -/
def body1 : Code .standard 136 := ram[
  ii ← e / ng; aa ← e % ng;
  t ← pb + two; t ← t + ii; pbi ← *t;
  t ← pg + two; t ← t + aa; pga ← *t;
  mmPa ← pbi; mmPb ← pga; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  p1 ← mmRes; frontier ← mmFrontier;
  mmPa ← pga; mmPb ← pbi; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  p2 ← mmRes; frontier ← mmFrontier;
  vsPa ← p1; vsPb ← p2; vsBeta ← beta; vsHalf ← half; vsFrontier ← frontier;
  ⟪VecSubW.program.rename (natBank (by norm_num))⟫;
  t ← vsRes; frontier ← vsFrontier;
  s ← slot + e; *s ← t; e ← e + one ]

/-- Table entry `idx = r |B| + i`: the pointer of the entry `k = r % d²` of the commutator
`i |gens| + r / d²`. -/
def body2 : Code .standard 136 := ram[
  rr ← idx / nb; ii ← idx % nb; aa ← rr / dsq; kk ← rr % dsq;
  t ← ii * ng; t ← t + aa; t ← slot + t; cv ← *t; cv ← cv + one; cv ← cv + kk; cv ← *cv;
  s ← res + two; s ← s + idx; *s ← cv; idx ← idx + one ]

/-- **The table of the commutator equations** `commFn gens B`: the commutators (phase 1), then the
table (phase 2). -/
def program : Code .standard 136 := ram[
  one ← #1; two ← #2; ng ← *pg; nb ← *pb; tot ← nb * ng; slot ← frontier;
  frontier ← frontier + tot; e ← #0;
  while e < tot do [ ⟪body1⟫ ];
  dsq ← dd * dd; rows ← ng * dsq; res ← frontier; *res ← rows; t ← res + one; *t ← nb;
  tot2 ← rows * nb; s ← res + two; frontier ← s + tot2; idx ← #0;
  while idx < tot2 do [ ⟪body2⟫ ] ]

/-- The instruction bound of a commutator. -/
def bodyTime (d b : ℕ) : ℕ :=
  2 * IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) +
    VecSubW.time (d * d) (2 * (b + 1)) (2 * (b + 1)) + 40

/-- The cells allocated by a commutator. -/
def bodyAlloc (d b : ℕ) : ℕ :=
  2 * IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) +
    VecSubW.alloc (d * d) (2 * (b + 1)) (2 * (b + 1))

/-- The instruction bound, for `nb` matrices and `ng` generators. -/
def time (d nb ng b : ℕ) : ℕ :=
  nb * ng * (bodyTime d b + 2) + ng * (d * d) * nb * 18 + 30

/-- The cells allocated at the frontier. -/
def alloc (d nb ng b : ℕ) : ℕ :=
  nb * ng * (1 + bodyAlloc d b) + ng * (d * d) * nb + ng * (d * d) + d * d + 2

/-- The registers written by phase 1. -/
def loop1Regs : List (Fin 136) := [frontier, e, ii, aa, t, p1, p2, pbi, pga, s]

/-- The commutator `B[i] g_a - g_a B[i]` of index `e = i |gens| + a`. -/
def comm {d : ℕ} (gens B : List (Mat d)) (e : ℕ) : Mat d :=
  B.getD (e / gens.length) 0 * gens.getD (e % gens.length) 0 -
    gens.getD (e % gens.length) 0 * B.getD (e / gens.length) 0

/-- The invariant of phase 1 after `e₀` commutators, for the array at `f` of `T` cells. -/
def Inv1 (w : ℕ) {d : ℕ} (gens B : List (Mat d)) (f T E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 136)
    (e₀ : ℕ) (y : Data 136) : Prop :=
  (∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → y.regs q = x₀.regs q) ∧
    f + T ≤ y.regs frontier ∧ y.regs frontier ≤ f + T + e₀ * E ∧ (∀ a < f, y.mem a = M₀ a) ∧
    ∀ e' < e₀, VecAbove w y.mem (y.mem (f + e')) (flatEquiv d (comm gens B e')) (f + T)
      (y.regs frontier)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 136} (hq : 107 ≤ q.val) :
    q ≠ mmPa ∧ q ≠ mmPb ∧ q ≠ mmDd ∧ q ≠ mmBeta ∧ q ≠ mmHalf ∧ q ≠ mmFrontier ∧ q ≠ vsPa ∧
      q ≠ vsPb ∧ q ≠ vsBeta ∧ q ≠ vsHalf ∧ q ≠ vsFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The output of `VecSubW` lies above its frontier. -/
theorem vecAbove_of_sub {w : ℕ} {m : ℕ → ℕ} {f F n : ℕ} {v : Fin n → ℚ}
    (hv : VecAt w m f v F)
    (hent : ∀ i : Fin n, f + n + 1 ≤ m (f + 1 + i) ∧ m (f + 1 + i) + 2 ≤ m (m (f + 1 + i)) ∧
      m (f + 1 + i) + 2 ≤ m (m (f + 1 + i) + 1)) :
    VecAbove w m f v f F :=
  ⟨le_rfl, hv, fun i => ⟨by have := (hent i).1; omega, by have := (hent i).2.1; omega,
    by have := (hent i).2.2; omega⟩⟩

set_option maxHeartbeats 1000000 in
/-- **One commutator.** -/
theorem body1_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {gens B : List (Mat d)} {b f pG pB : ℕ}
    {M₀ : ℕ → ℕ} {x₀ : Data 136}
    (hG : IsoMat.MatListAt w M₀ pG gens f) (hB : IsoMat.MatListAt w M₀ pB B f)
    (hbitsB : ∀ A ∈ B, ∀ i j, (A i j).num.natAbs ≤ 2 ^ b ∧ (A i j).den ≤ 2 ^ b)
    (hbitsG : ∀ g ∈ gens, ∀ i j, (g i j).num.natAbs ≤ 2 ^ b ∧ (g i j).den ≤ 2 ^ b)
    (hbitsP : ∀ A ∈ B, ∀ g ∈ gens, ∀ i j, ((A * g) i j).num.natAbs ≤ 2 ^ b ∧
      ((A * g) i j).den ≤ 2 ^ b ∧ ((g * A) i j).num.natAbs ≤ 2 ^ b ∧ ((g * A) i j).den ≤ 2 ^ b)
    (hx₀pg : x₀.regs pg = pG) (hx₀pb : x₀.regs pb = pB) (hx₀dd : x₀.regs dd = d)
    (hx₀β : x₀.regs beta = radix w) (hx₀h : x₀.regs half = w / 2)
    (hx₀ng : x₀.regs ng = gens.length) (hx₀one : x₀.regs one = 1) (hx₀two : x₀.regs two = 2)
    (hx₀slot : x₀.regs slot = f)
    (hfit : Fits w (f + alloc d B.length gens.length b))
    (y : Data 136)
    (hy : Inv1 w gens B f (B.length * gens.length) (bodyAlloc d b) M₀ x₀ (y.regs e) y)
    (hlt : y.regs e < B.length * gens.length) :
    ∃ z, ExecWithin w body1 y z (bodyTime d b) ∧
      Inv1 w gens B f (B.length * gens.length) (bodyAlloc d b) M₀ x₀ (y.regs e + 1) z ∧
      z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hfz, hF₀, hF₁, hyM, hdone⟩ := hy
  obtain ⟨F, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀ hF₁ hdone
  have k : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → y.regs q = x₀.regs q := hfz
  have r_pg : y.regs pg = pG := (k pg (by decide) (by decide)).trans hx₀pg
  have r_pb : y.regs pb = pB := (k pb (by decide) (by decide)).trans hx₀pb
  have r_dd : y.regs dd = d := (k dd (by decide) (by decide)).trans hx₀dd
  have r_β : y.regs beta = radix w := (k beta (by decide) (by decide)).trans hx₀β
  have r_h : y.regs half = w / 2 := (k half (by decide) (by decide)).trans hx₀h
  have r_ng : y.regs ng = gens.length := (k ng (by decide) (by decide)).trans hx₀ng
  have r_one : y.regs one = 1 := (k one (by decide) (by decide)).trans hx₀one
  have r_two : y.regs two = 2 := (k two (by decide) (by decide)).trans hx₀two
  have r_slot : y.regs slot = f := (k slot (by decide) (by decide)).trans hx₀slot
  have hng : 0 < gens.length := by
    rcases Nat.eq_zero_or_pos gens.length with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hi : e₀ / gens.length < B.length := by rw [Nat.div_lt_iff_lt_mul hng]; exact hlt
  have ha : e₀ % gens.length < gens.length := Nat.mod_lt _ hng
  obtain ⟨hGl, hGn⟩ := IsoRoundW.matListAt_lt hG
  obtain ⟨hBl, hBn⟩ := IsoRoundW.matListAt_lt hB
  have hvB := IsoRoundW.matListAt_vec hB hi
  have hvG := IsoRoundW.matListAt_vec hG ha
  set Bi := B[e₀ / gens.length] with hBi
  set ga := gens[e₀ % gens.length] with hga
  have hsB := fun i j => IsoAlg.ratBits_le_of_two_pow hw (hbitsB Bi (List.getElem_mem _) i j)
  have hsG := fun i j => IsoAlg.ratBits_le_of_two_pow hw (hbitsG ga (List.getElem_mem _) i j)
  have hP := hbitsP Bi (List.getElem_mem _) ga (List.getElem_mem _)
  have hsP₁ := fun i j => IsoAlg.ratBits_le_of_two_pow hw ⟨(hP i j).1, (hP i j).2.1⟩
  have hsP₂ := fun i j => IsoAlg.ratBits_le_of_two_pow hw ⟨(hP i j).2.2.1, (hP i j).2.2.2⟩
  have hcomm : comm gens B e₀ = Bi * ga - ga * Bi := by
    unfold comm; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ha]
  have hal : alloc d B.length gens.length b =
      B.length * gens.length * (1 + bodyAlloc d b) + gens.length * (d * d) * B.length +
        gens.length * (d * d) + d * d + 2 := rfl
  have hba : bodyAlloc d b = 2 * IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) +
      VecSubW.alloc (d * d) (2 * (b + 1)) (2 * (b + 1)) := rfl
  have hbt : bodyTime d b = 2 * IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) +
      VecSubW.time (d * d) (2 * (b + 1)) (2 * (b + 1)) + 40 := rfl
  have hle : (e₀ + 1) * bodyAlloc d b ≤ B.length * gens.length * bodyAlloc d b :=
    Nat.mul_le_mul_right _ hlt
  have hstep : (e₀ + 1) * bodyAlloc d b = e₀ * bodyAlloc d b + bodyAlloc d b := Nat.succ_mul _ _
  have hdist : B.length * gens.length * (1 + bodyAlloc d b) =
      B.length * gens.length + B.length * gens.length * bodyAlloc d b := by ring
  have hf₁ : Fits w (e₀ / gens.length) := hfit.of_le (by
    have := Nat.div_le_self e₀ gens.length; omega)
  have hf₂ : Fits w (e₀ % gens.length) := hfit.of_le (by omega)
  have hf₃ : Fits w (pB + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (pB + 2 + e₀ / gens.length) := hfit.of_le (by omega)
  have hf₅ : Fits w (pG + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (pG + 2 + e₀ % gens.length) := hfit.of_le (by omega)
  have hrdB : y.mem (pB + 2 + e₀ / gens.length) = M₀ (pB + 2 + e₀ / gens.length) :=
    hyM _ (by omega)
  have hrdG : y.mem (pG + 2 + e₀ % gens.length) = M₀ (pG + 2 + e₀ % gens.length) :=
    hyM _ (by omega)
  have hfF : f ≤ F := by omega
  unfold body1
  wram_exec [he, r_ng, r_pb, r_two, hrdB, r_pg, hrdG, r_dd, r_β, r_h, hFy]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  -- `B[i] g_a`
  wram_call (IsoMatMulW.exec hw (x₁.comap (natBank (k := 107) (n := 136) (by norm_num)))
    (A := Bi) (B := ga) (f := F) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₁.regs mmBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs mmHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs mmFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs mmDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs mmPa) _ F; rw [em₁]; subst hx₁; wram_simp
        exact (hvB.mono_mem fun a ha => hyM a ha).mono hfF)
    (by show VecAt w x₁.mem (x₁.regs mmPb) _ F; rw [em₁]; subst hx₁; wram_simp
        exact (hvG.mono_mem fun a ha => hyM a ha).mono hfF)
    (fun i j => (hsB i j).1) (fun i j => (hsB i j).2) (fun i j => (hsG i j).1)
    (fun i j => (hsG i j).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs mmRes = F := hres₁
  obtain ⟨F₁, hF₁def⟩ : ∃ F', y₁.regs mmFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAbove w y₁.mem F (flatEquiv d (Bi * ga)) F F₁ := hF₁def ▸ hV₁
  have hlo₁' : F ≤ F₁ := hF₁def ▸ hlo₁
  have hhi₁' : F₁ ≤ F + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) := hF₁def ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 136, 107 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → y₁.regs q = x₀.regs q :=
    fun q hq hS => by
      have hS' := hS
      simp only [loop1Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS'
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := bank_ne hq
      rw [g₁ q hq]; subst hx₁; wram_simp; exact k q hq hS
  have k₁pbi : y₁.regs pbi = M₀ (pB + 2 + e₀ / gens.length) := by
    rw [g₁ pbi (by decide)]; subst hx₁; wram_simp
  have k₁pga : y₁.regs pga = M₀ (pG + 2 + e₀ % gens.length) := by
    rw [g₁ pga (by decide)]; subst hx₁; wram_simp
  have k₁dd : y₁.regs dd = d := (k₁ dd (by decide) (by decide)).trans hx₀dd
  have k₁β : y₁.regs beta = radix w := (k₁ beta (by decide) (by decide)).trans hx₀β
  have k₁h : y₁.regs half = w / 2 := (k₁ half (by decide) (by decide)).trans hx₀h
  -- `g_a B[i]`
  wram_exec [hr₁, hF₁def, k₁pbi, k₁pga, k₁dd, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoMatMulW.exec hw (x₂.comap (natBank (k := 107) (n := 136) (by norm_num)))
    (A := ga) (B := Bi) (f := F₁) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₂.regs mmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mmFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs mmDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs mmPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hvG.mono_mem fun a ha => by rw [hm₁ a (by omega), hyM a ha]).mono (by omega))
    (by show VecAt w x₂.mem (x₂.regs mmPb) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hvB.mono_mem fun a ha => by rw [hm₁ a (by omega), hyM a ha]).mono (by omega))
    (fun i j => (hsG i j).1) (fun i j => (hsG i j).2) (fun i j => (hsB i j).1)
    (fun i j => (hsB i j).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mmRes = F₁ := hres₂
  obtain ⟨F₂, hF₂def⟩ : ∃ F', y₂.regs mmFrontier = F' := ⟨_, rfl⟩
  have hV₂' : VecAbove w y₂.mem F₁ (flatEquiv d (ga * Bi)) F₁ F₂ := hF₂def ▸ hV₂
  have hlo₂' : F₁ ≤ F₂ := hF₂def ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) := hF₂def ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 136, 107 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → q ≠ p1 → y₂.regs q = x₀.regs q :=
    fun q hq hS h₁ => by
      have hS' := hS
      simp only [loop1Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS'
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq hS
  have k₂p1 : y₂.regs p1 = F := by rw [g₂ p1 (by decide)]; subst hx₂; wram_simp [hr₁]
  have k₂β : y₂.regs beta = radix w := (k₂ beta (by decide) (by decide) (by decide)).trans hx₀β
  have k₂h : y₂.regs half = w / 2 := (k₂ half (by decide) (by decide) (by decide)).trans hx₀h
  -- the difference
  wram_exec [hr₂, hF₂def, k₂p1, k₂β, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (VecSubW.exec hw (x₃.comap (natBank (k := 89) (n := 136) (by norm_num)))
    (u := flatEquiv d (Bi * ga)) (v := flatEquiv d (ga * Bi)) (f := F₂)
    (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₃.regs vsBeta = radix w; subst hx₃; wram_simp [k₂β])
    (by show x₃.regs vsHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs vsFrontier = F₂; subst hx₃; wram_simp [hF₂def])
    (by show VecAt w x₃.mem (x₃.regs vsPa) _ F₂; rw [em₃]; subst hx₃; wram_simp [k₂p1]
        exact (hV₁'.2.1.mono_mem fun a ha => hm₂ a ha).mono hlo₂')
    (by show VecAt w x₃.mem (x₃.regs vsPb) _ F₂; rw [em₃]; subst hx₃; wram_simp [hr₂]
        exact hV₂'.2.1)
    (fun e' => by rw [IsoMat.flat_apply']; exact (hsP₁ _ _).1)
    (fun e' => by rw [IsoMat.flat_apply']; exact (hsP₁ _ _).2)
    (fun e' => by rw [IsoMat.flat_apply']; exact (hsP₂ _ _).1)
    (fun e' => by rw [IsoMat.flat_apply']; exact (hsP₂ _ _).2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃
      ⟨⟨hres₃, hV₃, hent₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs vsRes = F₂ := hres₃
  obtain ⟨F₃, hF₃def⟩ : ∃ F', y₃.regs vsFrontier = F' := ⟨_, rfl⟩
  have hV₃' : VecAbove w y₃.mem F₂ (flatEquiv d (comm gens B e₀)) F₂ F₃ := by
    rw [hcomm, map_sub]
    exact vecAbove_of_sub (hF₃def ▸ hV₃) hent₃
  have hhi₃' : F₃ ≤ F₂ + VecSubW.alloc (d * d) (2 * (b + 1)) (2 * (b + 1)) := hF₃def ▸ hhi₃
  have hlo₃' : F₂ ≤ F₃ := by have := hV₃'.2.1.1; omega
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 136, 89 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have k₃ : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → q ≠ p1 → q ≠ p2 →
      y₃.regs q = x₀.regs q := fun q hq hS h₁ h₂ => by
    have hS' := hS
    simp only [loop1Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS'
    obtain ⟨-, -, -, -, -, -, c₇, c₈, c₉, c₁₀, c₁₁⟩ := bank_ne hq
    rw [g₃ q (by omega)]; subst hx₃; wram_simp; exact k₂ q hq hS h₁
  have k₃slot : y₃.regs slot = f :=
    (k₃ slot (by decide) (by decide) (by decide) (by decide)).trans hx₀slot
  have k₃one : y₃.regs one = 1 :=
    (k₃ one (by decide) (by decide) (by decide) (by decide)).trans hx₀one
  have k₃e : y₃.regs e = e₀ := by
    rw [g₃ e (by decide)]; subst hx₃; wram_simp; rw [g₂ e (by decide)]; subst hx₂; wram_simp
    rw [g₁ e (by decide)]; subst hx₁; wram_simp [he]
  have hfs : Fits w (f + e₀) := hfit.of_le (by omega)
  have hfe : Fits w (e₀ + 1) := hfit.of_le (by omega)
  have hmall : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  wram_exec [hr₃, hF₃def, k₃slot, k₃one, k₃e]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmall a (by omega), hyM a ha], fun e' he' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loop1Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS'
    wram_simp; exact k₃ q hq hS b₆ b₇
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · have hV := hdone e' he''
      have hcell := hV.1
      wram_simp
      rw [hmall _ (by omega)]
      exact ((hV.mono_mem fun a ha => hmall a ha).mono (by omega)).update_of_lt (by omega)
    · subst he''
      wram_simp
      exact (hV₃'.anti (by omega)).update_of_lt (by omega)

/-- The registers written by phase 2. -/
def loop2Regs : List (Fin 136) := [rr, ii, aa, kk, t, cv, s, idx]

/-- The invariant of phase 2 after `j₀` entries, for the table at `R` and the pointers `ptr`. -/
def Inv2 (x₁ : Data 136) (R : ℕ) (ptr : ℕ → ℕ) (j₀ : ℕ) (y : Data 136) : Prop :=
  (∀ q : Fin 136, 107 ≤ q.val → q ∉ loop2Regs → y.regs q = x₁.regs q) ∧
    (∀ j < j₀, y.mem (R + 2 + j) = ptr j) ∧
    (∀ a, ¬(R + 2 ≤ a ∧ a < R + 2 + j₀) → y.mem a = x₁.mem a)

/-- The pointer of the table entry `j = r |B| + i`. -/
def gptr (m : ℕ → ℕ) (f nb ng dsq j : ℕ) : ℕ :=
  m (m (f + ((j % nb) * ng + (j / nb) / dsq)) + 1 + (j / nb) % dsq)

/-- **One table entry.** -/
theorem body2_step {w : ℕ} {x₁ : Data 136} {f R NB NG DSQ N : ℕ}
    (hx₁nb : x₁.regs nb = NB) (hx₁ng : x₁.regs ng = NG) (hx₁dsq : x₁.regs dsq = DSQ)
    (hx₁slot : x₁.regs slot = f) (hx₁res : x₁.regs res = R) (hx₁one : x₁.regs one = 1)
    (hx₁two : x₁.regs two = 2)
    (hadr : ∀ j < N, f + ((j % NB) * NG + (j / NB) / DSQ) < R ∧
      x₁.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) + 1 + (j / NB) % DSQ < R)
    (hfit : Fits w (R + 2 + N)) (y : Data 136)
    (hy : Inv2 x₁ R (gptr x₁.mem f NB NG DSQ) (y.regs idx) y) (hlt : y.regs idx < N) :
    ∃ z, ExecWithin w body2 y z 15 ∧ Inv2 x₁ R (gptr x₁.mem f NB NG DSQ) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ v, y.regs idx = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  obtain ⟨ha₁, ha₂⟩ := hadr j hlt
  have r : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop2Regs → y.regs q = x₁.regs q := hregs
  have r_nb : y.regs nb = NB := (r nb (by decide) (by decide)).trans hx₁nb
  have r_ng : y.regs ng = NG := (r ng (by decide) (by decide)).trans hx₁ng
  have r_dsq : y.regs dsq = DSQ := (r dsq (by decide) (by decide)).trans hx₁dsq
  have r_slot : y.regs slot = f := (r slot (by decide) (by decide)).trans hx₁slot
  have r_res : y.regs res = R := (r res (by decide) (by decide)).trans hx₁res
  have r_one : y.regs one = 1 := (r one (by decide) (by decide)).trans hx₁one
  have r_two : y.regs two = 2 := (r two (by decide) (by decide)).trans hx₁two
  have c₁ : y.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) =
      x₁.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) := hrest _ (by omega)
  have c₂ : y.mem (x₁.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) + 1 + (j / NB) % DSQ) =
      x₁.mem (x₁.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) + 1 + (j / NB) % DSQ) :=
    hrest _ (by omega)
  have hRf : Fits w R := hfit.of_le (by omega)
  have hf₁ : Fits w (j / NB) := hfit.of_le (by have := Nat.div_le_self j NB; omega)
  have hf₂ : Fits w (j % NB) := hfit.of_le (by have := Nat.mod_le j NB; omega)
  have hf₃ : Fits w ((j / NB) / DSQ) := hf₁.of_le (Nat.div_le_self _ _)
  have hf₄ : Fits w ((j / NB) % DSQ) := hf₁.of_le (Nat.mod_le _ _)
  have hf₇ : Fits w (f + ((j % NB) * NG + (j / NB) / DSQ)) := hRf.of_le (le_of_lt ha₁)
  have hf₆ : Fits w ((j % NB) * NG + (j / NB) / DSQ) := hf₇.of_le (Nat.le_add_left _ _)
  have hf₅ : Fits w ((j % NB) * NG) := hf₆.of_le (Nat.le_add_right _ _)
  have hf₈ : Fits w (x₁.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) + 1) := hRf.of_le (by omega)
  have hf₉ : Fits w (x₁.mem (f + ((j % NB) * NG + (j / NB) / DSQ)) + 1 + (j / NB) % DSQ) :=
    hRf.of_le (by omega)
  have hf₁₀ : Fits w (R + 2) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (R + 2 + j) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := gptr x₁.mem f NB NG DSQ) hpre hrest rfl
  unfold body2
  wram_exec [hj, r_nb, r_dsq, r_ng, r_slot, c₁, r_one, c₂, r_res, r_two]
  refine ⟨⟨fun q hq hS => ?_, hc', hr'⟩, by wram_simp⟩
  have hS' := hS
  simp only [loop2Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
  wram_simp
  exact r q hq hS

/-- The commutator of index `i |gens| + a`. -/
theorem comm_eq {d : ℕ} (gens B : List (Mat d)) {i a : ℕ} (hi : i < B.length)
    (ha : a < gens.length) :
    comm gens B (i * gens.length + a) = B[i] * gens[a] - gens[a] * B[i] := by
  obtain ⟨h₁, h₂⟩ := IsoMat.div_mod_idx (D := gens.length) (a := i) ha
  unfold comm
  rw [h₁, h₂, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ ha]

/-- The entries of the table of `commFn` through the commutators. -/
theorem tab_commFn_entry {d : ℕ} (gens B : List (Mat d)) {r i : ℕ}
    (hr : r < gens.length * (d * d)) (hi : i < B.length) :
    (IsoMat.tab (commFn gens B)).entry r i =
      flatEquiv d (comm gens B (i * gens.length + r / (d * d)))
        ⟨r % (d * d), Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos (d * d) with h | h
          · rw [h, Nat.mul_zero] at hr; omega
          · exact h)⟩ := by
  have hdd : 0 < d * d := by
    rcases Nat.eq_zero_or_pos (d * d) with h | h
    · rw [h, Nat.mul_zero] at hr; omega
    · exact h
  have ha : r / (d * d) < gens.length := by rw [Nat.div_lt_iff_lt_mul hdd]; exact hr
  rw [IsoMat.tab_entry _ hr hi, IsoComm.commFn_apply, comm_eq gens B hi ha]
  have hdn : (⟨r, hr⟩ : Fin (gens.length * (d * d))).divNat = ⟨r / (d * d), ha⟩ :=
    Fin.ext (Fin.coe_divNat _)
  have hmd : (⟨r, hr⟩ : Fin (gens.length * (d * d))).modNat = ⟨r % (d * d), Nat.mod_lt _ hdd⟩ :=
    Fin.ext (Fin.coe_modNat _)
  rw [hdn, hmd]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The commutator table on the word RAM.** For lists `gens` and `B` of `d × d` matrices at `pg`
and `pb` (`MatListAt`) below the frontier `f`, `d` in `dd`, the radix in `beta` and `w / 2` in
`half`, with the entries of the matrices of `B`, of the generators and of the products `B[i] g`,
`g B[i]` having numerators and denominators at most `2 ^ b`, the program writes the rational table
`IsoMat.tab (commFn gens B)` (the input of `kerOfFn` in `centerBasis`) at the address in `res`, at
or above `f`, within `time d |B| |gens| b` instructions and `alloc d |B| |gens| b` cells. Memory
below `f`, the radix, `half`, `pg`, `pb` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {d : ℕ} {gens B : List (Mat d)} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs pg) gens f)
    (hB : IsoMat.MatListAt w x.mem (x.regs pb) B f)
    (hbitsB : ∀ A ∈ B, ∀ i j, (A i j).num.natAbs ≤ 2 ^ b ∧ (A i j).den ≤ 2 ^ b)
    (hbitsG : ∀ g ∈ gens, ∀ i j, (g i j).num.natAbs ≤ 2 ^ b ∧ (g i j).den ≤ 2 ^ b)
    (hbitsP : ∀ A ∈ B, ∀ g ∈ gens, ∀ i j, ((A * g) i j).num.natAbs ≤ 2 ^ b ∧
      ((A * g) i j).den ≤ 2 ^ b ∧ ((g * A) i j).num.natAbs ≤ 2 ^ b ∧ ((g * A) i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d B.length gens.length b)) :
    ∃ y, ExecWithin w program x y (time d B.length gens.length b) ∧ f ≤ y.regs res ∧
      RatTableAt w y.mem (y.regs res) (IsoMat.tab (commFn gens B)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d B.length gens.length b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pg = x.regs pg ∧ y.regs pb = x.regs pb ∧ y.regs dd = d := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpG] at hG ⊢
  rw [hpB] at hB ⊢
  obtain ⟨hGl, hGn⟩ := IsoRoundW.matListAt_lt hG
  obtain ⟨hBl, hBn⟩ := IsoRoundW.matListAt_lt hB
  set T := B.length * gens.length with hT
  set N₂ := gens.length * (d * d) * B.length with hN₂
  have hal : alloc d B.length gens.length b =
      T * (1 + bodyAlloc d b) + N₂ + gens.length * (d * d) + d * d + 2 := rfl
  have hdist : T * (1 + bodyAlloc d b) = T + T * bodyAlloc d b := by ring
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfT : Fits w (f + T) := hfit.of_le (by omega)
  have hTf : Fits w T := hfit.of_le (by omega)
  unfold program
  wram_exec [hpG, hpB, hGn, hBn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs e = 0 ∧ x₀.regs tot = T ∧ x₀.regs slot = f ∧ x₀.regs frontier = f + T ∧
      x₀.regs pg = pG ∧ x₀.regs pb = pB ∧ x₀.regs dd = d ∧ x₀.regs beta = radix w ∧
      x₀.regs half = w / 2 ∧ x₀.regs ng = gens.length ∧ x₀.regs nb = B.length ∧
      x₀.regs one = 1 ∧ x₀.regs two = 2 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hpG, hpB, hGn, hBn, hf, hdd, hbeta, hhalf, ← hT]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃⟩ := e
  have hI1 : Inv1 w gens B f T (bodyAlloc d b) x.mem x₀ (x₀.regs e) x₀ := by
    rw [e₁]
    exact ⟨fun _ _ _ => rfl, by rw [e₄], by rw [e₄]; omega, fun a _ => by rw [em₀],
      fun e' he' => absurd he' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI1', -⟩ := ExecWithin.loop_count (index := e) (limit := tot) (N := T)
    (T := bodyTime d b) (body := body1)
    (fun e' y => Inv1 w gens B f T (bodyAlloc d b) x.mem x₀ e' y)
    (fun y hy => (hy.1 tot (by decide) (by decide)).trans e₂)
    (fun y hy hlt => body1_step hw hG hB hbitsB hbitsG hbitsP e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₂ e₁₃ e₃
      hfit y hy hlt)
    (by rw [e₁]; omega) hI1
  rw [e₁, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hfz1, hF1lo, hF1hi, hM1, hdone⟩ := hI1'
  obtain ⟨R, hR⟩ : ∃ R, y₁.regs frontier = R := ⟨_, rfl⟩
  rw [hR] at hF1lo hF1hi hdone
  have k1 : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop1Regs → y₁.regs q = x₀.regs q := hfz1
  have r_dd : y₁.regs dd = d := (k1 dd (by decide) (by decide)).trans e₇
  have r_ng : y₁.regs ng = gens.length := (k1 ng (by decide) (by decide)).trans e₁₀
  have r_nb : y₁.regs nb = B.length := (k1 nb (by decide) (by decide)).trans e₁₁
  have r_one : y₁.regs one = 1 := (k1 one (by decide) (by decide)).trans e₁₂
  have r_two : y₁.regs two = 2 := (k1 two (by decide) (by decide)).trans e₁₃
  have hRfit : R + 2 + N₂ ≤ f + alloc d B.length gens.length b := by omega
  have hd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hgd : Fits w (gens.length * (d * d)) := hfit.of_le (by omega)
  have hN₂f : Fits w N₂ := hfit.of_le (by omega)
  have hR1 : Fits w (R + 1) := hfit.of_le (by omega)
  have hR2 : Fits w (R + 2) := hfit.of_le (by omega)
  have hR3 : Fits w (R + 2 + N₂) := hfit.of_le hRfit
  -- phase 2: the header of the table
  wram_exec [r_dd, r_ng, hR, r_one, r_nb, r_two]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : ∀ a < R, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have hx₂R : x₂.mem R = gens.length * (d * d) := by subst hx₂; wram_simp
  have hx₂R1 : x₂.mem (R + 1) = B.length := by subst hx₂; wram_simp
  have f₁ : x₂.regs idx = 0 := by subst hx₂; wram_simp
  have f₂ : x₂.regs tot2 = N₂ := by subst hx₂; wram_simp [r_dd, r_ng, r_nb, ← hN₂]
  have f₃ : x₂.regs nb = B.length := by subst hx₂; wram_simp [r_nb]
  have f₄ : x₂.regs ng = gens.length := by subst hx₂; wram_simp [r_ng]
  have f₅ : x₂.regs dsq = d * d := by subst hx₂; wram_simp [r_dd]
  have f₆ : x₂.regs slot = f := by
    subst hx₂; wram_simp; exact (k1 slot (by decide) (by decide)).trans e₃
  have f₇ : x₂.regs res = R := by subst hx₂; wram_simp [hR]
  have f₈ : x₂.regs one = 1 := by subst hx₂; wram_simp [r_one]
  have f₉ : x₂.regs two = 2 := by subst hx₂; wram_simp [r_two]
  have f₁₀ : x₂.regs frontier = R + 2 + N₂ := by
    subst hx₂; wram_simp [r_dd, r_ng, r_nb, hR, r_two, ← hN₂]
  have hadr : ∀ j < N₂, f + ((j % B.length) * gens.length + (j / B.length) / (d * d)) < R ∧
      x₂.mem (f + ((j % B.length) * gens.length + (j / B.length) / (d * d))) + 1 +
        (j / B.length) % (d * d) < R := by
    intro j hj
    have hnb : 0 < B.length := by
      rcases Nat.eq_zero_or_pos B.length with h0 | h0
      · rw [hN₂, h0, Nat.mul_zero] at hj; omega
      · exact h0
    have hrow : j / B.length < gens.length * (d * d) := by
      rw [Nat.div_lt_iff_lt_mul hnb]; exact hj
    have hdd0 : 0 < d * d := by
      rcases Nat.eq_zero_or_pos (d * d) with h0 | h0
      · rw [h0, Nat.mul_zero] at hrow; exact absurd hrow (Nat.not_lt_zero _)
      · exact h0
    have ha : (j / B.length) / (d * d) < gens.length := by
      rw [Nat.div_lt_iff_lt_mul hdd0]; exact hrow
    have hi : j % B.length < B.length := Nat.mod_lt _ hnb
    have hidx : (j % B.length) * gens.length + (j / B.length) / (d * d) < T := by
      have : (j % B.length) * gens.length + (j / B.length) / (d * d) <
          (j % B.length + 1) * gens.length := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi)
    have hV := hdone _ hidx
    have hVb := hV.2.1.1
    have hk : (j / B.length) % (d * d) < d * d := Nat.mod_lt _ hdd0
    refine ⟨by omega, ?_⟩
    rw [hx₂m _ (by omega)]
    omega
  have hI2 : Inv2 x₂ R (gptr x₂.mem f B.length gens.length (d * d)) (x₂.regs idx) x₂ := by
    rw [f₁]
    exact ⟨fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨hregs2, hcells2, hrest2⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := tot2) (N := N₂) (T := 15) (body := body2)
    (fun j y => Inv2 x₂ R (gptr x₂.mem f B.length gens.length (d * d)) j y)
    (fun y hy => (hy.1 tot2 (by decide) (by decide)).trans f₂)
    (fun y hy hlt => body2_step f₃ f₄ f₅ f₆ f₇ f₈ f₉ hadr hR3 y hy hlt)
    (by rw [f₁]; omega) hI2
  rw [f₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have k2 : ∀ q : Fin 136, 107 ≤ q.val → q ∉ loop2Regs → y₂.regs q = x₂.regs q := hregs2
  have hmy₂ : ∀ a < R, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hrest2 a (by omega), hx₂m a ha]
  have hFy₂ : y₂.regs frontier = R + 2 + N₂ := (k2 frontier (by decide) (by decide)).trans f₁₀
  have hresy₂ : y₂.regs res = R := (k2 res (by decide) (by decide)).trans f₇
  have htime : T * (bodyTime d b + 2) + 2 + 8 + (N₂ * (15 + 2) + 2) + 10 ≤
      time d B.length gens.length b := by
    unfold time
    rw [← hT, ← hN₂]
    omega
  refine ⟨by omega, by rw [hresy₂]; omega, ?_, by rw [hFy₂]; omega, by rw [hFy₂]; omega,
    fun a ha => by rw [hmy₂ a (by omega), hM1 a ha], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hresy₂, hFy₂]
    refine ⟨IsoMat.wellFormed_tab _, by simp [IsoMat.tab]; omega,
      by rw [hrest2 R (by omega), hx₂R]; rfl, by rw [hrest2 (R + 1) (by omega), hx₂R1]; rfl,
      fun r hr i hi => ?_⟩
    have hr' : r < gens.length * (d * d) := hr
    have hi' : i < B.length := hi
    have hdd0 : 0 < d * d := by
      rcases Nat.eq_zero_or_pos (d * d) with h0 | h0
      · rw [h0, Nat.mul_zero] at hr'; omega
      · exact h0
    have ha : r / (d * d) < gens.length := by rw [Nat.div_lt_iff_lt_mul hdd0]; exact hr'
    have hk : r % (d * d) < d * d := Nat.mod_lt _ hdd0
    have hj : r * B.length + i < N₂ := by
      have : r * B.length + i < (r + 1) * B.length := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨hdv, hmd⟩ := IsoMat.div_mod_idx (D := B.length) (a := r) hi'
    have hcell := hcells2 _ hj
    rw [show (IsoMat.tab (commFn gens B)).numCols = B.length from rfl]
    rw [hcell]
    unfold gptr
    rw [hmd, hdv]
    rw [tab_commFn_entry gens B hr' hi']
    have hidx : i * gens.length + r / (d * d) < T := by
      have : i * gens.length + r / (d * d) < (i + 1) * gens.length := by
        rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi')
    have hV := hdone _ hidx
    have hVb := hV.2.1.1
    rw [hx₂m (f + (i * gens.length + r / (d * d))) (by omega)]
    rw [hx₂m _ (by omega)]
    have hR' := hV.2.1.2.2 ⟨r % (d * d), hk⟩
    exact (hR'.mono_mem fun a ha => hmy₂ a ha).mono (by omega)
  · rw [k2 beta (by decide) (by decide)]; subst hx₂; wram_simp
    exact (k1 beta (by decide) (by decide)).trans e₈
  · rw [k2 half (by decide) (by decide)]; subst hx₂; wram_simp
    exact (k1 half (by decide) (by decide)).trans e₉
  · rw [k2 pg (by decide) (by decide)]; subst hx₂; wram_simp
    exact (k1 pg (by decide) (by decide)).trans e₅
  · rw [k2 pb (by decide) (by decide)]; subst hx₂; wram_simp
    exact (k1 pb (by decide) (by decide)).trans e₆
  · rw [k2 dd (by decide) (by decide)]; subst hx₂; wram_simp
    exact r_dd

/-- **The commutator table on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 136 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {gens B : List (Mat d)} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (g pg)) gens f)
    (hB : IsoMat.MatListAt w x.mem (x.regs (g pb)) B f)
    (hbitsB : ∀ A ∈ B, ∀ i j, (A i j).num.natAbs ≤ 2 ^ b ∧ (A i j).den ≤ 2 ^ b)
    (hbitsG : ∀ g ∈ gens, ∀ i j, (g i j).num.natAbs ≤ 2 ^ b ∧ (g i j).den ≤ 2 ^ b)
    (hbitsP : ∀ A ∈ B, ∀ g ∈ gens, ∀ i j, ((A * g) i j).num.natAbs ≤ 2 ^ b ∧
      ((A * g) i j).den ≤ 2 ^ b ∧ ((g * A) i j).num.natAbs ≤ 2 ^ b ∧ ((g * A) i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d B.length gens.length b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d B.length gens.length b) ∧
      f ≤ y.regs (g res) ∧
      RatTableAt w y.mem (y.regs (g res)) (IsoMat.tab (commFn gens B)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d B.length gens.length b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hG hB hbitsB hbitsG hbitsP
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoCommW

/-! ### Linear combinations of the algebra basis -/

namespace IsoComm

variable {d : ℕ}

/-- **The flattened combination** `comb B c` is the combination of the flattened matrices. -/
theorem flat_comb (B : List (Mat d)) (c : Fin B.length → ℚ) :
    flatEquiv d (comb B c) = ∑ j : Fin (B.map (flatEquiv d)).length,
      c (Fin.cast (List.length_map _) j) • (B.map (flatEquiv d)).get j := by
  unfold comb
  rw [map_sum]
  simp only [map_smul]
  exact Fintype.sum_equiv (finCongr (List.length_map (flatEquiv d)).symm) _ _
    (fun i => by simp [List.get_eq_getElem, List.getElem_map])

/-- A vector read with a cast length. -/
theorem vecAt_cast {w : ℕ} {m : ℕ → ℕ} {p k k' f : ℕ} (h : k = k') {v : Fin k → ℚ}
    (hv : VecAt w m p v f) : VecAt w m p (fun i : Fin k' => v (Fin.cast h.symm i)) f := by
  subst h; exact hv

end IsoComm

namespace IsoCombAllW

/-- The vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lcPv : Fin 121 := 90
/-- The coefficients of `LinComb` (bank register `LinComb.pc`). -/
abbrev lcPc : Fin 121 := 91
/-- The radix of `LinComb` (bank register `LinComb.beta`). -/
abbrev lcBeta : Fin 121 := 92
/-- The half width of `LinComb` (bank register `LinComb.half`). -/
abbrev lcHalf : Fin 121 := 93
/-- The frontier of `LinComb` (bank register `LinComb.frontier`). -/
abbrev lcFrontier : Fin 121 := 94
/-- The result of `LinComb` (bank register `LinComb.res`). -/
abbrev lcRes : Fin 121 := 95
/-- The address of the list `B` (preserved). -/
abbrev pb : Fin 121 := 106
/-- The address of the list of coefficient vectors (preserved). -/
abbrev pk : Fin 121 := 107
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 121 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 121 := 109
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 121 := 110
/-- The frontier. -/
abbrev frontier : Fin 121 := 111
/-- The result: the address of the list of matrices, the initial frontier. -/
abbrev res : Fin 121 := 112
/-- The number of coefficient vectors. -/
abbrev mk : Fin 121 := 113
/-- The index `j`. -/
abbrev j : Fin 121 := 114
/-- Scratch. -/
abbrev t : Fin 121 := 115
/-- The first pointer cell of the list. -/
abbrev slot : Fin 121 := 116
/-- Constant one. -/
abbrev one : Fin 121 := 117
/-- Constant two. -/
abbrev two : Fin 121 := 118
/-- `d²`. -/
abbrev dsq : Fin 121 := 119
/-- Scratch. -/
abbrev s : Fin 121 := 120

/-- Combination `j`: `comb B K[j]` (`LinComb`), stored in the next cell. -/
def body : Code .standard 121 := ram[
  t ← pk + two; t ← t + j; t ← *t;
  lcPv ← pb; lcPc ← t; lcBeta ← beta; lcHalf ← half; lcFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  t ← lcRes; frontier ← lcFrontier;
  s ← slot + j; *s ← t; j ← j + one ]

/-- **The matrices `comb B c`** for the coefficient vectors `c` of a list, in order. -/
def program : Code .standard 121 := ram[
  one ← #1; two ← #2; mk ← *pk; dsq ← dd * dd; res ← frontier; *res ← mk; t ← res + one;
  *t ← dsq; slot ← res + two; frontier ← slot + mk; j ← #0;
  while j < mk do [ ⟪body⟫ ] ]

/-- The instruction bound, for `n` matrices and `m` coefficient vectors, all entries of at most
`β` bits and digits. -/
def time (d n m β : ℕ) : ℕ := m * (LinComb.time (d * d) n β β + 17) + 15

/-- The cells allocated at the frontier. -/
def alloc (d n m β : ℕ) : ℕ := 2 + m + m * LinComb.alloc (d * d) n β β + d * d

/-- The registers written by the loop. -/
def loopRegs : List (Fin 121) := [frontier, j, t, s]

/-- The invariant of the loop after `j₀` combinations. -/
def Inv (w : ℕ) {d : ℕ} (B : List (Mat d)) (K : List (Fin B.length → ℚ)) (f E : ℕ)
    (M₀ : ℕ → ℕ) (x₀ : Data 121) (j₀ : ℕ) (y : Data 121) : Prop :=
  (∀ q : Fin 121, 106 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧
    f + 2 + K.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + K.length + j₀ * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = K.length ∧ y.mem (f + 1) = d * d ∧
    ∀ j' (hj' : j' < j₀) (hjK : j' < K.length), VecAbove w y.mem (y.mem (f + 2 + j'))
      (flatEquiv d (comb B K[j'])) (f + 2 + K.length) (y.regs frontier)

set_option maxHeartbeats 1000000 in
/-- **One combination.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {B : List (Mat d)} {K : List (Fin B.length → ℚ)}
    {β f pB pK : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 121}
    (hB : IsoMat.MatListAt w M₀ pB B f) (hK : VecListAt w M₀ pK K.get f)
    (hBb : ∀ A ∈ B, ∀ i j, ratBits (A i j) ≤ β ∧ ratDigits w (A i j) ≤ β)
    (hKb : ∀ c ∈ K, ∀ i, ratBits (c i) ≤ β ∧ ratDigits w (c i) ≤ β)
    (hx₀pb : x₀.regs pb = pB) (hx₀pk : x₀.regs pk = pK) (hx₀β : x₀.regs beta = radix w)
    (hx₀h : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1) (hx₀two : x₀.regs two = 2)
    (hx₀slot : x₀.regs slot = f + 2)
    (hfit : Fits w (f + alloc d B.length K.length β)) (y : Data 121)
    (hy : Inv w B K f (LinComb.alloc (d * d) (B.map (flatEquiv d)).length β β) M₀ x₀
      (y.regs j) y)
    (hlt : y.regs j < K.length) :
    ∃ z, ExecWithin w body y z (LinComb.time (d * d) (B.map (flatEquiv d)).length β β + 15) ∧
      Inv w B K f (LinComb.alloc (d * d) (B.map (flatEquiv d)).length β β) M₀ x₀
        (y.regs j + 1) z ∧ z.regs j = y.regs j + 1 := by
  obtain ⟨j₀, hj⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hfz, hF₀, hF₁, hyM, hm0, hm1, hdone⟩ := hy
  obtain ⟨F, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀ hF₁ hdone
  have k : ∀ q : Fin 121, 106 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have r_pb : y.regs pb = pB := (k pb (by decide) (by decide)).trans hx₀pb
  have r_pk : y.regs pk = pK := (k pk (by decide) (by decide)).trans hx₀pk
  have r_β : y.regs beta = radix w := (k beta (by decide) (by decide)).trans hx₀β
  have r_h : y.regs half = w / 2 := (k half (by decide) (by decide)).trans hx₀h
  have r_one : y.regs one = 1 := (k one (by decide) (by decide)).trans hx₀one
  have r_two : y.regs two = 2 := (k two (by decide) (by decide)).trans hx₀two
  have r_slot : y.regs slot = f + 2 := (k slot (by decide) (by decide)).trans hx₀slot
  have hKl := hK.1
  have hKj := hK.2.2.2 ⟨j₀, hlt⟩
  have hBlen : (B.map (flatEquiv d)).length = B.length := List.length_map _
  set E := LinComb.alloc (d * d) (B.map (flatEquiv d)).length β β with hE
  have hal : alloc d B.length K.length β =
      2 + K.length + K.length * LinComb.alloc (d * d) B.length β β + d * d := rfl
  have hE' : E = LinComb.alloc (d * d) B.length β β := by rw [hE, hBlen]
  have hal' : alloc d B.length K.length β = 2 + K.length + K.length * E + d * d := by
    rw [hal, hE']
  have hle : (j₀ + 1) * E ≤ K.length * E := Nat.mul_le_mul_right _ hlt
  have hstep : (j₀ + 1) * E = j₀ * E + E := Nat.succ_mul _ _
  have hf₁ : Fits w (pK + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (pK + 2 + j₀) := hfit.of_le (by omega)
  have hrd : y.mem (pK + 2 + j₀) = M₀ (pK + 2 + j₀) := hyM _ (by omega)
  have hfF : f ≤ F := by omega
  unfold body
  wram_exec [r_pk, r_two, hj, hrd, r_pb, r_β, r_h, hFy]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hc : VecAt w x₁.mem (M₀ (pK + 2 + j₀))
      (fun i : Fin (B.map (flatEquiv d)).length => K[j₀] (Fin.cast hBlen i)) F := by
    rw [em₁]
    have := (IsoComm.vecAt_cast hBlen.symm hKj).mono_mem fun a ha => hyM a ha
    exact this.mono hfF
  wram_call (LinComb.exec hw (x₁.comap (natBank (k := 106) (n := 121) (by norm_num)))
    (V := (B.map (flatEquiv d)).get)
    (c := fun i : Fin (B.map (flatEquiv d)).length => K[j₀] (Fin.cast hBlen i))
    (f := F) (β := β) (ℓ := β)
    (by show x₁.regs lcBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs lcHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs lcFrontier = F; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs lcPv) _ F; rw [em₁]; subst hx₁; wram_simp
        exact Proj.vecListAt_mono (VecListAt.mono_mem hB hyM) hfF)
    (by show VecAt w x₁.mem (x₁.regs lcPc) _ F; subst hx₁; wram_simp; exact hc)
    (fun j' i => by
      simp only [List.get_eq_getElem, List.getElem_map]
      rw [IsoMat.flat_apply']; exact (hBb _ (List.getElem_mem _) _ _).1)
    (fun j' i => by
      simp only [List.get_eq_getElem, List.getElem_map]
      rw [IsoMat.flat_apply']; exact (hBb _ (List.getElem_mem _) _ _).2)
    (fun i => (hKb _ (List.getElem_mem _) _).1) (fun i => (hKb _ (List.getElem_mem _) _).2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, hent₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs lcRes = F := hres₁
  obtain ⟨F₁, hF₁def⟩ : ∃ F', y₁.regs lcFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAbove w y₁.mem F (flatEquiv d (comb B K[j₀])) F F₁ := by
    rw [IsoComm.flat_comb]
    exact IsoCommW.vecAbove_of_sub (hF₁def ▸ hV₁) hent₁
  have hhi₁' : F₁ ≤ F + E := hF₁def ▸ hhi₁
  have hlo₁' : F ≤ F₁ := by have := hV₁'.2.1.1; omega
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 121, 106 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 121, 106 ≤ q.val → q ∉ loopRegs → y₁.regs q = x₀.regs q :=
    fun q hq hS => by
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
      have c₁ : q ≠ lcPv := RatVec.fin_ne_of_lt hq (by decide)
      have c₂ : q ≠ lcPc := RatVec.fin_ne_of_lt hq (by decide)
      have c₃ : q ≠ lcBeta := RatVec.fin_ne_of_lt hq (by decide)
      have c₄ : q ≠ lcHalf := RatVec.fin_ne_of_lt hq (by decide)
      have c₅ : q ≠ lcFrontier := RatVec.fin_ne_of_lt hq (by decide)
      rw [g₁ q hq]; subst hx₁; wram_simp; exact k q hq hS
  have k₁slot : y₁.regs slot = f + 2 := (k₁ slot (by decide) (by decide)).trans hx₀slot
  have k₁one : y₁.regs one = 1 := (k₁ one (by decide) (by decide)).trans hx₀one
  have k₁j : y₁.regs j = j₀ := by rw [g₁ j (by decide)]; subst hx₁; wram_simp [hj]
  have hfs : Fits w (f + 2 + j₀) := hfit.of_le (by omega)
  have hfj : Fits w (j₀ + 1) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁def, k₁slot, k₁one, k₁j]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₁ a (by omega), hyM a ha], by wram_simp; rw [hm₁ f (by omega),
    hm0], by wram_simp; rw [hm₁ (f + 1) (by omega), hm1], fun j' hj' hjK => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
    wram_simp; exact k₁ q hq hS
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
    · have hV := hdone j' hj'' hjK
      have hcell := hV.1
      wram_simp
      rw [hm₁ _ (by omega)]
      exact ((hV.mono_mem fun a ha => hm₁ a ha).mono hlo₁').update_of_lt (by omega)
    · subst hj''
      wram_simp
      exact (hV₁'.anti (by omega)).update_of_lt (by omega)

set_option maxHeartbeats 1000000 in
/-- **The matrices `comb B c` on the word RAM.** For a list `B` of `d × d` matrices at `pb`
(`MatListAt`) and a list `K` of coefficient vectors of length `|B|` at `pk` (`VecListAt`), below
the frontier `f`, `d` in `dd`, the radix in `beta` and `w / 2` in `half`, with all entries of at
most `β` bits and digits, the program writes the list `K.map (comb B)` (`MatListAt`) at `f`,
within `time d |B| |K| β` instructions and `alloc d |B| |K| β` cells. Memory below `f`, the
radix, `half`, `pb`, `pk` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 121) {d : ℕ} {B : List (Mat d)}
    {K : List (Fin B.length → ℚ)} {β f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hB : IsoMat.MatListAt w x.mem (x.regs pb) B f)
    (hK : VecListAt w x.mem (x.regs pk) K.get f)
    (hBb : ∀ A ∈ B, ∀ i j, ratBits (A i j) ≤ β ∧ ratDigits w (A i j) ≤ β)
    (hKb : ∀ c ∈ K, ∀ i, ratBits (c i) ≤ β ∧ ratDigits w (c i) ≤ β)
    (hfit : Fits w (f + alloc d B.length K.length β)) :
    ∃ y, ExecWithin w program x y (time d B.length K.length β) ∧ y.regs res = f ∧
      IsoMat.MatListAt w y.mem f (K.map (comb B)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d B.length K.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pb = x.regs pb ∧ y.regs pk = x.regs pk ∧ y.regs dd = d := by
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pK, hpK⟩ : ∃ p, x.regs pk = p := ⟨_, rfl⟩
  rw [hpB] at hB ⊢
  rw [hpK] at hK ⊢
  have hKl := hK.1
  have hKn : x.mem pK = K.length := hK.2.1
  have hBlen : (B.map (flatEquiv d)).length = B.length := List.length_map _
  set E := LinComb.alloc (d * d) (B.map (flatEquiv d)).length β β with hE
  have hE' : E = LinComb.alloc (d * d) B.length β β := by rw [hE, hBlen]
  have hal : alloc d B.length K.length β = 2 + K.length + K.length * E + d * d := by
    show 2 + K.length + K.length * LinComb.alloc (d * d) B.length β β + d * d = _
    rw [hE']
  have hT : LinComb.time (d * d) (B.map (flatEquiv d)).length β β =
      LinComb.time (d * d) B.length β β := by rw [hBlen]
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + K.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpK, hKn, hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hx₀f : x₀.mem f = K.length := by subst hx₀; wram_simp
  have hx₀f1 : x₀.mem (f + 1) = d * d := by subst hx₀; wram_simp
  have e : x₀.regs j = 0 ∧ x₀.regs mk = K.length ∧ x₀.regs frontier = f + 2 + K.length ∧
      x₀.regs res = f ∧ x₀.regs pb = pB ∧ x₀.regs pk = pK ∧ x₀.regs beta = radix w ∧
      x₀.regs half = w / 2 ∧ x₀.regs one = 1 ∧ x₀.regs two = 2 ∧ x₀.regs slot = f + 2 ∧
      x₀.regs dd = d := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hpK, hKn, hdd, hf, hpB, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have hI : Inv w B K f E x.mem x₀ (x₀.regs j) x₀ := by
    rw [e₁]
    exact ⟨fun _ _ _ => rfl, by rw [e₃], by rw [e₃]; omega, hm₀, hx₀f, hx₀f1,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, ⟨hfz, hF₀, hF₁, hM, hm0, hm1, hdone⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := mk) (N := K.length) (T := LinComb.time (d * d) (B.map (flatEquiv d)).length β β + 15)
    (body := body) (fun j' y => Inv w B K f E x.mem x₀ j' y)
    (fun y hy => (hy.1 mk (by decide) (by decide)).trans e₂)
    (fun y hy hlt => body_step hw hB hK hBb hKb e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ hfit y hy hlt)
    (by rw [e₁]; omega) hI
  rw [e₁, Nat.sub_zero] at hy
  have hres : y.regs res = f := (hfz res (by decide) (by decide)).trans e₄
  have htime : K.length * (LinComb.time (d * d) (B.map (flatEquiv d)).length β β + 15 + 2) + 2 +
      11 ≤ time d B.length K.length β := by
    unfold time
    rw [hT, show LinComb.time (d * d) B.length β β + 15 + 2 =
      LinComb.time (d * d) B.length β β + 17 by ring]
    omega
  refine WP.of_execWithin hy ⟨htime, hres, ?_, by omega, by omega, hM,
    (hfz beta (by decide) (by decide)).trans e₇, (hfz half (by decide) (by decide)).trans e₈,
    (hfz pb (by decide) (by decide)).trans e₅, (hfz pk (by decide) (by decide)).trans e₆,
    (hfz dd (by decide) (by decide)).trans e₁₂⟩
  refine ⟨by simp; omega, by simp [hm0], hm1, fun j' => ?_⟩
  have hj'l : (j' : ℕ) < K.length := by simpa using j'.2
  have hV := hdone j' hj'l hj'l
  have hget : ((K.map (comb B)).map (flatEquiv d)).get j' = flatEquiv d (comb B K[(j' : ℕ)]) := by
    simp [List.get_eq_getElem, List.getElem_map]
  rw [hget]
  exact hV.2.1

/-- **The matrices `comb B c` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 121 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {B : List (Mat d)} {K : List (Fin B.length → ℚ)} {β f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hB : IsoMat.MatListAt w x.mem (x.regs (g pb)) B f)
    (hK : VecListAt w x.mem (x.regs (g pk)) K.get f)
    (hBb : ∀ A ∈ B, ∀ i j, ratBits (A i j) ≤ β ∧ ratDigits w (A i j) ≤ β)
    (hKb : ∀ c ∈ K, ∀ i, ratBits (c i) ≤ β ∧ ratDigits w (c i) ≤ β)
    (hfit : Fits w (f + alloc d B.length K.length β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d B.length K.length β) ∧
      y.regs (g res) = f ∧ IsoMat.MatListAt w y.mem f (K.map (comb B)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d B.length K.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g pk) = x.regs (g pk) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hB hK hBb hKb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoCombAllW

/-! ### Level F: the bounds of the center computation -/

namespace IsoComm

variable {d : ℕ}

/-- The bit parameter of the words of length at most `d² + 2`. -/
def wbits (d D N : ℕ) : ℕ := IsoAlg.wordBits d D N (d * d + 2)

/-- Words of length at most `d² + 2` have numerators and denominators at most `2 ^ wbits`. -/
theorem word_bound {gens : List (Mat d)} {D N L : ℕ} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N) (hL : L ≤ d * d + 2) {A : Mat d}
    (hA : IsoAlg.IsWord gens L A) (i j : Fin d) :
    (A i j).num.natAbs ≤ 2 ^ wbits d D N ∧ (A i j).den ≤ 2 ^ wbits d D N :=
  (hA.mono hL).num_den_le_two_pow hD hgen i j

/-- **The commutator table is bounded** by `2 ^ (wbits + 1)`. -/
theorem tab_commFn_bound {gens : List (Mat d)} {D N : ℕ} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N) :
    ∀ i < (IsoMat.tab (commFn gens (algBasis gens))).numRows,
      ∀ j < (IsoMat.tab (commFn gens (algBasis gens))).numCols,
        ((IsoMat.tab (commFn gens (algBasis gens))).entry i j).num.natAbs ≤
          2 ^ (wbits d D N + 1) ∧
        ((IsoMat.tab (commFn gens (algBasis gens))).entry i j).den ≤ 2 ^ (wbits d D N + 1) := by
  intro r hr i hi
  have hr' : r < gens.length * (d * d) := hr
  have hi' : i < (algBasis gens).length := hi
  have hdd0 : 0 < d * d := by
    rcases Nat.eq_zero_or_pos (d * d) with h0 | h0
    · rw [h0, Nat.mul_zero] at hr'; exact absurd hr' (Nat.not_lt_zero _)
    · exact h0
  have ha : r / (d * d) < gens.length := by rw [Nat.div_lt_iff_lt_mul hdd0]; exact hr'
  rw [IsoCommW.tab_commFn_entry gens _ hr' hi', IsoCommW.comm_eq gens _ hi' ha, IsoMat.flat_apply']
  exact IsoAlg.commutator_num_den_le hD hgen
    (IsoAlg.words_algBasis gens _ (List.getElem_mem _)) (List.getElem_mem _) _ _

/-- **The kernel vectors are bounded** by `stageEntryBound` (`rationalElim_entry_bounds`). -/
theorem vecs_entry_bound (M : RatTable) {b : ℕ}
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b) :
    ∀ c ∈ IsoKer.vecs M, ∀ i, (c i).num.natAbs ≤
        stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b)) ∧
      (c i).den ≤ stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b)) := by
  intro c hc i
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
  have hS := (rationalElim_entry_bounds M fun i j => hb i i.2 j j.2).2 l hl
  have h1 := one_le_stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b))
  beta_reduce
  by_cases hi : (i : ℕ) < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hS _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    exact ⟨by simp, by simpa using h1⟩

/-- Numerators and denominators at most `S` give at most `2 (log₂ S + 2)` bits and digits. -/
theorem ratBits_le_of_le {w : ℕ} (hw : 2 ≤ w) {q : ℚ} {S : ℕ}
    (h : q.num.natAbs ≤ S ∧ q.den ≤ S) :
    ratBits q ≤ 2 * (Nat.log 2 S + 2) ∧ ratDigits w q ≤ 2 * (Nat.log 2 S + 2) := by
  have hS : S ≤ 2 ^ (Nat.log 2 S + 1) := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) S).le
  exact IsoAlg.ratBits_le_of_two_pow hw ⟨h.1.trans hS, h.2.trans hS⟩

/-- The bound `stageEntryBound` on the kernel vectors of the center equations. -/
def kerBound (d ng nb D N : ℕ) : ℕ :=
  stageEntryBound (ng * (d * d)) nb (2 ^ ((nb + 1) * (wbits d D N + 1)))

/-- The bit bound used for the combinations of the center computation. -/
def centerBeta (d ng nb D N : ℕ) : ℕ :=
  2 * (wbits d D N + 1) + 2 * (Nat.log 2 (kerBound d ng nb D N) + 2)

end IsoComm

/-! ### The basis of the center -/

namespace IsoCenterW

/-- The generators of `IsoAlgBasisW` (bank register `IsoAlgBasisW.pg`). -/
abbrev abPg : Fin 186 := 160
/-- The dimension of `IsoAlgBasisW` (bank register `IsoAlgBasisW.dd`). -/
abbrev abDd : Fin 186 := 161
/-- The radix of `IsoAlgBasisW` (bank register `IsoAlgBasisW.beta`). -/
abbrev abBeta : Fin 186 := 162
/-- The half width of `IsoAlgBasisW` (bank register `IsoAlgBasisW.half`). -/
abbrev abHalf : Fin 186 := 163
/-- The frontier of `IsoAlgBasisW` (bank register `IsoAlgBasisW.frontier`). -/
abbrev abFrontier : Fin 186 := 164
/-- The result of `IsoAlgBasisW` (bank register `IsoAlgBasisW.res`). -/
abbrev abRes : Fin 186 := 165
/-- The generators of `IsoCommW` (bank register `IsoCommW.pg`). -/
abbrev cmPg : Fin 186 := 107
/-- The basis of `IsoCommW` (bank register `IsoCommW.pb`). -/
abbrev cmPb : Fin 186 := 108
/-- The dimension of `IsoCommW` (bank register `IsoCommW.dd`). -/
abbrev cmDd : Fin 186 := 109
/-- The radix of `IsoCommW` (bank register `IsoCommW.beta`). -/
abbrev cmBeta : Fin 186 := 110
/-- The half width of `IsoCommW` (bank register `IsoCommW.half`). -/
abbrev cmHalf : Fin 186 := 111
/-- The frontier of `IsoCommW` (bank register `IsoCommW.frontier`). -/
abbrev cmFrontier : Fin 186 := 112
/-- The result of `IsoCommW` (bank register `IsoCommW.res`). -/
abbrev cmRes : Fin 186 := 113
/-- The table of `IsoKerW` (bank register `IsoKerW.pm`). -/
abbrev kwPm : Fin 186 := 120
/-- The radix of `IsoKerW` (bank register `IsoKerW.beta`). -/
abbrev kwBeta : Fin 186 := 121
/-- The half width of `IsoKerW` (bank register `IsoKerW.half`). -/
abbrev kwHalf : Fin 186 := 122
/-- The frontier of `IsoKerW` (bank register `IsoKerW.frontier`). -/
abbrev kwFrontier : Fin 186 := 123
/-- The result of `IsoKerW` (bank register `IsoKerW.res`). -/
abbrev kwRes : Fin 186 := 124
/-- The basis of `IsoCombAllW` (bank register `IsoCombAllW.pb`). -/
abbrev caPb : Fin 186 := 106
/-- The coefficients of `IsoCombAllW` (bank register `IsoCombAllW.pk`). -/
abbrev caPk : Fin 186 := 107
/-- The dimension of `IsoCombAllW` (bank register `IsoCombAllW.dd`). -/
abbrev caDd : Fin 186 := 108
/-- The radix of `IsoCombAllW` (bank register `IsoCombAllW.beta`). -/
abbrev caBeta : Fin 186 := 109
/-- The half width of `IsoCombAllW` (bank register `IsoCombAllW.half`). -/
abbrev caHalf : Fin 186 := 110
/-- The frontier of `IsoCombAllW` (bank register `IsoCombAllW.frontier`). -/
abbrev caFrontier : Fin 186 := 111
/-- The result of `IsoCombAllW` (bank register `IsoCombAllW.res`). -/
abbrev caRes : Fin 186 := 112
/-- The address of the generators (preserved). -/
abbrev pg : Fin 186 := 177
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 186 := 178
/-- The radix (preserved). -/
abbrev beta : Fin 186 := 179
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 186 := 180
/-- The frontier. -/
abbrev frontier : Fin 186 := 181
/-- The result: the address of the basis of the center. -/
abbrev res : Fin 186 := 182
/-- The address of the algebra basis. -/
abbrev pB : Fin 186 := 183
/-- The address of the table of the commutator equations. -/
abbrev pT : Fin 186 := 184
/-- The address of the kernel vectors. -/
abbrev pK : Fin 186 := 185

/-- **The basis of the center** `centerBasis gens`: the algebra basis (`IsoAlgBasisW`), the table
of the commutator equations (`IsoCommW`), its kernel (`IsoKerW`), and the combinations
(`IsoCombAllW`). -/
def program : Code .standard 186 := ram[
  abPg ← pg; abDd ← dd; abBeta ← beta; abHalf ← half; abFrontier ← frontier;
  ⟪IsoAlgBasisW.program.rename (natBank (by norm_num))⟫;
  pB ← abRes; frontier ← abFrontier;
  cmPg ← pg; cmPb ← pB; cmDd ← dd; cmBeta ← beta; cmHalf ← half; cmFrontier ← frontier;
  ⟪IsoCommW.program.rename (natBank (by norm_num))⟫;
  pT ← cmRes; frontier ← cmFrontier;
  kwPm ← pT; kwBeta ← beta; kwHalf ← half; kwFrontier ← frontier;
  ⟪IsoKerW.program.rename (natBank (by norm_num))⟫;
  pK ← kwRes; frontier ← kwFrontier;
  caPb ← pB; caPk ← pK; caDd ← dd; caBeta ← beta; caHalf ← half; caFrontier ← frontier;
  ⟪IsoCombAllW.program.rename (natBank (by norm_num))⟫;
  res ← caRes; frontier ← caFrontier ]

/-- The instruction bound, for `ng` generators with `Scaled g D N`, an algebra basis of `nb`
matrices and a center of dimension `m`. -/
def time (d ng nb m D N : ℕ) : ℕ :=
  IsoAlgBasisW.time d ng (IsoComm.wbits d D N) + IsoCommW.time d nb ng (IsoComm.wbits d D N) +
    IsoKerW.time (ng * (d * d)) nb (IsoComm.wbits d D N + 1) +
    IsoCombAllW.time d nb m (IsoComm.centerBeta d ng nb D N) + 40

/-- The cells allocated at the frontier. -/
def alloc (d ng nb m D N : ℕ) : ℕ :=
  IsoAlgBasisW.alloc d ng (IsoComm.wbits d D N) + IsoCommW.alloc d nb ng (IsoComm.wbits d D N) +
    IsoKerW.alloc (ng * (d * d)) nb (IsoComm.wbits d D N + 1) +
    IsoCombAllW.alloc d nb m (IsoComm.centerBeta d ng nb D N)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 186} (hq : 177 ≤ q.val) :
    q ≠ abPg ∧ q ≠ abDd ∧ q ≠ abBeta ∧ q ≠ abHalf ∧ q ≠ abFrontier ∧ q ≠ cmPg ∧ q ≠ cmPb ∧
      q ≠ cmDd ∧ q ≠ cmBeta ∧ q ≠ cmHalf ∧ q ≠ cmFrontier ∧ q ≠ kwPm ∧ q ≠ kwBeta ∧
      q ≠ kwHalf ∧ q ≠ kwFrontier ∧ q ≠ caPb ∧ q ≠ caPk ∧ q ≠ caDd ∧ q ≠ caBeta ∧
      q ≠ caHalf ∧ q ≠ caFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

set_option maxHeartbeats 4000000 in
/-- **The basis of the center on the word RAM (Lemma 15, center).** For a list `gens` of `d × d`
rational matrices at `pg` (`MatListAt`) below the frontier `f`, every generator with `D • g`
integral of entries at most `N` (`IsoAlg.Scaled g D N`, `D ≥ 1`), `d` in `dd`, the radix in `beta`
and `w / 2` in `half`, the program leaves in `res` the address of the list `centerBasis gens`
(the same matrices in the same order, flattened), at or above `f`, within
`time d |gens| |algBasis gens| |centerBasis gens| D N` instructions. Memory below `f`, the radix,
`half`, `pg` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 186) {d : ℕ} {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hG : IsoMat.MatListAt w x.mem (x.regs pg) gens f)
    (hD : 0 < D) (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N)
    (hfit : Fits w (f + alloc d gens.length (algBasis gens).length (centerBasis gens).length
      D N)) :
    ∃ y, ExecWithin w program x y
        (time d gens.length (algBasis gens).length (centerBasis gens).length D N) ∧
      f ≤ y.regs res ∧
      IsoMat.MatListAt w y.mem (y.regs res) (centerBasis gens) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d gens.length (algBasis gens).length
        (centerBasis gens).length D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pg = x.regs pg ∧ y.regs dd = d := by
  obtain ⟨pG₀, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  rw [hpG] at hG ⊢
  set B := algBasis gens with hBdef
  set T := IsoMat.tab (commFn gens B) with hTdef
  set K : List (Fin B.length → ℚ) := IsoKer.vecs T with hKdef
  have hcb : centerBasis gens = K.map (comb B) := IsoComm.centerBasis_eq gens
  have hm : (centerBasis gens).length = K.length := by rw [hcb, List.length_map]
  set b₂ := IsoComm.wbits d D N with hb₂
  set β := IsoComm.centerBeta d gens.length B.length D N with hβ
  rw [hm] at hfit ⊢
  -- the height bounds
  have hwB : ∀ A ∈ B, ∀ i j, (A i j).num.natAbs ≤ 2 ^ b₂ ∧ (A i j).den ≤ 2 ^ b₂ :=
    fun A hA => IsoComm.word_bound hD hgen (by omega) (IsoAlg.words_algBasis gens A hA)
  have hwG : ∀ g ∈ gens, ∀ i j, (g i j).num.natAbs ≤ 2 ^ b₂ ∧ (g i j).den ≤ 2 ^ b₂ :=
    fun g hg => IsoComm.word_bound hD hgen (by omega) (IsoAlg.IsWord.of_mem hg)
  have hwP : ∀ A ∈ B, ∀ g ∈ gens, ∀ i j, ((A * g) i j).num.natAbs ≤ 2 ^ b₂ ∧
      ((A * g) i j).den ≤ 2 ^ b₂ ∧ ((g * A) i j).num.natAbs ≤ 2 ^ b₂ ∧
      ((g * A) i j).den ≤ 2 ^ b₂ := fun A hA g hg i j =>
    let h₁ := IsoComm.word_bound hD hgen (le_refl _)
      ((IsoAlg.words_algBasis gens A hA).mul_gen hg) i j
    let h₂ := IsoComm.word_bound hD hgen (le_refl _)
      ((IsoAlg.words_algBasis gens A hA).gen_mul hg) i j
    ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩
  have hbitsAB : ∀ A, IsoAlg.IsWord gens (d * d + 1) A → ∀ i j,
      (A i j).num.natAbs ≤ 2 ^ b₂ ∧ (A i j).den ≤ 2 ^ b₂ := fun A hA =>
    IsoComm.word_bound hD hgen (by omega) hA
  have htabb := IsoComm.tab_commFn_bound hD hgen (gens := gens)
  have hKb₀ := IsoComm.vecs_entry_bound T htabb
  have hBβ : ∀ A ∈ B, ∀ i j, ratBits (A i j) ≤ β ∧ ratDigits w (A i j) ≤ β := fun A hA i j => by
    have := IsoAlg.ratBits_le_of_two_pow hw (hwB A hA i j)
    constructor <;> (unfold β IsoComm.centerBeta; omega)
  have hKb₁ : ∀ c ∈ K, ∀ i, (c i).num.natAbs ≤ IsoComm.kerBound d gens.length B.length D N ∧
      (c i).den ≤ IsoComm.kerBound d gens.length B.length D N := hKb₀
  have hKβ : ∀ c ∈ K, ∀ i, ratBits (c i) ≤ β ∧ ratDigits w (c i) ≤ β := fun c hc i => by
    have := IsoComm.ratBits_le_of_le hw (hKb₁ c hc i)
    constructor <;> (unfold β IsoComm.centerBeta; omega)
  have hal : alloc d gens.length B.length K.length D N =
      IsoAlgBasisW.alloc d gens.length b₂ + IsoCommW.alloc d B.length gens.length b₂ +
        IsoKerW.alloc (gens.length * (d * d)) B.length (b₂ + 1) +
        IsoCombAllW.alloc d B.length K.length β := rfl
  have hti : time d gens.length B.length K.length D N =
      IsoAlgBasisW.time d gens.length b₂ + IsoCommW.time d B.length gens.length b₂ +
        IsoKerW.time (gens.length * (d * d)) B.length (b₂ + 1) +
        IsoCombAllW.time d B.length K.length β + 40 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  unfold program
  -- the algebra basis
  wram_exec [hpG, hdd, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoAlgBasisW.exec hw (x₁.comap (natBank (k := 177) (n := 186) (by norm_num)))
    (gens := gens) (b := b₂) (f := f)
    (by show x₁.regs abBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs abHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs abFrontier = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs abDd = d; subst hx₁; wram_simp [hdd])
    (by show IsoMat.MatListAt w x₁.mem (x₁.regs abPg) gens f; rw [em₁]; subst hx₁
        wram_simp [hpG]; exact hG)
    hbitsAB (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hB₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨RB, hRB⟩ : ∃ r, y₁.regs abRes = r := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs abFrontier = F := ⟨_, rfl⟩
  have hB₁' : IsoMat.MatListAt w y₁.mem RB B F₁ := hRB ▸ hF₁ ▸ hB₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoAlgBasisW.alloc d gens.length b₂ := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 186, 177 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 186, 177 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  -- the table of the commutator equations
  wram_exec [hRB, hF₁, k₁ pg (by decide), hpG, k₁ dd (by decide), hdd, k₁ beta (by decide),
    hbeta, k₁ half (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoCommW.exec hw (x₂.comap (natBank (k := 136) (n := 186) (by norm_num)))
    (gens := gens) (B := B) (b := b₂) (f := F₁)
    (by show x₂.regs cmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs cmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs cmFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs cmDd = d; subst hx₂; wram_simp)
    (by show IsoMat.MatListAt w x₂.mem (x₂.regs cmPg) gens F₁; rw [em₂]; subst hx₂; wram_simp
        exact IsoRoundW.matListAt_mono hG hm₁ hlo₁')
    (by show IsoMat.MatListAt w x₂.mem (x₂.regs cmPb) B F₁; rw [em₂]; subst hx₂; wram_simp
        exact hB₁')
    hwB hwG hwP (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hRT₂, hT₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨RT, hRT⟩ : ∃ r, y₂.regs cmRes = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cmFrontier = F := ⟨_, rfl⟩
  have hT₂' : RatTableAt w y₂.mem RT T F₂ := hRT ▸ hF₂ ▸ hT₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoCommW.alloc d B.length gens.length b₂ := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 186, 177 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 186, 177 ≤ q.val → q ≠ pB → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, c₆, c₇, c₈, c₉, c₁₀, c₁₁, -⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq
  have k₂pB : y₂.regs pB = RB := by rw [g₂ pB (by decide)]; subst hx₂; wram_simp [hRB]
  -- the kernel
  wram_exec [hRT, hF₂, k₂ beta (by decide) (by decide) (by decide), hbeta,
    k₂ half (by decide) (by decide) (by decide), hhalf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hKA : IsoKerW.alloc T.numRows T.numCols (b₂ + 1) =
      IsoKerW.alloc (gens.length * (d * d)) B.length (b₂ + 1) := rfl
  wram_call (IsoKerW.exec hw (x₃.comap (natBank (k := 126) (n := 186) (by norm_num)))
    (M := T) (b := b₂ + 1) (f := F₂)
    (by show x₃.regs kwBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs kwHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs kwFrontier = F₂; subst hx₃; wram_simp)
    (by show RatTableAt w x₃.mem (x₃.regs kwPm) T F₂; rw [em₃]; subst hx₃; wram_simp
        exact hT₂')
    htabb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hlo₃R, hK₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  obtain ⟨RK, hRK⟩ : ∃ r, y₃.regs kwRes = r := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs kwFrontier = F := ⟨_, rfl⟩
  have hK₃' : VecListAt w y₃.mem RK K.get F₃ := hRK ▸ hF₃ ▸ hK₃
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + IsoKerW.alloc (gens.length * (d * d)) B.length (b₂ + 1) := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 186, 177 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ (by omega))
  have k₃ : ∀ q : Fin 186, 177 ≤ q.val → q ≠ pB → q ≠ pT → q ≠ frontier →
      y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c₁₂, c₁₃, c₁₄, c₁₅, -⟩ := bank_ne hq
    rw [g₃ q hq]; subst hx₃; wram_simp; exact k₂ q hq h₁ h₃
  have k₃pB : y₃.regs pB = RB := by
    rw [g₃ pB (by decide)]; subst hx₃; wram_simp; exact k₂pB
  have hTlen : IsoKerW.time T.numRows T.numCols (b₂ + 1) =
      IsoKerW.time (gens.length * (d * d)) B.length (b₂ + 1) := rfl
  -- the combinations
  wram_exec [hRK, hF₃, k₃pB, k₃ dd (by decide) (by decide) (by decide) (by decide), hdd,
    k₃ beta (by decide) (by decide) (by decide) (by decide), hbeta,
    k₃ half (by decide) (by decide) (by decide) (by decide), hhalf]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (IsoCombAllW.exec hw (x₄.comap (natBank (k := 121) (n := 186) (by norm_num)))
    (B := B) (K := K) (β := β) (f := F₃)
    (by show x₄.regs caBeta = radix w; subst hx₄; wram_simp)
    (by show x₄.regs caHalf = w / 2; subst hx₄; wram_simp)
    (by show x₄.regs caFrontier = F₃; subst hx₄; wram_simp)
    (by show x₄.regs caDd = d; subst hx₄; wram_simp)
    (by show IsoMat.MatListAt w x₄.mem (x₄.regs caPb) B F₃; rw [em₄]; subst hx₄; wram_simp
        exact IsoRoundW.matListAt_mono hB₁' (fun a ha => by rw [hm₃ a (by omega),
          hm₂ a (by omega)]) (by omega))
    (by show VecListAt w x₄.mem (x₄.regs caPk) K.get F₃; rw [em₄]; subst hx₄; wram_simp
        exact hK₃')
    hBβ hKβ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hC₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  have hr₄ : y₄.regs caRes = F₃ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs caFrontier = F := ⟨_, rfl⟩
  have hC₄' : IsoMat.MatListAt w y₄.mem F₃ (centerBasis gens) F₄ := by
    rw [hcb]; exact hF₄ ▸ hC₄
  have hlo₄' : F₃ ≤ F₄ := hF₄ ▸ hlo₄
  have hhi₄' : F₄ ≤ F₃ + IsoCombAllW.alloc d B.length K.length β := hF₄ ▸ hhi₄
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have g₄ : ∀ q : Fin 186, 177 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (by omega))
  have k₄ : ∀ q : Fin 186, 177 ≤ q.val → q ≠ pB → q ≠ pT → q ≠ pK → q ≠ frontier →
      y₄.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁₆, c₁₇, c₁₈, c₁₉, c₂₀, c₂₁⟩ := bank_ne hq
    rw [g₄ q hq]; subst hx₄; wram_simp; exact k₃ q hq h₁ h₂ h₄
  have hmall : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  wram_exec [hr₄, hF₄]
  refine ⟨by wram_simp; omega, by wram_simp; exact hC₄', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmall a ha, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [k₄ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [k₄ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [k₄ pg (by decide) (by decide) (by decide) (by decide) (by decide), hpG]
  · wram_simp; rw [k₄ dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]

/-- **The basis of the center on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 186 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (g pg)) gens f)
    (hD : 0 < D) (hgen : ∀ g' ∈ gens, IsoAlg.Scaled g' D N)
    (hfit : Fits w (f + alloc d gens.length (algBasis gens).length (centerBasis gens).length
      D N)) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time d gens.length (algBasis gens).length (centerBasis gens).length D N) ∧
      f ≤ y.regs (g res) ∧
      IsoMat.MatListAt w y.mem (y.regs (g res)) (centerBasis gens) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d gens.length (algBasis gens).length
        (centerBasis gens).length D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hG hD hgen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IsoCenterW

end SingleExponentialLIP.WordRAM
