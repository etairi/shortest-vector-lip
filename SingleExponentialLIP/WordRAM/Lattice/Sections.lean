import SingleExponentialLIP.WordRAM.Lattice.SpanBasis
import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.Algorithm.ShellChainF
import SingleExponentialLIP.Cost.Heights

/-!
# Sections, projections and integral kernels of lattices on the word RAM (Lemma 1)

Lemma 1 of the paper (*Coordinate bounds*) computes bases of integer spans, of their
intersections with rational subspaces and of their projections, with polynomial-time integer
normal forms [KB79]; Step 3 of `Shell_D` uses the section `K₁ = J ∩ W` and the projection
`K₂ = π_{W⊥} J`, and line 13 of Algorithm 1.1 the projection `J = π_{V⊥} K` of a lattice away from
the span of its shortest shell. This file implements these Level-F procedures of
`Algorithm/Lattices.lean` and `Algorithm/ShellChainF.lean` on the word RAM, exactly (same outputs),
for the derived Hermite oracle `(SquareHNFOracle.toHNFOracle O).toHermiteOracle` of a word-RAM
program `C : SquareHNFCode O` for [KB79] (the hypothesis of `WordRAM/OracleContracts.lean`), which
is called through `HNFW` (and `SpanBasisW`) by `Code.rename`:

* `IntKernelW` refines `intKernel` on an integer matrix `A : k × N` (`IntMatTableAt`): the table of
  `[A | I]` (`IntAugW`), its normal form (`HNFW`), and the rows `r, …, k - 1` of its identity part
  (`KerOut`), which are the kernel rows of the derived multiplier
  (`SectionsW.intKernel_toHermiteOracle`). The output is an `IntVecListAt`.
* `ProjBasisW` refines `projBasis G B W`: the projections `projAwayF G W B[i]` (`ProjListW`, a loop
  of `ProjAwayW`), then `SpanBasisW` on their list.
* `SectionBasisW` refines `sectionBasis G B W`: the projections (`ProjListW`), the table of
  `[sectionRows G B W | I]` (`HNFDen`, `HNFAug`), its normal form (`HNFW`) and kernel rows
  (`KerOut`), the integer combinations `intCombo B u` of the kernel vectors (`ComboW`, a loop of
  `LinComb` on coefficient vectors whose rationals point to the integers of the kernel table and to
  a shared `1`), and `SpanBasisW` on their list.
* `QuotientW` refines `quotientF H OV G B = projBasis H G B (shellOf OV G B)`: `ProjBasisW` with the
  shell list given as input. The shell itself (`gramRealize` and `shortestShellF` with the
  `VoronoiCode` of [MV13]) is not computed here.

## Heights and costs

The input entries (of `G`, `B`, `W`) have heights `ht ≤ H` (`Cost/Heights.lean`), hence at most
`2 H` bits and digits (`SectionsW.bits_of_ht`). With `m = n² + k n + r n` (`k = |B|`, `r = |W|`),
the intermediate heights are bounded at Level F with explicit constants, from the Lemma 1 bounds
of `Cost/Heights.lean`: the projections by `projHt = 33 m⁴ (H + 1)` (`ht_projAwayF_le_poly`), the
cleared projections `sectionRows G B W` by `rowsHt = (k n + 1) projHt + 2` (`ht_famRows_le`), the
kernel vectors by `kerHt = k² + k rowsHt + 2` (`ht_intKernel_le`), and their combinations by
`comboHt = k (kerHt + H + 1) + 2` (`ht_intCombo_le`); `SectionsW.ratVecListSize_le` turns these
into size bounds for `SpanBasisW`.

Every `time` is the contract's bound at the actual call arguments (`HNFW.callBound` at
`[A | I]`, `[intRows (B.map (projAwayF G W)) | I]`, `[sectionRows G B W | I]` and
`[intRows L | I]` for the list `L` of combinations), plus an explicit function `polyTime` of the
dimensions and `H`: a composition of the cost functions of the routines at the size bounds above,
which are polynomials in `n, k, r, H` (the cost functions of `HNFW` and `SpanBasisW` contain their
factorial and power-of-two entry bounds only through bit lengths `Nat.log 2 …`; no closed-form
monomial bound is proved here).
For this the cost functions of `HNFW` and `SpanBasisW` are shown monotone in all their arguments
(`SectionsW.hnfPolyTime_mono`, `hnfPolyAlloc_mono`, `spanPolyTime_mono`, `spanPolyAlloc_mono`), so
that they can be evaluated at the bounds instead of the actual sizes (`SectionsW.spanTime_le`).
The `time_le` theorems also bound the contract's part by `citedPolyBound C.c` at an explicit size,
which gives bounds depending only on `n, k, r, H` and `C.c`. The word size enters only through
`2 ≤ w` and the single `Fits` hypothesis.

## Main results

* `IntKernelW.exec`, `ProjBasisW.exec`, `SectionBasisW.exec`, `QuotientW.exec`, with
  `exec_rename` forms and `time_le`, `alloc_le`.
* The routines `KerOut`, `IntAugW`, `ProjListW`, `ComboW`, with `exec` and `exec_rename`.
* Level F: `SectionsW.intKernel_toHermiteOracle`, `SectionsW.intMatSize_augmentId`,
  `SectionsW.intMatSize_augmentId_famRows_le`, the height bounds `SectionsW.ht_projAwayF_get_le`,
  `ht_sectionRows_le`, `ht_kernel_le`, `ht_combo_le`, `combo_sizes`, and the monotonicity lemmas.

## Implementation notes

All routines follow the allocation discipline: nothing below the initial frontier `f` is written,
results lie in `[f, frontier)` with their address in `res` (as for `HNFW` and `SpanBasisW`), and
they may share data below `f`. After a call of the cited program (inside `HNFW` or `SpanBasisW`),
nothing below its final frontier is written, and the only arrays reserved before being filled (the
lists of `ProjListW` and `ComboW`) are filled while only `ProjAwayW` and `LinComb` run, whose
outputs lie entirely above their call frontiers (`SectionsW.vecAbove_of_out`); so outputs of the
cited program that share cells below its call frontier are never overwritten.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

namespace SectionsW

/-! ### Level-F glue -/

/-- The kernel matrix of the normal form `H` of `[A | I]`: the rows `r, …, k - 1` of its identity
part, for `r = HNFOut.outRank H`. -/
def kerMat {k N : ℕ} (H : Matrix (Fin k) (Fin (N + k)) ℤ) :
    Fin (k - HNFOut.outRank H) → Fin k → ℤ :=
  fun i l => H ⟨HNFOut.outRank H + i, by have := i.2; omega⟩ (Fin.natAdd N l)

/-- **`intKernel` through the derived multiplier oracle**: the rows of `kerMat` of the normal form
of `[A | I]`. -/
theorem intKernel_toHermiteOracle (O' : HNFOracle) {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
    intKernel O'.toHermiteOracle A = List.ofFn (kerMat (O'.run (augmentId A))) := rfl

/-- A table of a matrix is the table of the list of its rows. -/
theorem intVecListAt_ofFn {w : ℕ} {mem : ℕ → ℕ} {p f R k : ℕ} {M : Fin R → Fin k → ℤ}
    (h : IntMatTableAt w mem p (Matrix.of M) f) : IntVecListAt w mem p (List.ofFn M) f := by
  obtain ⟨hsz, hr, hc, hent⟩ := intMatTableAt_iff.1 h
  unfold IntVecListAt
  refine intMatTableAt_iff.2 ⟨by rw [List.length_ofFn]; exact hsz,
    by rw [List.length_ofFn]; exact hr, hc, fun i j => ?_⟩
  have hi : (i : ℕ) < R := i.2.trans_eq List.length_ofFn
  have e : (Matrix.of fun i : Fin (List.ofFn M).length => (List.ofFn M)[i]) i j = M ⟨i, hi⟩ j := by
    rw [Matrix.of_apply, Fin.getElem_fin, List.getElem_ofFn]
  rw [e]
  exact hent ⟨i, hi⟩ j

/-- A list of vectors equal, entry by entry, to a family of vectors. -/
theorem vecListAt_get_of {w : ℕ} {mem : ℕ → ℕ} {p f R n : ℕ} {V : Fin R → Fin n → ℚ}
    {L : List (Vec n)} (hlen : L.length = R)
    (hL : ∀ (i : ℕ) (hi : i < L.length) (hR : i < R), L[i] = V ⟨i, hR⟩)
    (h : VecListAt w mem p V f) : VecListAt w mem p L.get f := by
  subst hlen
  have e : L.get = V := funext fun i => by rw [List.get_eq_getElem]; exact hL i i.2 i.2
  rw [e]
  exact h

/-- The projected list is the projected family. -/
theorem vecListAt_map_projAwayF {w : ℕ} {mem : ℕ → ℕ} {p f n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)}
    (h : VecListAt w mem p (fun i : Fin B.length => projAwayF G W (B.get i)) f) :
    VecListAt w mem p (B.map (projAwayF G W)).get f :=
  vecListAt_get_of (List.length_map _) (fun i hi hR => by
    rw [List.getElem_map, List.get_eq_getElem]) h

/-- The list of combinations of the kernel vectors is the family of combinations of the rows of the
kernel matrix. -/
theorem vecListAt_map_intCombo {w : ℕ} {mem : ℕ → ℕ} {p f n R : ℕ} {B : List (Vec n)}
    {M : Fin R → Fin B.length → ℤ}
    (h : VecListAt w mem p (fun i : Fin R => intCombo B (M i)) f) :
    VecListAt w mem p ((List.ofFn M).map (intCombo B)).get f :=
  vecListAt_get_of (by rw [List.length_map, List.length_ofFn]) (fun i hi hR => by
    rw [List.getElem_map, List.getElem_ofFn]) h

/-- The combination with rational coefficients `(u j : ℚ)` is the integer combination. -/
theorem sum_intCast_smul_eq_intCombo {n : ℕ} (B : List (Vec n)) (u : Fin B.length → ℤ) :
    (∑ j, ((u j : ℤ) : ℚ) • B.get j) = intCombo B u :=
  Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℚ (u j) (B.get j)

/-! ### Memory lemmas -/

/-- The integer `0` in the two cells `[0, 0]` (sign, empty block). -/
theorem intAt_zero_cells {w : ℕ} {m : ℕ → ℕ} {p F : ℕ} (h₀ : m p = 0) (h₁ : m (p + 1) = 0)
    (hF : p + 2 ≤ F) : IntAt w m p 0 F := by
  refine ⟨by rw [h₀]; rfl, ?_⟩
  rw [Int.natAbs_zero]
  exact ⟨holds_zero h₁, by unfold blockEnd; rw [digitLen_zero]; omega⟩

/-- The integer `1` in the three cells `[0, 1, 1]` (sign, block `[1, 1]`). -/
theorem intAt_one_cells {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p F : ℕ} (h₀ : m p = 0)
    (h₁ : m (p + 1) = 1) (h₂ : m (p + 2) = 1) (hF : p + 3 ≤ F) : IntAt w m p 1 F := by
  refine ⟨by rw [h₀]; rfl, ?_⟩
  rw [Int.natAbs_one]
  exact ⟨NatAddBit.holds_one hw h₁ (by rw [show p + 1 + 1 = p + 2 by omega]; exact h₂),
    by unfold blockEnd; rw [NatAddBit.digitLen_one hw]; omega⟩

/-- A vector written by a routine at `F` whose cells, rationals and their blocks lie above their
pointers (the output convention of `ProjAwayW` and `LinComb`) is a vector above any `L ≤ F`. -/
theorem vecAbove_of_out {w : ℕ} {mem : ℕ → ℕ} {F F' n L : ℕ} {v : Fin n → ℚ} (hL : L ≤ F)
    (hv : VecAt w mem F v F')
    (habove : ∀ i : Fin n, F + n + 1 ≤ mem (F + 1 + i) ∧
      mem (F + 1 + i) + 2 ≤ mem (mem (F + 1 + i)) ∧
      mem (F + 1 + i) + 2 ≤ mem (mem (F + 1 + i) + 1)) :
    HNFOut.VecAbove w mem F v L F' := by
  obtain ⟨hv₁, hv₂, hv₃⟩ := hv
  refine ⟨hL, hv₁, hv₂, fun j => ⟨by have := (habove j).1; omega, by
    have := (habove j).1; have := (habove j).2.1; omega, by
    have := (habove j).1; have := (habove j).2.2; omega, hv₃ j⟩⟩

/-- **The size of `[A | I]`**: `intMatSize [A | I] = intMatSize A + k + k²` (the identity block
adds `k` columns and `k²` entries of bit length `1`). -/
theorem intMatSize_augmentId {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
    intMatSize (augmentId A) = intMatSize A + k + k * k := by
  unfold intMatSize
  have hone : ∀ i l : Fin k, intBitSize ((1 : Matrix (Fin k) (Fin k) ℤ) i l) = 1 := by
    intro i l
    rw [Matrix.one_apply]
    split_ifs <;> simp [intBitSize]
  have hrow : ∀ i : Fin k, ∑ c : Fin (N + k), intBitSize (augmentId A i c) =
      ∑ j : Fin N, intBitSize (A i j) + k := by
    intro i
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [augmentId_castAdd]
    · rw [Finset.sum_congr rfl fun l _ => by rw [augmentId_natAdd, hone]]
      simp
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **The size of `[famRows P | I]`** for a family of `k` vectors of length `n` with numerators and
denominators at most `2^b` (the family version of `SpanBasisW.intMatSize_augmentId_intRows_le`). -/
theorem intMatSize_augmentId_famRows_le {k n b : ℕ} {P : Fin k → Vec n}
    (hb : ∀ a c, (P a c).num.natAbs ≤ 2 ^ b ∧ (P a c).den ≤ 2 ^ b) :
    intMatSize (augmentId (famRows P)) ≤ SpanBasisW.augSize k n b := by
  have hent : ∀ a c, intBitSize (augmentId (famRows P) a c) ≤ (k * n + 1) * b + 1 := by
    intro a c
    have h := SpanBasisW.augmentId_famRows_natAbs_le hb a c
    have h2 := Nat.log_mono_right (b := 2) h
    rw [Nat.log_pow (by norm_num)] at h2
    unfold intBitSize
    exact Nat.succ_le_succ h2
  unfold intMatSize SpanBasisW.augSize
  have hrow : ∀ a, ∑ c, intBitSize (augmentId (famRows P) a c) ≤
      (n + k) * ((k * n + 1) * b + 1) := fun a =>
    (Finset.sum_le_sum fun c _ => hent a c).trans (by simp)
  have hall : ∑ a, ∑ c, intBitSize (augmentId (famRows P) a c) ≤
      k * ((n + k) * ((k * n + 1) * b + 1)) :=
    (Finset.sum_le_sum fun a _ => hrow a).trans (by simp)
  omega

/-! ### Heights and bit lengths -/

/-- **Bits from heights**: `ratBits q ≤ 2 ht q`. -/
theorem ratBits_le_two_mul_ht (q : ℚ) : ratBits q ≤ 2 * ht q := by
  have hmax := max_add_two_le_two_pow_ht q
  have h1 : q.num.natAbs < 2 ^ ht q := by have := le_max_left q.num.natAbs q.den; omega
  have h2 : q.den < 2 ^ ht q := by have := le_max_right q.num.natAbs q.den; omega
  have h3 : Nat.log 2 q.num.natAbs < ht q := by
    rcases Nat.eq_zero_or_pos q.num.natAbs with h | h
    · rw [h, Nat.log_zero_right]; have := two_le_ht q; omega
    · exact Nat.log_lt_of_lt_pow (by omega) h1
  have h4 : Nat.log 2 q.den < ht q := Nat.log_lt_of_lt_pow q.den_pos.ne' h2
  unfold ratBits
  omega

/-- **Digits from bits**: `ratDigits w q ≤ ratBits q`. -/
theorem ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  unfold ratDigits ratBits
  have := digitLen_le_log hw q.num.natAbs
  have := digitLen_le_log hw q.den
  omega

/-- Numerator and denominator from the height. -/
theorem num_den_le_of_ht_le {q : ℚ} {h : ℕ} (hq : ht q ≤ h) :
    q.num.natAbs ≤ 2 ^ h ∧ q.den ≤ 2 ^ h :=
  ⟨(natAbs_num_le_two_pow_ht q).trans (Nat.pow_le_pow_right (by norm_num) hq),
    (den_le_two_pow_ht q).trans (Nat.pow_le_pow_right (by norm_num) hq)⟩

/-- **Size of a list of vectors** from a height bound on its entries. -/
theorem ratVecListSize_le {n : ℕ} {L : List (Vec n)} {h : ℕ} (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ h) :
    SpanBasisW.ratVecListSize L ≤ L.length + n + L.length * (n * (2 * h)) := by
  unfold SpanBasisW.ratVecListSize
  have hs : (L.map fun v => ∑ j, ratBits (v j)).sum ≤ L.length * (n * (2 * h)) := by
    have := List.sum_le_length_nsmul (L.map fun v => ∑ j, ratBits (v j)) (n * (2 * h))
      (fun a ha => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
        calc ∑ j, ratBits (v j) ≤ ∑ _j : Fin n, 2 * h :=
              Finset.sum_le_sum fun j _ => (ratBits_le_two_mul_ht _).trans (by
                have := hL v hv j; omega)
          _ = n * (2 * h) := by simp)
    rwa [List.length_map, smul_eq_mul] at this
  omega

/-- The bound `m = n² + k n + r n` on the numbers of entries of `G`, `B` and `W`. -/
def entryBound (n k r : ℕ) : ℕ := n * n + k * n + r * n

/-- The height bound `33 m⁴ (H + 1)` of the projections `π_{W⊥} B[i]` (`ht_projAwayF_le_poly`). -/
def projHt (n k r H : ℕ) : ℕ := 33 * entryBound n k r ^ 4 * (H + 1)

/-- The height bound `(k n + 1) projHt + 2` of the cleared projections `sectionRows G B W`
(`ht_famRows_le`). -/
def rowsHt (n k r H : ℕ) : ℕ := (k * n + 1) * projHt n k r H + 2

/-- The height bound `k² + k rowsHt + 2` of the integral kernel of `sectionRows G B W`
(`ht_intKernel_le`). -/
def kerHt (n k r H : ℕ) : ℕ := k * k + k * rowsHt n k r H + 2

/-- The height bound `k (kerHt + H + 1) + 2` of the combinations of `B` by the kernel vectors
(`ht_intCombo_le`). -/
def comboHt (n k r H : ℕ) : ℕ := k * (kerHt n k r H + H + 1) + 2

section Heights

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} {H : ℕ}

/-- **Heights of the projections** `π_{W⊥} B[i]`. -/
theorem ht_projAwayF_get_le (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (i : Fin B.length) (j : Fin n) :
    ht (projAwayF G W (B.get i) j) ≤ projHt n B.length W.length H :=
  ht_projAwayF_le_poly (m := entryBound n B.length W.length) (by unfold entryBound; omega)
    (by unfold entryBound; omega) hG hW (hB _ (List.get_mem B i)) j

/-- **Heights of the cleared projections** `sectionRows G B W`. -/
theorem ht_sectionRows_le (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (i : Fin B.length) (j : Fin n) :
    ht (sectionRows G B W i j : ℚ) ≤ rowsHt n B.length W.length H :=
  ht_famRows_le (P := fun i => projAwayF G W (B.get i))
    (fun i j => ht_projAwayF_get_le hG hB hW i j)
    i j

/-- **Heights of the integral kernel** of `sectionRows G B W`. -/
theorem ht_kernel_le (O' : HNFOracle) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H)
    {u : Fin B.length → ℤ} (hu : u ∈ intKernel O'.toHermiteOracle (sectionRows G B W))
    (l : Fin B.length) : ht (u l : ℚ) ≤ kerHt n B.length W.length H :=
  ht_intKernel_le O' _ (ht_sectionRows_le hG hB hW) hu l

/-- **Heights of the combinations** of `B` by the kernel vectors. -/
theorem ht_combo_le (O' : HNFOracle) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H)
    {x : Vec n} (hx : x ∈ (intKernel O'.toHermiteOracle (sectionRows G B W)).map (intCombo B))
    (j : Fin n) : ht (x j) ≤ comboHt n B.length W.length H := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  exact ht_intCombo_le hB (fun l => ht_kernel_le O' hG hB hW hu l) j

/-- **Heights of the projected list** `B.map (projAwayF G W)`. -/
theorem ht_mem_map_projAwayF_le (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    ∀ x ∈ B.map (projAwayF G W), ∀ j, ht (x j) ≤ projHt n B.length W.length H := by
  intro x hx j
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact ht_projAwayF_le_poly (m := entryBound n B.length W.length) (by unfold entryBound; omega)
    (by unfold entryBound; omega) hG hW (hB b hb) j

/-- Bits of the inputs from their heights. -/
theorem bits_of_ht {w : ℕ} (hw : 2 ≤ w) {q : ℚ} {h : ℕ} (hq : ht q ≤ h) :
    ratBits q ≤ 2 * h ∧ ratDigits w q ≤ 2 * h :=
  ⟨(ratBits_le_two_mul_ht q).trans (by omega),
    (ratDigits_le_ratBits hw q).trans ((ratBits_le_two_mul_ht q).trans (by omega))⟩

/-- **The list of combinations** `(intKernel (sectionRows G B W)).map (intCombo B)`: at most
`|B|` vectors, of size at most `|B| + n + |B| n (2 comboHt)`. -/
theorem combo_sizes (O' : HNFOracle) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    ((intKernel O'.toHermiteOracle (sectionRows G B W)).map (intCombo B)).length ≤ B.length ∧
      SpanBasisW.ratVecListSize ((intKernel O'.toHermiteOracle (sectionRows G B W)).map
        (intCombo B)) ≤
        B.length + n + B.length * (n * (2 * comboHt n B.length W.length H)) := by
  have hlen : ((intKernel O'.toHermiteOracle (sectionRows G B W)).map (intCombo B)).length ≤
      B.length := by
    rw [List.length_map]; exact length_intKernel_le _ _
  refine ⟨hlen, (ratVecListSize_le fun x hx j => ht_combo_le O' hG hB hW hx j).trans ?_⟩
  have := Nat.mul_le_mul_right (n * (2 * comboHt n B.length W.length H)) hlen
  omega

end Heights

/-! ### Monotonicity of the cost polynomials -/

/-- `stageEntryBound` is monotone in all its arguments. -/
theorem stageEntryBound_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    stageEntryBound m n b ≤ stageEntryBound m' n' b' := by
  unfold stageEntryBound
  have h : min m n ≤ min m' n' := min_le_min hm hn
  exact Nat.mul_le_mul (Nat.factorial_le (by omega))
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- `(a ^ e) ^ k` is monotone in `a ≥ 1`, `e` and `k`. -/
theorem pow_pow_mono {a e e' k k' : ℕ} (ha : 1 ≤ a) (he : e ≤ e') (hk : k ≤ k') :
    (a ^ e) ^ k ≤ (a ^ e') ^ k' := by
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right ha (Nat.mul_le_mul he hk)

/-- `x ^ k` is monotone in `x ≥ 1` and `k`. -/
theorem pow_mono_both {x x' k k' : ℕ} (hx : 1 ≤ x) (hxx : x ≤ x') (hk : k ≤ k') :
    x ^ k ≤ x' ^ k' :=
  (Nat.pow_le_pow_left hxx k).trans (Nat.pow_le_pow_right (by omega) hk)

/-- The stage bound of `HNFW` as a natural number. -/
theorem stageBound_eq (k s : ℕ) :
    HNFW.stageBound k s = k * (k * k ! * (k ! * (2 ^ s) ^ k) ^ k) * (k ! * (2 ^ s) ^ k) := by
  unfold HNFW.stageBound hnfRedBound
  have e : ((k : ℤ) * (k * (k ! : ℤ) * ((k ! : ℤ) * ((2 ^ s : ℕ) : ℤ) ^ k) ^ k) *
      ((k ! : ℤ) * ((2 ^ s : ℕ) : ℤ) ^ k)) =
      ((k * (k * k ! * (k ! * (2 ^ s) ^ k) ^ k) * (k ! * (2 ^ s) ^ k) : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, Int.toNat_natCast]

/-- `HNFW.stageBound` is monotone. -/
theorem stageBound_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    HNFW.stageBound k s ≤ HNFW.stageBound k' s' := by
  rw [stageBound_eq, stageBound_eq]
  have hX : k ! * (2 ^ s) ^ k ≤ k' ! * (2 ^ s') ^ k' :=
    Nat.mul_le_mul (Nat.factorial_le hk) (pow_pow_mono (by norm_num) hs hk)
  have hX₁ : 1 ≤ k ! * (2 ^ s) ^ k :=
    Nat.mul_le_mul (Nat.factorial_pos k) (Nat.one_le_pow _ _ (Nat.one_le_two_pow))
  have hY := pow_mono_both hX₁ hX hk
  have hf := Nat.factorial_le hk
  gcongr

/-- `HNFW.elimBound` is monotone. -/
theorem elimBound_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N') (hs : s ≤ s') :
    HNFW.elimBound k N s ≤ HNFW.elimBound k' N' s' :=
  stageEntryBound_mono hk hN (Nat.pow_le_pow_right (by norm_num) hs)

/-- `HNFW.elimBits` is monotone. -/
theorem elimBits_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N') (hs : s ≤ s') :
    HNFW.elimBits k N s ≤ HNFW.elimBits k' N' s' := by
  unfold HNFW.elimBits
  have := elimBound_mono hk hN hs
  gcongr

/-- **`HNFW.polyTime` is monotone** in the dimensions and the size. -/
theorem hnfPolyTime_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N') (hs : s ≤ s') :
    HNFW.polyTime k N s ≤ HNFW.polyTime k' N' s' := by
  have h₁ := elimBits_mono hk hN hs
  have h₂ := stageBound_mono hk hs
  have h₃ := elimBound_mono hk hN hs
  have h₄ : HNFLift.sizeL k (HNFW.stageBound k s) (HNFW.elimBound k N s) ≤
      HNFLift.sizeL k' (HNFW.stageBound k' s') (HNFW.elimBound k' N' s') := by
    unfold HNFLift.sizeL
    gcongr
  unfold HNFW.polyTime HNFFront.time BareissElimColsW.time BareissStepW.time BareissEntry.time
    HNFFront.scanTime HNFBack.time HNFGather.time HNFRedLoop.time HNFRedStep.time
    HNFRedStep.rowTime HNFRedStep.cellTime HNFRedStep.quotTime HNFLift.time HNFLift.rowTime
    HNFLift.entryTime HNFLift.dotTime RatMake.time
  gcongr

/-- **`HNFW.polyAlloc` is monotone** in the dimensions and the size. -/
theorem hnfPolyAlloc_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N') (hs : s ≤ s') :
    HNFW.polyAlloc k N s ≤ HNFW.polyAlloc k' N' s' := by
  have h₁ := elimBits_mono hk hN hs
  have h₂ := stageBound_mono hk hs
  have h₃ := elimBound_mono hk hN hs
  have h₄ : HNFLift.sizeL k (HNFW.stageBound k s) (HNFW.elimBound k N s) ≤
      HNFLift.sizeL k' (HNFW.stageBound k' s') (HNFW.elimBound k' N' s') := by
    unfold HNFLift.sizeL
    gcongr
  unfold HNFW.polyAlloc HNFFront.alloc BareissElimColsW.alloc BareissStepW.alloc
    BareissEntry.alloc HNFBack.alloc HNFRedLoop.alloc HNFRedStep.alloc HNFRedStep.rowAlloc
    HNFRedStep.cellAlloc HNFRedStep.quotAlloc HNFLift.alloc HNFLift.entryAlloc HNFLift.dotAlloc
    RatMake.alloc
  gcongr

/-- `SpanBasisW.zBound` is monotone. -/
theorem zBound_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    SpanBasisW.zBound m n b ≤ SpanBasisW.zBound m' n' b' := by
  unfold SpanBasisW.zBound
  have h₁ : (2 ^ ((m * n + 1) * b)) ^ m ≤ (2 ^ ((m' * n' + 1) * b')) ^ m' :=
    pow_pow_mono (by norm_num) (by gcongr) hm
  have h₂ := Nat.factorial_le hm
  gcongr

/-- **`SpanBasisW.polyTime` is monotone** in the dimensions and the size. -/
theorem spanPolyTime_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hS : S ≤ S') :
    SpanBasisW.polyTime m n S ≤ SpanBasisW.polyTime m' n' S' := by
  have h₁ := zBound_mono hm hn hS
  unfold SpanBasisW.polyTime HNFDen.time HNFDen.cellTime HNFDen.sizeL HNFAug.time
    HNFAug.cellTime HNFAug.sizeL HNFOut.time HNFOut.sizeL HNFOut.entryTime RatMake.time
  gcongr

/-- **`SpanBasisW.polyAlloc` is monotone** in the dimensions and the size. -/
theorem spanPolyAlloc_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hS : S ≤ S') :
    SpanBasisW.polyAlloc m n S ≤ SpanBasisW.polyAlloc m' n' S' := by
  have h₁ := zBound_mono hm hn hS
  unfold SpanBasisW.polyAlloc HNFDen.alloc HNFDen.cellAlloc HNFDen.sizeL HNFAug.alloc
    HNFAug.cellAlloc HNFAug.sizeL HNFOut.alloc HNFOut.sizeL HNFOut.entryAlloc RatMake.alloc
  gcongr

/-- `SpanBasisW.augSize` is monotone. -/
theorem augSize_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hS : S ≤ S') :
    SpanBasisW.augSize m n S ≤ SpanBasisW.augSize m' n' S' := by
  unfold SpanBasisW.augSize
  gcongr

variable {O : SquareHNFOracle} in
/-- **`SpanBasisW.time` at bounded arguments**: for a list of at most `k` vectors of size at most
`S`, the contract's bound at the actual call argument plus the polynomial parts at `(k, n, S)`. -/
theorem spanTime_le (C : SquareHNFCode O) {n k S : ℕ} {L : List (Vec n)} (hk : L.length ≤ k)
    (hS : SpanBasisW.ratVecListSize L ≤ S) :
    SpanBasisW.time C L ≤ HNFW.callBound C (augmentId (intRows L)) +
      HNFW.polyTime k (n + k) (SpanBasisW.augSize k n S) + SpanBasisW.polyTime k n S := by
  unfold SpanBasisW.time HNFW.time
  have h₁ := SpanBasisW.intMatSize_augmentId_intRows_le L
  have h₂ : SpanBasisW.augSize L.length n (SpanBasisW.ratVecListSize L) ≤
      SpanBasisW.augSize k n S := augSize_mono hk le_rfl hS
  have h₃ := hnfPolyTime_mono hk (by omega : n + L.length ≤ n + k) (h₁.trans h₂)
  have h₄ := spanPolyTime_mono hk (le_refl n) hS
  omega

variable {O : SquareHNFOracle} in
/-- **`SpanBasisW.alloc` at bounded arguments**. -/
theorem spanAlloc_le (C : SquareHNFCode O) {n k S : ℕ} {L : List (Vec n)} (hk : L.length ≤ k)
    (hS : SpanBasisW.ratVecListSize L ≤ S) :
    SpanBasisW.alloc C L ≤ HNFW.callBound C (augmentId (intRows L)) +
      HNFW.polyAlloc k (n + k) (SpanBasisW.augSize k n S) + SpanBasisW.polyAlloc k n S := by
  unfold SpanBasisW.alloc HNFW.alloc
  have h₁ := SpanBasisW.intMatSize_augmentId_intRows_le L
  have h₂ : SpanBasisW.augSize L.length n (SpanBasisW.ratVecListSize L) ≤
      SpanBasisW.augSize k n S := augSize_mono hk le_rfl hS
  have h₃ := hnfPolyAlloc_mono hk (by omega : n + L.length ≤ n + k) (h₁.trans h₂)
  have h₄ := spanPolyAlloc_mono hk (le_refl n) hS
  omega

variable {O : SquareHNFOracle} in
/-- The contract's bound at `[intRows L | I]` is at most the cited bound at `augSize k n S`. -/
theorem callBound_intRows_le (C : SquareHNFCode O) {n k S : ℕ} {L : List (Vec n)}
    (hk : L.length ≤ k) (hS : SpanBasisW.ratVecListSize L ≤ S) :
    HNFW.callBound C (augmentId (intRows L)) ≤ citedPolyBound C.c (SpanBasisW.augSize k n S) :=
  (HNFW.callBound_le C _).trans (HNFW.citedPolyBound_mono C.c
    ((SpanBasisW.intMatSize_augmentId_intRows_le L).trans (augSize_mono hk le_rfl hS)))

end SectionsW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### The kernel rows of a normal form: `KerOut` -/

namespace KerOut

open SectionsW

/-- The bank of `HNFOut.cntLoop` (registers `0, …, 79`). -/
abbrev gO : Fin 80 → Fin 100 := natBank (by norm_num)
/-- The number of columns of the count (bank register `HNFOut.nc2`). -/
abbrev cNc2 : Fin 100 := 69
/-- The first pointer cell of the count (bank register `HNFOut.hbase`). -/
abbrev cHbase : Fin 100 := 70
/-- The number of leading columns of the count (bank register `HNFOut.nn`). -/
abbrev cNn : Fin 100 := 59
/-- Constant one of the count (bank register `HNFOut.one`). -/
abbrev cOne : Fin 100 := 65
/-- Constant zero of the count (bank register `HNFOut.zero`). -/
abbrev cZero : Fin 100 := 67
/-- The number of rows of the count (bank register `HNFOut.mm`). -/
abbrev cMm : Fin 100 := 68
/-- The row counter of the count (bank register `HNFOut.ii`). -/
abbrev cIi : Fin 100 := 71
/-- The result of the count (bank register `HNFOut.cnt`). -/
abbrev cCnt : Fin 100 := 64
/-- Input: the address of the table of `H` (preserved). -/
abbrev ph : Fin 100 := 80
/-- Input: the number `N` of leading columns (preserved). -/
abbrev nn : Fin 100 := 81
/-- The frontier. -/
abbrev frontier : Fin 100 := 82
/-- Output: the address of the table of the kernel rows. -/
abbrev res : Fin 100 := 83
/-- Constant one. -/
abbrev one : Fin 100 := 84
/-- Constant two. -/
abbrev two : Fin 100 := 85
/-- The number `k` of rows. -/
abbrev kk : Fin 100 := 86
/-- The number `N + k` of columns. -/
abbrev nc : Fin 100 := 87
/-- The first pointer cell of the input table. -/
abbrev sbase : Fin 100 := 88
/-- The rank `r`. -/
abbrev rr : Fin 100 := 89
/-- The number `k - r` of kernel rows. -/
abbrev rk : Fin 100 := 90
/-- The first pointer cell of the new table. -/
abbrev tbase : Fin 100 := 91
/-- The row counter. -/
abbrev ii : Fin 100 := 92
/-- The column counter. -/
abbrev jj : Fin 100 := 93
/-- Scratch. -/
abbrev tmp : Fin 100 := 94
/-- Address scratch. -/
abbrev addr : Fin 100 := 95
/-- The pointer copied. -/
abbrev v : Fin 100 := 96
/-- Constant zero. -/
abbrev zero : Fin 100 := 97

/-- Copy the pointer of entry `(r + i, N + j)` of the input into entry `(i, j)` of the new
table. -/
def cellBody : Code .standard 100 := ram[
  tmp ← rr + ii; tmp ← tmp * nc; tmp ← tmp + nn; tmp ← tmp + jj; addr ← sbase + tmp; v ← *addr;
  tmp ← ii * kk; tmp ← tmp + jj; addr ← tbase + tmp; *addr ← v; jj ← jj + one ]

/-- The loop over the columns of a kernel row. -/
def cellLoop : Code .standard 100 := .loop (.lt jj kk) cellBody

/-- One kernel row. -/
def rowBody : Code .standard 100 := ram[ jj ← #0; ⟪cellLoop⟫; ii ← ii + one ]

/-- The loop over the kernel rows. -/
def rowsLoop : Code .standard 100 := .loop (.lt ii rk) rowBody

/-- **The kernel rows of a normal form**: the rank `r` (the rows with a nonzero leading part,
`HNFOut.cntLoop`), then the header of a `(k - r) × k` table at the frontier and the pointers of
the entries `(r + i, N + j)` of the input (the integers are shared). -/
def program : Code .standard 100 := ram[
  one ← #1; two ← #2; zero ← #0; kk ← *ph; addr ← ph + one; nc ← *addr; sbase ← ph + two;
  cNc2 ← nc; cHbase ← sbase; cNn ← nn; cOne ← one; cZero ← zero; cMm ← kk; cIi ← zero;
  cCnt ← zero;
  ⟪HNFOut.cntLoop.rename gO⟫;
  rr ← cCnt; rk ← kk - rr;
  res ← frontier; *res ← rk; addr ← res + one; *addr ← kk; tbase ← res + two;
  tmp ← rk * kk; frontier ← tbase + tmp; ii ← #0; ⟪rowsLoop⟫ ]

/-- The instruction bound, for `k` rows and `N` leading columns. -/
def time (k N : ℕ) : ℕ := k * (N * 14 + 8) + k * (k * 13 + 6) + 40

/-- The cells allocated at the frontier. -/
def alloc (k : ℕ) : ℕ := 2 + k * k

/-- The registers written by the loop over the columns. -/
def cellRegs : List (Fin 100) := [tmp, addr, v, jj]

/-- The invariant of the loop over the columns of kernel row `i`. -/
def CellInv (k N r pH f i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 100) (j : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, q ∉ cellRegs → y.regs q = x₀.regs q) ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.mem f = k - r ∧ y.mem (f + 1) = k ∧
    ∀ i' j', j' < k → (i' < i ∨ i' = i ∧ j' < j) →
      y.mem (f + 2 + (i' * k + j')) = M₀ (pH + 2 + ((r + i') * (N + k) + N + j'))

private theorem cell_step {w k N r pH f i : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 100} (hi : r + i < k)
    (hx₀ii : x₀.regs ii = i) (hx₀rr : x₀.regs rr = r) (hx₀nc : x₀.regs nc = N + k)
    (hx₀nn : x₀.regs nn = N) (hx₀kk : x₀.regs kk = k) (hx₀sb : x₀.regs sbase = pH + 2)
    (hx₀tb : x₀.regs tbase = f + 2) (hx₀one : x₀.regs one = 1)
    (hsz : pH + 2 + k * (N + k) ≤ f) (hfit : Fits w (f + 2 + k * k)) (y : Data 100)
    (hy : CellInv k N r pH f i M₀ x₀ (y.regs jj) y) (hj : y.regs jj < k) :
    ∃ z, ExecWithin w cellBody y z 11 ∧ CellInv k N r pH f i M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hdone ⊢
  have hyii : y.regs ii = i := (hfz ii (by decide)).trans hx₀ii
  have hyrr : y.regs rr = r := (hfz rr (by decide)).trans hx₀rr
  have hync : y.regs nc = N + k := (hfz nc (by decide)).trans hx₀nc
  have hynn : y.regs nn = N := (hfz nn (by decide)).trans hx₀nn
  have hykk : y.regs kk = k := (hfz kk (by decide)).trans hx₀kk
  have hysb : y.regs sbase = pH + 2 := (hfz sbase (by decide)).trans hx₀sb
  have hytb : y.regs tbase = f + 2 := (hfz tbase (by decide)).trans hx₀tb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hs : (r + i) * (N + k) + (N + jv) < k * (N + k) := rowMajor_lt hi (by omega)
  have ht : i * k + jv < k * k := rowMajor_lt (by omega) hj
  have hkk : k ≤ k * (N + k) := Nat.le_mul_of_pos_right _ (by omega)
  have hfit' : Fits w f := hfit.of_le (by omega)
  have h₀ : Fits w (r + i) := hfit'.of_le (by omega)
  have h₁ : Fits w ((r + i) * (N + k)) := hfit'.of_le (by omega)
  have h₁' : Fits w ((r + i) * (N + k) + N) := hfit'.of_le (by omega)
  have h₂ : Fits w ((r + i) * (N + k) + N + jv) := hfit'.of_le (by omega)
  have h₃ : Fits w (pH + 2 + ((r + i) * (N + k) + N + jv)) := hfit'.of_le (by omega)
  have h₄ : Fits w (i * k) := hfit.of_le (by omega)
  have h₅ : Fits w (i * k + jv) := hfit.of_le (by omega)
  have h₆ : Fits w (f + 2 + (i * k + jv)) := hfit.of_le (by omega)
  have h₇ : Fits w (jv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pH + 2 + ((r + i) * (N + k) + N + jv)) =
      M₀ (pH + 2 + ((r + i) * (N + k) + N + jv)) := hyM _ (by omega)
  unfold cellBody
  wram_exec [hyrr, hyii, hync, hynn, hjv, hysb, hrd, hykk, hytb, hyone]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, ?_, ?_, fun i' j' hj' hlex => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
    wram_simp
    exact hfz q hq
  · wram_simp
    exact hyM a ha
  · wram_simp
    exact hyf
  · wram_simp
    exact hyf1
  · by_cases hcur : i' = i ∧ j' = jv
    · obtain ⟨h1, h2⟩ := hcur
      subst h1 h2
      wram_simp
    · have hor : i ≠ i' ∨ jv ≠ j' := by
        by_cases h : i = i'
        · exact Or.inr fun h' => hcur ⟨h.symm, h'.symm⟩
        · exact Or.inl h
      have hne : f + 2 + (i * k + jv) ≠ f + 2 + (i' * k + j') := by
        have := rowMajor_ne (l := k) (i := i) (i' := i') hj hj' hor
        omega
      have hlex' : i' < i ∨ i' = i ∧ j' < jv := by omega
      wram_simp
      exact hdone i' j' hj' hlex'

/-- The loop over the columns of kernel row `i`. -/
private theorem cells_exec {w k N r pH f i : ℕ} {M₀ : ℕ → ℕ} (x : Data 100) (hi : r + i < k)
    (hii : x.regs ii = i) (hrr : x.regs rr = r) (hnc : x.regs nc = N + k) (hnn : x.regs nn = N)
    (hkk : x.regs kk = k) (hsb : x.regs sbase = pH + 2) (htb : x.regs tbase = f + 2)
    (hone : x.regs one = 1) (hjj : x.regs jj = 0) (hsz : pH + 2 + k * (N + k) ≤ f)
    (hfit : Fits w (f + 2 + k * k)) (hx : CellInv k N r pH f i M₀ x 0 x) :
    ∃ y, ExecWithin w cellLoop x y (k * 13 + 2) ∧ CellInv k N r pH f i M₀ x k y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := jj) (limit := kk) (N := k)
    (T := 11) (body := cellBody) (x := x)
    (fun j y => CellInv k N r pH f i M₀ x j y)
    (fun y hy => (hy.1 kk (by decide)).trans hkk)
    (fun y hy hj => cell_step hi hii hrr hnc hnn hkk hsb htb hone hsz hfit y hy hj)
    (by omega) (by rw [hjj]; exact hx)
  rw [hjj, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), hyI⟩

/-- The registers written by the loop over the rows. -/
def rowRegs : List (Fin 100) := [tmp, addr, v, jj, ii]

/-- The invariant of the loop over the kernel rows. -/
def RowsInv (k N r pH f : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 100) (i : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, q ∉ rowRegs → y.regs q = x₀.regs q) ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.mem f = k - r ∧ y.mem (f + 1) = k ∧
    ∀ i' j', j' < k → i' < i →
      y.mem (f + 2 + (i' * k + j')) = M₀ (pH + 2 + ((r + i') * (N + k) + N + j'))

private theorem row_step {w k N r pH f : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 100}
    (hx₀rr : x₀.regs rr = r) (hx₀nc : x₀.regs nc = N + k) (hx₀nn : x₀.regs nn = N)
    (hx₀kk : x₀.regs kk = k) (_hx₀rk : x₀.regs rk = k - r) (hx₀sb : x₀.regs sbase = pH + 2)
    (hx₀tb : x₀.regs tbase = f + 2) (hx₀one : x₀.regs one = 1)
    (hsz : pH + 2 + k * (N + k) ≤ f) (hfit : Fits w (f + 2 + k * k)) (y : Data 100)
    (hy : RowsInv k N r pH f M₀ x₀ (y.regs ii) y) (hi : y.regs ii < k - r) :
    ∃ z, ExecWithin w rowBody y z (k * 13 + 4) ∧ RowsInv k N r pH f M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hdone ⊢
  have hyrr : y.regs rr = r := (hfz rr (by decide)).trans hx₀rr
  have hync : y.regs nc = N + k := (hfz nc (by decide)).trans hx₀nc
  have hynn : y.regs nn = N := (hfz nn (by decide)).trans hx₀nn
  have hykk : y.regs kk = k := (hfz kk (by decide)).trans hx₀kk
  have hysb : y.regs sbase = pH + 2 := (hfz sbase (by decide)).trans hx₀sb
  have hytb : y.regs tbase = f + 2 := (hfz tbase (by decide)).trans hx₀tb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hkk : k ≤ k * (N + k) := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have e : y₁.regs ii = iv ∧ y₁.regs rr = r ∧ y₁.regs nc = N + k ∧ y₁.regs nn = N ∧
      y₁.regs kk = k ∧ y₁.regs sbase = pH + 2 ∧ y₁.regs tbase = f + 2 ∧ y₁.regs one = 1 ∧
      y₁.regs jj = 0 ∧ y₁.mem = y.mem := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, rfl⟩ <;>
      wram_simp [hiv, hyrr, hync, hynn, hykk, hysb, hytb, hyone]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have hI : CellInv k N r pH f iv M₀ y₁ 0 y₁ :=
    ⟨fun _ _ => rfl, fun a ha => by rw [e₁₀]; exact hyM a ha, by rw [e₁₀]; exact hyf,
      by rw [e₁₀]; exact hyf1, fun i' j' hj' hlex => by rw [e₁₀]; exact hdone i' j' hj' (by omega)⟩
  wram_call (cells_exec y₁ (by omega) e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ hsz hfit hI) with y₂ hI₂
  obtain ⟨hfz₂, hM₂, hf₂, hf₂1, hdone₂⟩ := hI₂
  have k₂ii : y₂.regs ii = iv := (hfz₂ ii (by decide)).trans e₁
  have k₂one : y₂.regs one = 1 := (hfz₂ one (by decide)).trans e₈
  wram_exec [k₂ii, k₂one]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, ?_, ?_, fun i' j' hj' hi' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hq'
    have hc : q ∉ cellRegs := by
      simp only [cellRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₁, b₂, b₃, b₄⟩
    have h1 : y₁.regs q = y.regs q := by subst hy₁; wram_simp
    wram_simp
    rw [hfz₂ q hc, h1]
    exact hfz q hq
  · wram_simp
    exact hM₂ a ha
  · wram_simp
    exact hf₂
  · wram_simp
    exact hf₂1
  · wram_simp
    exact hdone₂ i' j' hj' (by omega)

/-- The loop over the kernel rows. -/
private theorem rows_exec {w k N r pH f : ℕ} {M₀ : ℕ → ℕ} (x : Data 100)
    (hrr : x.regs rr = r) (hnc : x.regs nc = N + k) (hnn : x.regs nn = N) (hkk : x.regs kk = k)
    (hrk : x.regs rk = k - r) (hsb : x.regs sbase = pH + 2) (htb : x.regs tbase = f + 2)
    (hone : x.regs one = 1) (hii : x.regs ii = 0) (hsz : pH + 2 + k * (N + k) ≤ f)
    (hfit : Fits w (f + 2 + k * k)) (hx : RowsInv k N r pH f M₀ x 0 x) :
    ∃ y, ExecWithin w rowsLoop x y ((k - r) * (k * 13 + 6) + 2) ∧
      RowsInv k N r pH f M₀ x (k - r) y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := rk)
    (N := k - r) (T := k * 13 + 4) (body := rowBody) (x := x)
    (fun i y => RowsInv k N r pH f M₀ x i y)
    (fun y hy => (hy.1 rk (by decide)).trans hrk)
    (fun y hy hi => row_step hrr hnc hnn hkk hrk hsb htb hone hsz hfit y hy hi)
    (by omega) (by rw [hii]; exact hx)
  rw [hii, Nat.sub_zero] at hy
  have ht : k * 13 + 4 + 2 = k * 13 + 6 := rfl
  rw [ht] at hy
  exact ⟨y, hy, hyI⟩

/-- **The kernel rows of a normal form on the word RAM.** For the table of an integer matrix
`H : k × (N + k)` at `ph` below the frontier `f` and `N` in `nn`, the program writes at `f` the
table of `kerMat H`, the rows `r, …, k - 1` of the identity part of `H` for the rank
`r = HNFOut.outRank H` (sharing the integers of `H`), within `time k N` instructions and at most
`alloc k` cells. Memory below `f` and the registers `ph`, `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {k N f : ℕ} {H : Matrix (Fin k) (Fin (N + k)) ℤ}
    (hf : x.regs frontier = f) (hH : IntMatTableAt w x.mem (x.regs ph) H f)
    (hnn : x.regs nn = N) (hfit : Fits w (f + alloc k)) :
    ∃ y, ExecWithin w program x y (time k N) ∧ y.regs res = f ∧
      IntMatTableAt w y.mem f (Matrix.of (kerMat H)) (y.regs frontier) ∧
      f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs ph = x.regs ph ∧ y.regs nn = N := by
  obtain ⟨pH, hpH⟩ : ∃ p, x.regs ph = p := ⟨_, rfl⟩
  rw [hpH] at hH ⊢
  obtain ⟨hHsz, hHk, hHn, hHcell⟩ := intMatTableAt_iff.1 hH
  unfold alloc at hfit ⊢
  unfold time
  have hfit' : Fits w (f + 2 + k * k) := hfit.of_le (by omega)
  have hF : Fits w f := hfit.of_le (by omega)
  have h₁ : Fits w (pH + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (pH + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpH, hHk, hHn, hnn]
  refine WP.name fun x₁ hx₁ => ?_
  -- the rank
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (HNFOut.count_exec hw (x₁.comap gO) (pH := pH) (F := f) (H := H)
    (by rw [show (x₁.comap gO).mem = x.mem by rw [Data.comap_mem, em₁]]; exact hH)
    (by show x₁.regs cNc2 = N + k; subst hx₁; wram_simp [hHn])
    (by show x₁.regs cHbase = pH + 2; subst hx₁; wram_simp [hpH])
    (by show x₁.regs cNn = N; subst hx₁; wram_simp [hnn])
    (by show x₁.regs cOne = 1; subst hx₁; wram_simp)
    (by show x₁.regs cZero = 0; subst hx₁; wram_simp)
    (by show x₁.regs cMm = k; subst hx₁; wram_simp [hHk])
    (by show x₁.regs cIi = 0; subst hx₁; wram_simp)
    (by show x₁.regs cCnt = 0; subst hx₁; wram_simp) hF)
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, -, hcnt₁⟩, hout₁⟩
  have hcnt₁' : y₁.regs cCnt = HNFOut.outRank H := hcnt₁
  have hrk := HNFOut.outRank_le H
  have g₁ : ∀ q : Fin 100, 80 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs kk = k ∧ y₁.regs nc = N + k ∧ y₁.regs sbase = pH + 2 ∧ y₁.regs nn = N ∧
      y₁.regs one = 1 ∧ y₁.regs two = 2 ∧ y₁.regs frontier = f ∧ y₁.regs ph = pH := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hpH, hHk, hHn, hnn, hf]
  obtain ⟨k₁kk, k₁nc, k₁sb, k₁nn, k₁one, k₁two, k₁fr, k₁ph⟩ := k₁
  have hm₁' : y₁.mem = x.mem := by rw [hm₁, em₁]
  have h₃ : Fits w (f + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (f + 2) := hfit.of_le (by omega)
  have h₅ : Fits w ((k - HNFOut.outRank H) * k) := hfit.of_le (by
    have := Nat.mul_le_mul_right k (Nat.sub_le k (HNFOut.outRank H)); omega)
  have h₆ : Fits w (f + 2 + (k - HNFOut.outRank H) * k) := hfit.of_le (by
    have := Nat.mul_le_mul_right k (Nat.sub_le k (HNFOut.outRank H)); omega)
  have hkk : k ≤ k * (N + k) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have h₇ : Fits w (k - HNFOut.outRank H) := hfit.of_le (by omega)
  wram_exec [hcnt₁', k₁kk, k₁nc, k₁sb, k₁nn, k₁one, k₁two, k₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have e : x₂.regs rr = HNFOut.outRank H ∧ x₂.regs nc = N + k ∧ x₂.regs nn = N ∧
      x₂.regs kk = k ∧ x₂.regs rk = k - HNFOut.outRank H ∧ x₂.regs sbase = pH + 2 ∧
      x₂.regs tbase = f + 2 ∧ x₂.regs one = 1 ∧ x₂.regs ii = 0 ∧ x₂.regs res = f ∧
      x₂.regs frontier = f + 2 + (k - HNFOut.outRank H) * k ∧ x₂.regs ph = pH := by
    subst hx₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hcnt₁', k₁kk, k₁nc, k₁sb, k₁nn, k₁one, k₁two, k₁fr, k₁ph]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have em : ∀ a < f, x₂.mem a = x.mem a := by
    intro a ha
    subst hx₂
    wram_simp
    rw [hm₁']
  have em₂ : x₂.mem f = k - HNFOut.outRank H := by subst hx₂; wram_simp [hcnt₁', k₁kk]
  have em₃ : x₂.mem (f + 1) = k := by subst hx₂; wram_simp [k₁kk]
  have hI : RowsInv k N (HNFOut.outRank H) pH f x.mem x₂ 0 x₂ :=
    ⟨fun _ _ => rfl, em, em₂, em₃, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  wram_call (rows_exec x₂ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ hHsz hfit' hI) with y₂ hI₂
  obtain ⟨hfz₂, hM₂, hf₂, hf₂1, hdone₂⟩ := hI₂
  have k₂res : y₂.regs res = f := (hfz₂ res (by decide)).trans e₁₀
  have k₂fr : y₂.regs frontier = f + 2 + (k - HNFOut.outRank H) * k :=
    (hfz₂ frontier (by decide)).trans e₁₁
  have k₂ph : y₂.regs ph = pH := (hfz₂ ph (by decide)).trans e₁₂
  have k₂nn : y₂.regs nn = N := (hfz₂ nn (by decide)).trans e₃
  have hR : (k - HNFOut.outRank H) * k ≤ k * k :=
    Nat.mul_le_mul_right k (Nat.sub_le k (HNFOut.outRank H))
  have hT : (k - HNFOut.outRank H) * (k * 13 + 6) ≤ k * (k * 13 + 6) :=
    Nat.mul_le_mul_right _ (Nat.sub_le k (HNFOut.outRank H))
  refine ⟨by omega, k₂res, ?_, by omega, by omega, hM₂, k₂ph, k₂nn⟩
  rw [intMatTableAt_iff, k₂fr]
  refine ⟨le_rfl, hf₂, hf₂1, fun i j => ?_⟩
  rw [hdone₂ i j j.2 i.2, Matrix.of_apply]
  have hri : HNFOut.outRank H + (i : ℕ) < k := by have := i.2; omega
  have hc := hHcell ⟨HNFOut.outRank H + i, hri⟩ (Fin.natAdd N j)
  simp only [Fin.val_natAdd] at hc
  have e₀ : pH + 2 + ((HNFOut.outRank H + i) * (N + k) + N + j) =
      pH + 2 + ((HNFOut.outRank H + i) * (N + k) + (N + j)) := by omega
  rw [e₀]
  exact (hc.mono_mem hM₂).mono (by omega)

/-- `KerOut.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 100 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k N f : ℕ} {H : Matrix (Fin k) (Fin (N + k)) ℤ} (hf : x.regs (g frontier) = f)
    (hH : IntMatTableAt w x.mem (x.regs (g ph)) H f) (hnn : x.regs (g nn) = N)
    (hfit : Fits w (f + alloc k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k N) ∧ y.regs (g res) = f ∧
      IntMatTableAt w y.mem f (Matrix.of (kerMat H)) (y.regs (g frontier)) ∧
      f + 2 ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g ph) = x.regs (g ph) ∧ y.regs (g nn) = N ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hH hnn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end KerOut

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### Appending the identity to an integer table: `IntAugW` -/

namespace IntAugW

open SectionsW

/-- Input: the address of the table of `A` (preserved). -/
abbrev pa : Fin 20 := 0
/-- The frontier. -/
abbrev frontier : Fin 20 := 1
/-- Output: the address of the table of `[A | I]`. -/
abbrev res : Fin 20 := 2
/-- Constant one. -/
abbrev one : Fin 20 := 3
/-- Constant two. -/
abbrev two : Fin 20 := 4
/-- Constant zero. -/
abbrev zero : Fin 20 := 5
/-- The number `k` of rows. -/
abbrev kk : Fin 20 := 6
/-- The number `N` of columns of `A`. -/
abbrev nn : Fin 20 := 7
/-- The number `N + k` of columns of `[A | I]`. -/
abbrev nc2 : Fin 20 := 8
/-- The first pointer cell of the input table. -/
abbrev sbase : Fin 20 := 9
/-- The first pointer cell of the new table. -/
abbrev tbase : Fin 20 := 10
/-- The address of the shared integer `0`. -/
abbrev p0 : Fin 20 := 11
/-- The address of the shared integer `1`. -/
abbrev p1 : Fin 20 := 12
/-- The row counter. -/
abbrev ii : Fin 20 := 13
/-- The column counter of the `A` part. -/
abbrev jj : Fin 20 := 14
/-- The column counter of the identity part. -/
abbrev ll : Fin 20 := 15
/-- Scratch. -/
abbrev tmp : Fin 20 := 16
/-- Address scratch. -/
abbrev addr : Fin 20 := 17
/-- The pointer stored. -/
abbrev v : Fin 20 := 18

/-- Entry `(i, j)`, `j < N`: the pointer of entry `(i, j)` of `A`. -/
def cellBody : Code .standard 20 := ram[
  tmp ← ii * nn; tmp ← tmp + jj; addr ← sbase + tmp; v ← *addr;
  tmp ← ii * nc2; tmp ← tmp + jj; addr ← tbase + tmp; *addr ← v; jj ← jj + one ]

/-- The loop over the columns of `A`. -/
def cellLoop : Code .standard 20 := .loop (.lt jj nn) cellBody

/-- Store the pointer in `v` as entry `(i, N + l)` and advance. -/
def idStore : Code .standard 20 := ram[
  tmp ← ii * nc2; tmp ← tmp + nn; tmp ← tmp + ll; addr ← tbase + tmp; *addr ← v;
  ll ← ll + one ]

/-- Entry `(i, N + l)`: the shared `1` if `l = i`, the shared `0` otherwise. -/
def idBody : Code .standard 20 := ram[ if ll = ii then [ v ← p1 ] else [ v ← p0 ]; ⟪idStore⟫ ]

/-- The loop over the identity block. -/
def idLoop : Code .standard 20 := .loop (.lt ll kk) idBody

/-- Row `i`. -/
def rowBody : Code .standard 20 := ram[ jj ← #0; ⟪cellLoop⟫; ll ← #0; ⟪idLoop⟫; ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 20 := .loop (.lt ii kk) rowBody

/-- **The table of `[A | I]`**: the shared integers `0` (at `f`) and `1` (at `f + 2`), the header
`k, N + k` at `f + 5`, then every row: the pointers of `A` (integers shared) and of the identity. -/
def program : Code .standard 20 := ram[
  one ← #1; two ← #2; zero ← #0;
  kk ← *pa; addr ← pa + one; nn ← *addr; nc2 ← nn + kk; sbase ← pa + two;
  p0 ← frontier; *p0 ← zero; addr ← p0 + one; *addr ← zero;
  p1 ← p0 + two; *p1 ← zero; addr ← p1 + one; *addr ← one; addr ← addr + one; *addr ← one;
  res ← addr + one; *res ← kk; addr ← res + one; *addr ← nc2; tbase ← res + two;
  tmp ← kk * nc2; frontier ← tbase + tmp;
  ii ← #0; ⟪rowsLoop⟫ ]

/-- The instruction bound, for `k` rows and `N` columns. -/
def time (k N : ℕ) : ℕ := k * (N * 11 + k * 12 + 9) + 30

/-- The cells allocated at the frontier. -/
def alloc (k N : ℕ) : ℕ := 7 + (N + k) + k * (N + k)

/-- Entry `(i', c')` of the new table holds its pointer: that of `A i' c'` for `c' < N`, otherwise
the shared `1` (at `f + 2`) on the diagonal of the identity block and the shared `0` (at `f`)
off it. -/
def CellDone (k N pA f : ℕ) (M₀ mem : ℕ → ℕ) (i' c' : ℕ) : Prop :=
  mem (f + 7 + (i' * (N + k) + c')) =
    if c' < N then M₀ (pA + 2 + (i' * N + c')) else if i' = c' - N then f + 2 else f

/-- The registers written by the loops. -/
def loopRegs : List (Fin 20) := [ii, jj, ll, tmp, addr, v]

/-- The invariant of the loops over row `i`: the cells before `(i, c)` are done. -/
def RowInv (k N pA f i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 20) (c : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ∉ loopRegs → y.regs q = x₀.regs q) ∧ y.regs ii = i ∧
    (∀ a < f + 7, y.mem a = M₀ a) ∧
    ∀ i' c', c' < N + k → (i' < i ∨ i' = i ∧ c' < c) → CellDone k N pA f M₀ y.mem i' c'

private theorem cell_step {w k N pA f i : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 20} (hi : i < k)
    (hx₀nn : x₀.regs nn = N) (hx₀nc2 : x₀.regs nc2 = N + k) (hx₀sb : x₀.regs sbase = pA + 2)
    (hx₀tb : x₀.regs tbase = f + 7) (hx₀one : x₀.regs one = 1)
    (hsz : pA + 2 + k * N ≤ f) (hfit : Fits w (f + 7 + k * (N + k))) (y : Data 20)
    (hy : RowInv k N pA f i M₀ x₀ (y.regs jj) y) (hj : y.regs jj < N) :
    ∃ z, ExecWithin w cellBody y z 9 ∧ RowInv k N pA f i M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyi, hyM, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hdone ⊢
  have hynn : y.regs nn = N := (hfz nn (by decide)).trans hx₀nn
  have hync2 : y.regs nc2 = N + k := (hfz nc2 (by decide)).trans hx₀nc2
  have hysb : y.regs sbase = pA + 2 := (hfz sbase (by decide)).trans hx₀sb
  have hytb : y.regs tbase = f + 7 := (hfz tbase (by decide)).trans hx₀tb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hs : i * N + jv < k * N := rowMajor_lt hi hj
  have ht : i * (N + k) + jv < k * (N + k) := rowMajor_lt hi (by omega)
  have h₁ : Fits w (i * N) := hfit.of_le (by omega)
  have h₂ : Fits w (i * N + jv) := hfit.of_le (by omega)
  have h₃ : Fits w (pA + 2 + (i * N + jv)) := hfit.of_le (by omega)
  have h₄ : Fits w (i * (N + k)) := hfit.of_le (by omega)
  have h₅ : Fits w (i * (N + k) + jv) := hfit.of_le (by omega)
  have h₆ : Fits w (f + 7 + (i * (N + k) + jv)) := hfit.of_le (by omega)
  have h₇ : Fits w (jv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pA + 2 + (i * N + jv)) = M₀ (pA + 2 + (i * N + jv)) := hyM _ (by omega)
  unfold cellBody
  wram_exec [hyi, hynn, hjv, hysb, hrd, hync2, hytb, hyone]
  refine ⟨⟨fun q hq => ?_, by wram_simp [hyi], fun a ha => ?_, fun i' c' hc' hlex => ?_⟩,
    by wram_simp⟩
  · have hq' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hq'
    wram_simp
    exact hfz q hq
  · wram_simp
    exact hyM a ha
  · unfold CellDone
    by_cases hcur : i' = i ∧ c' = jv
    · obtain ⟨h1, h2⟩ := hcur
      subst h1 h2
      wram_simp
      rw [ite_eq_left hj]
    · have hor : i ≠ i' ∨ jv ≠ c' := by
        by_cases h : i = i'
        · exact Or.inr fun h' => hcur ⟨h.symm, h'.symm⟩
        · exact Or.inl h
      have hne : f + 7 + (i * (N + k) + jv) ≠ f + 7 + (i' * (N + k) + c') := by
        have := rowMajor_ne (l := N + k) (i := i) (i' := i') (by omega) hc' hor
        omega
      have hlex' : i' < i ∨ i' = i ∧ c' < jv := by omega
      wram_simp
      exact hdone i' c' hc' hlex'

private theorem id_step {w k N pA f i : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 20} (hi : i < k)
    (hx₀one : x₀.regs one = 1) (hx₀nc2 : x₀.regs nc2 = N + k) (hx₀nn : x₀.regs nn = N)
    (hx₀tb : x₀.regs tbase = f + 7) (hx₀p0 : x₀.regs p0 = f) (hx₀p1 : x₀.regs p1 = f + 2)
    (hfit : Fits w (f + 7 + k * (N + k))) (y : Data 20)
    (hy : RowInv k N pA f i M₀ x₀ (N + y.regs ll) y) (hl : y.regs ll < k) :
    ∃ z, ExecWithin w idBody y z 10 ∧ RowInv k N pA f i M₀ x₀ (N + (y.regs ll + 1)) z ∧
      z.regs ll = y.regs ll + 1 := by
  obtain ⟨hfz, hyi, hyM, hdone⟩ := hy
  obtain ⟨lv, hlv⟩ : ∃ v, y.regs ll = v := ⟨_, rfl⟩
  rw [hlv] at hl hdone ⊢
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hync2 : y.regs nc2 = N + k := (hfz nc2 (by decide)).trans hx₀nc2
  have hynn : y.regs nn = N := (hfz nn (by decide)).trans hx₀nn
  have hytb : y.regs tbase = f + 7 := (hfz tbase (by decide)).trans hx₀tb
  have hyp0 : y.regs p0 = f := (hfz p0 (by decide)).trans hx₀p0
  have hyp1 : y.regs p1 = f + 2 := (hfz p1 (by decide)).trans hx₀p1
  have hidx : i * (N + k) + (N + lv) < k * (N + k) := rowMajor_lt hi (by omega)
  have hf₁ : Fits w (i * (N + k)) := hfit.of_le (by omega)
  have hf₂ : Fits w (i * (N + k) + N) := hfit.of_le (by omega)
  have hf₃ : Fits w (i * (N + k) + N + lv) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 7 + (i * (N + k) + N + lv)) := hfit.of_le (by omega)
  have hf₅ : Fits w (lv + 1) := hfit.of_le (by omega)
  have hfinish : ∀ V : ℕ, V = (if i = lv then f + 2 else f) → ∀ y₁ : Data 20,
      (∀ q : Fin 20, q ≠ v → y₁.regs q = y.regs q) → y₁.mem = y.mem → y₁.regs v = V →
      ∃ z, ExecWithin w idStore y₁ z 6 ∧ RowInv k N pA f i M₀ x₀ (N + (lv + 1)) z ∧
        z.regs ll = lv + 1 := by
    intro V hV y₁ hr hm hv
    have e : y₁.regs ii = i ∧ y₁.regs nc2 = N + k ∧ y₁.regs nn = N ∧ y₁.regs ll = lv ∧
        y₁.regs tbase = f + 7 ∧ y₁.regs one = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr _ (by decide)]
      exacts [hyi, hync2, hynn, hlv, hytb, hyone]
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    refine WP.exists_execWithin ?_
    unfold idStore
    wram_exec [e₁, e₂, e₃, e₄, e₅, e₆, hv]
    refine ⟨⟨fun q hq => ?_, by wram_simp [e₁], fun a ha => ?_, fun i' c' hc' hlex => ?_⟩,
      by wram_simp⟩
    · have hq' := hq
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hq'
      wram_simp
      rw [hr q b₆]
      exact hfz q hq
    · wram_simp; rw [hm]; exact hyM a ha
    · unfold CellDone
      by_cases hcur : i' = i ∧ c' = N + lv
      · obtain ⟨h1, h2⟩ := hcur
        have e : f + 7 + (i' * (N + k) + c') = f + 7 + (i * (N + k) + N + lv) := by
          rw [h1, h2]; omega
        rw [e]
        wram_simp
        rw [hV, h1, h2, ite_eq_right (show ¬ (N + lv < N) by omega),
          show N + lv - N = lv by omega]
      · have hlex' : i' < i ∨ i' = i ∧ c' < N + lv := by omega
        have hor : i ≠ i' ∨ N + lv ≠ c' := by
          by_cases h : i = i'
          · exact Or.inr fun h' => hcur ⟨h.symm, h'.symm⟩
          · exact Or.inl h
        have hne : f + 7 + (i * (N + k) + N + lv) ≠ f + 7 + (i' * (N + k) + c') := by
          have := rowMajor_ne (l := N + k) (i := i) (i' := i') (j := N + lv) (j' := c')
            (by omega) hc' hor
          omega
        wram_simp
        rw [hm]
        exact hdone i' c' hc' hlex'
  unfold idBody
  by_cases hil : lv = i
  · wram_exec [hlv, hyi, hil, hyp1]
    refine WP.name fun y₁ hy₁ => ?_
    wram_call (hfinish (f + 2) (by rw [ite_eq_left hil.symm]) y₁
      (fun q hq => by subst hy₁; wram_simp) (by subst hy₁; rfl) (by subst hy₁; wram_simp))
      with z ⟨hzI, hzl⟩
    exact ⟨by omega, hzI, hzl⟩
  · wram_exec [hlv, hyi, hil, hyp0]
    refine WP.name fun y₁ hy₁ => ?_
    wram_call (hfinish f (by rw [ite_eq_right (fun h => hil h.symm)]) y₁
      (fun q hq => by subst hy₁; wram_simp) (by subst hy₁; rfl) (by subst hy₁; wram_simp))
      with z ⟨hzI, hzl⟩
    exact ⟨by omega, hzI, hzl⟩

/-- The invariant of the loop over the rows. -/
def RowsInv (k N pA f : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 20) (i : ℕ) (y : Data 20) : Prop :=
  (∀ q : Fin 20, q ∉ loopRegs → y.regs q = x₀.regs q) ∧ (∀ a < f + 7, y.mem a = M₀ a) ∧
    ∀ i' < i, ∀ c' < N + k, CellDone k N pA f M₀ y.mem i' c'

private theorem row_step {w k N pA f : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 20}
    (hx₀one : x₀.regs one = 1) (hx₀kk : x₀.regs kk = k) (hx₀nn : x₀.regs nn = N)
    (hx₀nc2 : x₀.regs nc2 = N + k) (hx₀sb : x₀.regs sbase = pA + 2)
    (hx₀tb : x₀.regs tbase = f + 7) (hx₀p0 : x₀.regs p0 = f) (hx₀p1 : x₀.regs p1 = f + 2)
    (hsz : pA + 2 + k * N ≤ f) (hfit : Fits w (f + 7 + k * (N + k))) (y : Data 20)
    (hy : RowsInv k N pA f M₀ x₀ (y.regs ii) y) (hi : y.regs ii < k) :
    ∃ z, ExecWithin w rowBody y z (N * 11 + k * 12 + 7) ∧
      RowsInv k N pA f M₀ x₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hyM, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hdone ⊢
  have hkk : k ≤ k * (N + k) := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hI : RowInv k N pA f iv M₀ x₀ (y₁.regs jj) y₁ := by
    have hjj : y₁.regs jj = 0 := by subst hy₁; wram_simp
    rw [hjj]
    refine ⟨fun q hq => ?_, by subst hy₁; wram_simp [hiv],
      fun a ha => by subst hy₁; wram_simp; exact hyM a ha, fun i' c' hc' hlex => ?_⟩
    · have hq' := hq
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hq'
      subst hy₁; wram_simp; exact hfz q hq
    · rcases hlex with h | ⟨-, h⟩
      · subst hy₁; exact hdone i' h c' hc'
      · omega
  have hy₁jj : y₁.regs jj = 0 := by subst hy₁; wram_simp
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn) (N := N)
    (T := 9) (body := cellBody) (fun j y => RowInv k N pA f iv M₀ x₀ j y)
    (fun y hy => (hy.1 nn (by decide)).trans hx₀nn)
    (fun y hy hj => cell_step hi hx₀nn hx₀nc2 hx₀sb hx₀tb hx₀one hsz hfit y hy hj)
    (by omega) hI
  rw [hy₁jj, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have hI₂ : RowInv k N pA f iv M₀ x₀ (N + z₁.regs ll) z₁ := by
    have hll : z₁.regs ll = 0 := by subst hz₁; wram_simp
    rw [hll, Nat.add_zero]
    obtain ⟨hzfz, hzi, hzM, hzdone⟩ := hzI
    refine ⟨fun q hq => ?_, by subst hz₁; wram_simp [hzi],
      fun a ha => by subst hz₁; wram_simp; exact hzM a ha,
      fun i' c' hc' hlex => by subst hz₁; exact hzdone i' c' hc' hlex⟩
    have hq' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hq'
    subst hz₁; wram_simp; exact hzfz q hq
  have hz₁ll : z₁.regs ll = 0 := by subst hz₁; wram_simp
  obtain ⟨z₂, hz₂, hz₂I, -⟩ := ExecWithin.loop_count (index := ll) (limit := kk) (N := k)
    (T := 10) (body := idBody) (fun l y => RowInv k N pA f iv M₀ x₀ (N + l) y)
    (fun y hy => (hy.1 kk (by decide)).trans hx₀kk)
    (fun y hy hl => id_step hi hx₀one hx₀nc2 hx₀nn hx₀tb hx₀p0 hx₀p1 hfit y hy hl)
    (by omega) hI₂
  rw [hz₁ll, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  obtain ⟨hzfz, hzi, hzM, hzdone⟩ := hz₂I
  have hzone : z₂.regs one = 1 := (hzfz one (by decide)).trans hx₀one
  wram_exec [hzi, hzone]
  refine ⟨⟨fun q hq => ?_, fun a ha => by wram_simp; exact hzM a ha, fun i' hi' c' hc' => ?_⟩,
    by wram_simp⟩
  · have hq' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hq'
    wram_simp; exact hzfz q hq
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
    · exact hzdone i' c' hc' (Or.inl h)
    · exact hzdone i' c' hc' (Or.inr ⟨rfl, by omega⟩)

/-- **The table of `[A | I]` on the word RAM.** For the table of an integer matrix `A : k × N` at
`pa` below the frontier `f`, the program writes the shared integers `0` and `1` at `f` and
`f + 2` and the table of `augmentId A` at `f + 5` (sharing the integers of `A`), within
`time k N` instructions, and advances the frontier to `f + alloc k N`. Memory below `f` and the
register `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 20) {k N f : ℕ} {A : Matrix (Fin k) (Fin N) ℤ}
    (hf : x.regs frontier = f) (hA : IntMatTableAt w x.mem (x.regs pa) A f)
    (hfit : Fits w (f + alloc k N)) :
    ∃ y, ExecWithin w program x y (time k N) ∧ y.regs res = f + 5 ∧
      IntMatTableAt w y.mem (f + 5) (augmentId A) (y.regs frontier) ∧
      y.regs frontier = f + 7 + k * (N + k) ∧ y.regs frontier ≤ f + alloc k N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  obtain ⟨hAsz, hAk, hAn, hAcell⟩ := intMatTableAt_iff.1 hA
  unfold alloc at hfit ⊢
  unfold time
  have hfit' : Fits w (f + 7 + k * (N + k)) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfa : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfa2 : Fits w (pA + 2) := hfit.of_le (by omega)
  have hfnm : Fits w (N + k) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 2 + 1 + 1 + 1 + 2) := hfit.of_le (by omega)
  have hf₈ : Fits w (k * (N + k)) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + 1 + 1 + 1 + 2 + k * (N + k)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hAk, hAn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have e : x₀.regs one = 1 ∧ x₀.regs kk = k ∧ x₀.regs nn = N ∧ x₀.regs nc2 = N + k ∧
      x₀.regs sbase = pA + 2 ∧ x₀.regs tbase = f + 7 ∧ x₀.regs p0 = f ∧ x₀.regs p1 = f + 2 ∧
      x₀.regs ii = 0 ∧ x₀.regs res = f + 5 ∧ x₀.regs frontier = f + 7 + k * (N + k) ∧
      x₀.regs pa = pA := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpA, hAk, hAn, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have c₀ : x₀.mem f = 0 ∧ x₀.mem (f + 1) = 0 ∧ x₀.mem (f + 2) = 0 ∧ x₀.mem (f + 3) = 1 ∧
      x₀.mem (f + 4) = 1 ∧ x₀.mem (f + 5) = k ∧ x₀.mem (f + 5 + 1) = N + k := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hAk, hAn]
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := c₀
  have hI : RowsInv k N pA f x₀.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₉]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := kk) (N := k)
    (T := N * 11 + k * 12 + 7) (body := rowBody) (fun i y => RowsInv k N pA f x₀.mem x₀ i y)
    (fun y hy => (hy.1 kk (by decide)).trans e₂)
    (fun y hy hi => row_step e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ hAsz hfit' y hy hi) (by omega) hI
  rw [e₉, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyM, hydone⟩ := hyI
  have k₁ : y.regs res = f + 5 := (hyfz res (by decide)).trans e₁₀
  have k₂ : y.regs frontier = f + 7 + k * (N + k) := (hyfz frontier (by decide)).trans e₁₁
  have k₃ : y.regs pa = pA := (hyfz pa (by decide)).trans e₁₂
  have ht : k * (N * 11 + k * 12 + 7 + 2) = k * (N * 11 + k * 12 + 9) := rfl
  refine ⟨by omega, k₁, ?_, k₂, by omega, fun a ha => by rw [hyM a (by omega), hm₀ a ha], k₃⟩
  rw [k₂]
  refine intMatTableAt_iff.2 ⟨by omega, by rw [hyM _ (by omega), c₆],
    by rw [hyM _ (by omega), c₇], fun i c => ?_⟩
  have hdn := hydone i i.2 c c.2
  unfold CellDone at hdn
  rw [show f + 5 + 2 + (↑i * (N + k) + ↑c) = f + 7 + (↑i * (N + k) + ↑c) by omega, hdn]
  by_cases hc : (c : ℕ) < N
  · rw [ite_eq_left hc, HNFAug.augmentId_apply_lt _ i c hc, hm₀ _ (by
      have := rowMajor_lt i.2 hc
      omega)]
    have h := hAcell i ⟨c, hc⟩
    refine (h.mono_mem fun a ha => ?_).mono (by omega)
    rw [hyM a (by omega), hm₀ a ha]
  · rw [ite_eq_right hc, HNFAug.augmentId_apply_ge _ i c (by omega)]
    by_cases hd : (i : ℕ) = (c : ℕ) - N
    · rw [ite_eq_left hd, ite_eq_left hd]
      exact intAt_one_cells hw (by rw [hyM _ (by omega), c₃]) (by rw [hyM _ (by omega), c₄])
        (by rw [hyM _ (by omega), c₅]) (by omega)
    · rw [ite_eq_right hd, ite_eq_right hd]
      exact intAt_zero_cells (by rw [hyM _ (by omega), c₁]) (by rw [hyM _ (by omega), c₂])
        (by omega)

/-- `IntAugW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k N f : ℕ} {A : Matrix (Fin k) (Fin N) ℤ} (hf : x.regs (g frontier) = f)
    (hA : IntMatTableAt w x.mem (x.regs (g pa)) A f) (hfit : Fits w (f + alloc k N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k N) ∧ y.regs (g res) = f + 5 ∧
      IntMatTableAt w y.mem (f + 5) (augmentId A) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 7 + k * (N + k) ∧ y.regs (g frontier) ≤ f + alloc k N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IntAugW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### The projections of a list of vectors: `ProjListW` -/

namespace ProjListW

open SectionsW RatVec

/-- The Gram matrix of `ProjAwayW` (bank register `ProjAwayW.pg`). -/
abbrev pPg : Fin 170 := 143
/-- The list of vectors of `ProjAwayW` (bank register `ProjAwayW.pv`). -/
abbrev pPv : Fin 170 := 144
/-- The vector of `ProjAwayW` (bank register `ProjAwayW.px`). -/
abbrev pPx : Fin 170 := 145
/-- The radix of `ProjAwayW` (bank register `ProjAwayW.beta`). -/
abbrev pBeta : Fin 170 := 146
/-- The half width of `ProjAwayW` (bank register `ProjAwayW.half`). -/
abbrev pHalf : Fin 170 := 147
/-- The frontier of `ProjAwayW` (bank register `ProjAwayW.frontier`). -/
abbrev pFrontier : Fin 170 := 148
/-- The result of `ProjAwayW` (bank register `ProjAwayW.res`). -/
abbrev pRes : Fin 170 := 149
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 170 := 155
/-- Address of the list `B` (preserved). -/
abbrev pb : Fin 170 := 156
/-- Address of the list `W` (preserved). -/
abbrev pw : Fin 170 := 157
/-- The radix (preserved). -/
abbrev beta : Fin 170 := 158
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 170 := 159
/-- The frontier. -/
abbrev frontier : Fin 170 := 160
/-- The result: the address of the list of projections, the initial frontier. -/
abbrev res : Fin 170 := 161
/-- Constant one. -/
abbrev one : Fin 170 := 162
/-- Constant two. -/
abbrev two : Fin 170 := 163
/-- The number `k` of vectors of `B`. -/
abbrev cnt : Fin 170 := 164
/-- The dimension `n`. -/
abbrev dim : Fin 170 := 165
/-- The index `i` of the vector projected. -/
abbrev idx : Fin 170 := 166
/-- Scratch. -/
abbrev t : Fin 170 := 167
/-- Scratch. -/
abbrev s : Fin 170 := 168

/-- The vector `i`: the projection `projAwayF G W B[i]` (`ProjAwayW`), whose address goes into the
cell `f + 2 + i` of the list. -/
def body : Code .standard 170 := ram[
  t ← pb + two; t ← t + idx; t ← *t;
  pPg ← pg; pPv ← pw; pPx ← t; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪ProjAwayW.program.rename (natBank (by norm_num))⟫;
  t ← pRes; s ← res + two; s ← s + idx; *s ← t; frontier ← pFrontier; idx ← idx + one ]

/-- **The projections `π_{W⊥} B[i]`**: the header `k, n` and `k` pointer cells of the list at the
frontier `f`, then `body` for `i = 0, …, k - 1`. -/
def program : Code .standard 170 := ram[
  one ← #1; two ← #2; cnt ← *pb; dim ← *pg;
  res ← frontier; *res ← cnt; t ← res + one; *t ← dim;
  t ← res + two; frontier ← t + cnt; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound, for dimension `n`, `k` vectors in `B`, `r` vectors in `W` and entries of
at most `β` bits and `ℓ` digits. -/
def time (n k r β ℓ : ℕ) : ℕ := k * (ProjAwayW.time n r β ℓ + 17) + 13

/-- The cells allocated at the frontier: the list and `k` projections. -/
def alloc (n k r β ℓ : ℕ) : ℕ := k + 2 + k * ProjAwayW.alloc n r β ℓ

/-- The invariant of the loop after `e` vectors, for the initial data `x`, the initial frontier `f`
and the cells `A` allocated by a projection. -/
def Inv (w : ℕ) (x : Data 170) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (f A e : ℕ) (y : Data 170) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pb = x.regs pb ∧ y.regs pw = x.regs pw ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs cnt = B.length ∧
    f + 2 + B.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + B.length + e * A ∧
    y.mem f = B.length ∧ y.mem (f + 1) = n ∧
    (∀ (e' : ℕ) (he' : e' < B.length), e' < e →
      HNFOut.VecAbove w y.mem (y.mem (f + 2 + e')) (projAwayF G W (B.get ⟨e', he'⟩))
        (f + 2 + B.length) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One vector.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} {f β ℓ : ℕ}
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpb : VecListAt w x.mem (x.regs pb) B.get f)
    (hpw : VecListAt w x.mem (x.regs pw) W.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ β) (hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n B.length W.length β ℓ)) (y : Data 170)
    (hy : Inv w x G B W f (ProjAwayW.alloc n W.length β ℓ) (y.regs idx) y)
    (hlt : y.regs idx < B.length) :
    ∃ z, ExecWithin w body y z (ProjAwayW.time n W.length β ℓ + 15) ∧
      Inv w x G B W f (ProjAwayW.alloc n W.length β ℓ) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pg, g_pb, g_pw, g_beta, g_half, g_res, g_one, g_two, g_cnt, hF0, hF, hk0, hk1, hent,
    hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pW, hpW⟩ : ∃ p, x.regs pw = p := ⟨_, rfl⟩
  rw [hpG] at hpg g_pg
  rw [hpB] at hpb g_pb
  rw [hpW] at hpw g_pw
  have hal : alloc n B.length W.length β ℓ =
      B.length + 2 + B.length * ProjAwayW.alloc n W.length β ℓ := rfl
  have heA : (e + 1) * ProjAwayW.alloc n W.length β ℓ ≤
      B.length * ProjAwayW.alloc n W.length β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * ProjAwayW.alloc n W.length β ℓ =
      e * ProjAwayW.alloc n W.length β ℓ + ProjAwayW.alloc n W.length β ℓ := Nat.succ_mul _ _
  have hpbk : pB + 1 + B.length < f := hpb.1
  -- the operands
  have hG' : MatAt w y.mem pG G F := matAt_mono (hpg.mono_mem hmem) (by omega)
  have hW' : VecListAt w y.mem pW W.get F := Proj.vecListAt_mono (hpw.mono_mem hmem) (by omega)
  have hBe : VecAt w y.mem (y.mem (pB + 2 + e)) (B.get ⟨e, hlt⟩) F :=
    vecAt_mono ((hpb.mono_mem hmem).2.2.2 ⟨e, hlt⟩) (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp2 : Fits w (pB + 2) := hfit.of_le (by omega)
  have hfpe : Fits w (pB + 2 + e) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pb, g_two, he, g_pg, g_pw, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r' : Fin 170, 155 ≤ r'.val → r' ≠ t → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁
    have n₁ : r' ≠ pPg := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ pPv := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ pPx := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ pBeta := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ pHalf := fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ pFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (ProjAwayW.exec hw (x₁.comap (natBank (k := 155) (n := 170) (by norm_num)))
    (G := G) (V := W) (u := B.get ⟨e, hlt⟩) (f := F) (β := β) (ℓ := ℓ)
    (by show x₁.regs pBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs pHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs pFrontier = F; subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs pPg) G F
        rw [show x₁.regs pPg = pG by subst hx₁; wram_simp, em₁]; exact hG')
    (by show VecListAt w x₁.mem (x₁.regs pPv) W.get F
        rw [show x₁.regs pPv = pW by subst hx₁; wram_simp, em₁]; exact hW')
    (by show VecAt w x₁.mem (x₁.regs pPx) (B.get ⟨e, hlt⟩) F
        rw [show x₁.regs pPx = y.mem (pB + 2 + e) by subst hx₁; wram_simp, em₁]; exact hBe)
    hGb hGd hWb hWd (hBb _ (List.get_mem B _)) (hBd _ (List.get_mem B _))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hP₁, habove₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs pRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs pFrontier = F' := ⟨_, rfl⟩
  have hP₁' : VecAt w y₁.mem F (projAwayF G W (B.get ⟨e, hlt⟩)) F₁ := hF₁ ▸ hP₁
  have hhi₁' : F₁ ≤ F + ProjAwayW.alloc n W.length β ℓ := hF₁ ▸ hhi₁
  have hlo₁ : F + n < F₁ := hP₁'.1
  have hab : HNFOut.VecAbove w y₁.mem F (projAwayF G W (B.get ⟨e, hlt⟩)) (f + 2 + B.length) F₁ :=
    vecAbove_of_out (by omega) hP₁' habove₁
  have k₂ : ∀ r' : Fin 170, 155 ≤ r'.val → r' ≠ t → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁]
  have y₁res : y₁.regs res = f := by rw [k₂ res (by decide) (by decide), g_res]
  have y₁two : y₁.regs two = 2 := by rw [k₂ two (by decide) (by decide), g_two]
  have y₁idx : y₁.regs idx = e := by rw [k₂ idx (by decide) (by decide), he]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁res, y₁two, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' hlt' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pg (by decide) (by decide), g_pg, hpG]
  · wram_simp; rw [k₂ pb (by decide) (by decide), g_pb, hpB]
  · wram_simp; rw [k₂ pw (by decide) (by decide), g_pw, hpW]
  · wram_simp; rw [k₂ beta (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; exact y₁two
  · wram_simp; rw [k₂ cnt (by decide) (by decide), g_cnt]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hee : e' = e
    · subst hee
      wram_simp
      exact hab.update_of_lt (by omega)
    · have he'' : e' < e := by omega
      have h₄ := hent e' he' he''
      have r₀ : y₁.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₁ _ (by omega)
      wram_simp [r₀]
      exact ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega)).update_of_lt (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The projections of a list of vectors.** For `w ≥ 2`, a Gram matrix `G` at `pg` (`MatAt`)
and lists `B`, `W` of vectors of length `n` at `pb`, `pw` (`VecListAt`), all below the frontier
`f`, the radix in `beta`, `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the
largest address `f + alloc n k r β ℓ` fitting a word (`k = |B|`, `r = |W|`), the program writes
at `f` the list of the `k` vectors `projAwayF G W B[i]` (`VecListAt`), leaves `f` in `res`, within
`time n k r β ℓ` instructions. Memory below `f`, the radix, `half`, `pg`, `pb` and `pw` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpb : VecListAt w x.mem (x.regs pb) B.get f)
    (hpw : VecListAt w x.mem (x.regs pw) W.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ β) (hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n B.length W.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n B.length W.length β ℓ) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun i : Fin B.length => projAwayF G W (B.get i)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n B.length W.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pb = x.regs pb ∧ y.regs pw = x.regs pw := by
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  have hpb' := hpb
  rw [hpB] at hpb'
  have hpbn := hpb'.1
  have hbn := hpb'.2.1
  have hpg' := hpg
  rw [hpG] at hpg'
  have hgn := hpg'.2.1
  have hal : alloc n B.length W.length β ℓ =
      B.length + 2 + B.length * ProjAwayW.alloc n W.length β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf2k : Fits w (f + 2 + B.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpB, hbn, hpG, hgn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G B W f (ProjAwayW.alloc n W.length β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun e' _ he' => absurd he' (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt)
    (N := B.length) (body := body) (Inv w x G B W f (ProjAwayW.alloc n W.length β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hpg hpb hpw hGb hGd hBb hBd hWb hWd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pg, g_pb, g_pw, g_beta, g_half, g_res, -, -, -, hF0, hF, hyk0, hyk1, hent,
    hmem⟩ := hPy
  have hT : B.length * (ProjAwayW.time n W.length β ℓ + 15 + 2) + 2 + 11 =
      time n B.length W.length β ℓ := by unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk0, hyk1, fun j => ?_⟩, by omega,
    hmem, g_beta, g_half, g_pg, g_pb, g_pw⟩
  exact (hent j j.2 j.2).vecAt

/-- **The projections of a list of vectors, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 170 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpb : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hpw : VecListAt w x.mem (x.regs (g pw)) W.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ β) (hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n B.length W.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n B.length W.length β ℓ) ∧
      y.regs (g res) = f ∧
      VecListAt w y.mem f (fun i : Fin B.length => projAwayF G W (B.get i))
        (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n B.length W.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g pw) = x.regs (g pw) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpb hpw hGb hGd hBb hBd hWb hWd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ProjListW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### Integer combinations of a list of vectors: `ComboW` -/

namespace ComboW

open SectionsW RatVec

/-- The list of vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lPv : Fin 128 := 90
/-- The coefficients of `LinComb` (bank register `LinComb.pc`). -/
abbrev lPc : Fin 128 := 91
/-- The radix of `LinComb` (bank register `LinComb.beta`). -/
abbrev lBeta : Fin 128 := 92
/-- The half width of `LinComb` (bank register `LinComb.half`). -/
abbrev lHalf : Fin 128 := 93
/-- The frontier of `LinComb` (bank register `LinComb.frontier`). -/
abbrev lFrontier : Fin 128 := 94
/-- The result of `LinComb` (bank register `LinComb.res`). -/
abbrev lRes : Fin 128 := 95
/-- Address of the list `B` (preserved). -/
abbrev pb : Fin 128 := 106
/-- Address of the table of the coefficient matrix `M` (preserved). -/
abbrev pu : Fin 128 := 107
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 108
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 128 := 109
/-- The frontier. -/
abbrev frontier : Fin 128 := 110
/-- The result: the address of the list of combinations, the initial frontier. -/
abbrev res : Fin 128 := 111
/-- Constant one. -/
abbrev one : Fin 128 := 112
/-- Constant two. -/
abbrev two : Fin 128 := 113
/-- The number `R` of rows of `M`. -/
abbrev rows : Fin 128 := 114
/-- The number `k` of vectors of `B`. -/
abbrev kk : Fin 128 := 115
/-- The first pointer cell of the table of `M`. -/
abbrev ubase : Fin 128 := 116
/-- The dimension `n`. -/
abbrev dim : Fin 128 := 117
/-- The address of the shared natural number `1`. -/
abbrev pone : Fin 128 := 118
/-- The row counter. -/
abbrev ii : Fin 128 := 119
/-- The coefficient counter. -/
abbrev ll : Fin 128 := 120
/-- The address of the coefficient vector. -/
abbrev cvec : Fin 128 := 121
/-- The address of the rationals of the coefficient vector. -/
abbrev cdat : Fin 128 := 122
/-- Scratch. -/
abbrev t : Fin 128 := 123
/-- Scratch. -/
abbrev s : Fin 128 := 124
/-- Scratch. -/
abbrev u : Fin 128 := 125

/-- Coefficient `l` of row `i`: the rational `M i l / 1` at `cdat + 2 l` (pointers to the integer of
the table and to the shared `1`), and its address in the pointer cell `cvec + 1 + l`. -/
def coefBody : Code .standard 128 := ram[
  t ← ii * kk; t ← t + ll; t ← ubase + t; t ← *t;
  s ← ll + ll; s ← cdat + s; *s ← t; s ← s + one; *s ← pone;
  s ← ll + ll; s ← cdat + s; u ← cvec + one; u ← u + ll; *u ← s; ll ← ll + one ]

/-- The loop over the coefficients of a row. -/
def coefLoop : Code .standard 128 := .loop (.lt ll kk) coefBody

/-- Row `i`: the coefficient vector `(M i l : ℚ)_l` at the frontier, the combination
`Σ_l M i l • B[l]` (`LinComb`), and its address in the cell `f + 2 + i` of the list. -/
def rowBody : Code .standard 128 := ram[
  cvec ← frontier; *cvec ← kk; cdat ← cvec + one; cdat ← cdat + kk;
  t ← kk + kk; t ← t + kk; t ← t + one; frontier ← cvec + t; ll ← #0;
  ⟪coefLoop⟫;
  lPv ← pb; lPc ← cvec; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  t ← lRes; s ← res + two; s ← s + ii; *s ← t; frontier ← lFrontier; ii ← ii + one ]

/-- **The integer combinations** `Σ_l M i l • B[l]` of the rows of `M`: the header `R, n` and `R`
pointer cells of the list at the frontier `f`, the shared natural number `1`, then `rowBody` for
`i = 0, …, R - 1`. -/
def program : Code .standard 128 := ram[
  one ← #1; two ← #2; rows ← *pu; t ← pu + one; kk ← *t; ubase ← pu + two;
  t ← pb + one; dim ← *t;
  res ← frontier; *res ← rows; t ← res + one; *t ← dim;
  pone ← res + two; pone ← pone + rows; *pone ← one; t ← pone + one; *t ← one;
  frontier ← pone + two; ii ← #0;
  while ii < rows do [ ⟪rowBody⟫ ] ]

/-- The instruction bound, for `R` rows, `k` vectors of length `n` and entries of at most `β` bits
and `ℓ` digits. -/
def time (R k n β ℓ : ℕ) : ℕ := R * (k * 17 + LinComb.time n k β ℓ + 24) + 25

/-- The cells allocated by a row: the coefficient vector and the combination. -/
def rowAlloc (k n β ℓ : ℕ) : ℕ := 3 * k + 1 + LinComb.alloc n k β ℓ

/-- The cells allocated at the frontier: the list, the shared `1` and `R` rows. -/
def alloc (R k n β ℓ : ℕ) : ℕ := R + 4 + R * rowAlloc k n β ℓ

/-- The registers written by the loop over the coefficients. -/
def coefRegs : List (Fin 128) := [t, s, u, ll]

/-- The invariant of the loop over the coefficients of row `i`, for the coefficient vector at `F`,
the table of `M` at `pU` and the shared `1` at `pO`. -/
def CoefInv (k F pU pO i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 128) (l : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, q ∉ coefRegs → y.regs q = x₀.regs q) ∧ (∀ a < F + 1, y.mem a = M₀ a) ∧
    ∀ l' < l, y.mem (F + 1 + l') = F + 1 + k + (l' + l') ∧
      y.mem (F + 1 + k + (l' + l')) = M₀ (pU + 2 + (i * k + l')) ∧
      y.mem (F + 1 + k + (l' + l') + 1) = pO

private theorem coef_step {w k F pU pO i R : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 128} (hi : i < R)
    (hx₀ii : x₀.regs ii = i) (hx₀kk : x₀.regs kk = k) (hx₀ub : x₀.regs ubase = pU + 2)
    (hx₀cd : x₀.regs cdat = F + 1 + k) (hx₀cv : x₀.regs cvec = F) (hx₀one : x₀.regs one = 1)
    (hx₀po : x₀.regs pone = pO) (hsz : pU + 2 + R * k ≤ F) (hfit : Fits w (F + 1 + 3 * k))
    (y : Data 128) (hy : CoefInv k F pU pO i M₀ x₀ (y.regs ll) y) (hl : y.regs ll < k) :
    ∃ z, ExecWithin w coefBody y z 15 ∧ CoefInv k F pU pO i M₀ x₀ (y.regs ll + 1) z ∧
      z.regs ll = y.regs ll + 1 := by
  obtain ⟨hfz, hyM, hdone⟩ := hy
  obtain ⟨lv, hlv⟩ : ∃ v, y.regs ll = v := ⟨_, rfl⟩
  rw [hlv] at hl hdone ⊢
  have hyii : y.regs ii = i := (hfz ii (by decide)).trans hx₀ii
  have hykk : y.regs kk = k := (hfz kk (by decide)).trans hx₀kk
  have hyub : y.regs ubase = pU + 2 := (hfz ubase (by decide)).trans hx₀ub
  have hycd : y.regs cdat = F + 1 + k := (hfz cdat (by decide)).trans hx₀cd
  have hycv : y.regs cvec = F := (hfz cvec (by decide)).trans hx₀cv
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hypo : y.regs pone = pO := (hfz pone (by decide)).trans hx₀po
  have hs : i * k + lv < R * k := rowMajor_lt hi hl
  have h₁ : Fits w (i * k) := hfit.of_le (by omega)
  have h₂ : Fits w (i * k + lv) := hfit.of_le (by omega)
  have h₃ : Fits w (pU + 2 + (i * k + lv)) := hfit.of_le (by omega)
  have h₄ : Fits w (lv + lv) := hfit.of_le (by omega)
  have h₅ : Fits w (F + 1 + k + (lv + lv)) := hfit.of_le (by omega)
  have h₆ : Fits w (F + 1 + k + (lv + lv) + 1) := hfit.of_le (by omega)
  have h₇ : Fits w (F + 1) := hfit.of_le (by omega)
  have h₈ : Fits w (F + 1 + lv) := hfit.of_le (by omega)
  have h₉ : Fits w (lv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pU + 2 + (i * k + lv)) = M₀ (pU + 2 + (i * k + lv)) := hyM _ (by omega)
  have n₁ : F + 1 + k + (lv + lv) ≠ F + 1 + k + (lv + lv) + 1 := by omega
  have n₂ : F + 1 + lv ≠ F + 1 + k + (lv + lv) := by omega
  have n₃ : F + 1 + lv ≠ F + 1 + k + (lv + lv) + 1 := by omega
  unfold coefBody
  wram_exec [hyii, hykk, hlv, hyub, hrd, hycd, hyone, hypo, hycv]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun l' hl' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [coefRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
    wram_simp
    exact hfz q hq
  · have a₁ : F + 1 + lv ≠ a := by omega
    have a₂ : F + 1 + k + (lv + lv) + 1 ≠ a := by omega
    have a₃ : F + 1 + k + (lv + lv) ≠ a := by omega
    wram_simp
    exact hyM a ha
  · by_cases hcur : l' = lv
    · subst hcur
      refine ⟨by wram_simp, by wram_simp, by wram_simp⟩
    · have hl'' : l' < lv := by omega
      obtain ⟨d₁, d₂, d₃⟩ := hdone l' hl''
      have m₁ : F + 1 + lv ≠ F + 1 + l' := by omega
      have m₂ : F + 1 + k + (lv + lv) + 1 ≠ F + 1 + l' := by omega
      have m₃ : F + 1 + k + (lv + lv) ≠ F + 1 + l' := by omega
      have m₄ : F + 1 + lv ≠ F + 1 + k + (l' + l') := by omega
      have m₅ : F + 1 + k + (lv + lv) + 1 ≠ F + 1 + k + (l' + l') := by omega
      have m₆ : F + 1 + k + (lv + lv) ≠ F + 1 + k + (l' + l') := by omega
      have m₇ : F + 1 + lv ≠ F + 1 + k + (l' + l') + 1 := by omega
      have m₈ : F + 1 + k + (lv + lv) + 1 ≠ F + 1 + k + (l' + l') + 1 := by omega
      have m₉ : F + 1 + k + (lv + lv) ≠ F + 1 + k + (l' + l') + 1 := by omega
      refine ⟨by wram_simp; exact d₁, by wram_simp; exact d₂, by wram_simp; exact d₃⟩

/-- The loop over the coefficients of row `i`. -/
private theorem coefs_exec {w k F pU pO i R : ℕ} {M₀ : ℕ → ℕ} (x : Data 128) (hi : i < R)
    (hii : x.regs ii = i) (hkk : x.regs kk = k) (hub : x.regs ubase = pU + 2)
    (hcd : x.regs cdat = F + 1 + k) (hcv : x.regs cvec = F) (hone : x.regs one = 1)
    (hpo : x.regs pone = pO) (hll : x.regs ll = 0) (hsz : pU + 2 + R * k ≤ F)
    (hfit : Fits w (F + 1 + 3 * k)) (hx : CoefInv k F pU pO i M₀ x 0 x) :
    ∃ y, ExecWithin w coefLoop x y (k * 17 + 2) ∧ CoefInv k F pU pO i M₀ x k y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := ll) (limit := kk) (N := k)
    (T := 15) (body := coefBody) (x := x)
    (fun l y => CoefInv k F pU pO i M₀ x l y)
    (fun y hy => (hy.1 kk (by decide)).trans hkk)
    (fun y hy hl => coef_step hi hii hkk hub hcd hcv hone hpo hsz hfit y hy hl)
    (by omega) (by rw [hll]; exact hx)
  rw [hll, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), hyI⟩

/-- The invariant of the loop over the rows after `e` rows, for the initial data `x`, the initial
frontier `f` and the cells `A` allocated by a row. -/
def Inv (w : ℕ) (x : Data 128) {n R : ℕ} (B : List (Vec n)) (M : Fin R → Fin B.length → ℤ)
    (f A e : ℕ) (y : Data 128) : Prop :=
  y.regs pb = x.regs pb ∧ y.regs pu = x.regs pu ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs rows = R ∧ y.regs kk = B.length ∧ y.regs ubase = x.regs pu + 2 ∧
    y.regs pone = f + 2 + R ∧
    f + 4 + R ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 + R + e * A ∧
    y.mem f = R ∧ y.mem (f + 1) = n ∧ y.mem (f + 2 + R) = 1 ∧ y.mem (f + 2 + R + 1) = 1 ∧
    (∀ (e' : ℕ) (he' : e' < R), e' < e →
      HNFOut.VecAbove w y.mem (y.mem (f + 2 + e')) (intCombo B (M ⟨e', he'⟩)) (f + 4 + R)
        (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One row.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {n R : ℕ} {B : List (Vec n)}
    {M : Fin R → Fin B.length → ℤ} {f β ℓ : ℕ}
    (hpb : VecListAt w x.mem (x.regs pb) B.get f)
    (hpu : IntMatTableAt w x.mem (x.regs pu) (Matrix.of M) f)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hMb : ∀ i j, ratBits (M i j : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w (M i j : ℚ) ≤ ℓ)
    (hfit : Fits w (f + alloc R B.length n β ℓ)) (y : Data 128)
    (hy : Inv w x B M f (rowAlloc B.length n β ℓ) (y.regs ii) y) (hlt : y.regs ii < R) :
    ∃ z, ExecWithin w rowBody y z (B.length * 17 + LinComb.time n B.length β ℓ + 22) ∧
      Inv w x B M f (rowAlloc B.length n β ℓ) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ii = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pb, g_pu, g_beta, g_half, g_res, g_one, g_two, g_rows, g_kk, g_ub, g_po, hF0, hF,
    hk0, hk1, ho0, ho1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pU, hpU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  rw [hpB] at hpb g_pb
  rw [hpU] at hpu g_pu g_ub
  obtain ⟨hUsz, hUr, hUc, hUcell⟩ := intMatTableAt_iff.1 hpu
  have hal : alloc R B.length n β ℓ =
      R + 4 + R * (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) := rfl
  have heA : (e + 1) * (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) ≤
      R * (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) =
      e * (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) +
        (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) :=
    Nat.succ_mul _ _
  have hrA : rowAlloc B.length n β ℓ = 3 * B.length + 1 + LinComb.alloc n B.length β ℓ := rfl
  rw [hrA] at hF
  have hFA : F + (3 * B.length + 1 + LinComb.alloc n B.length β ℓ) ≤
      f + alloc R B.length n β ℓ := by omega
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 1 + B.length) := hfit.of_le (by omega)
  have hf₃ : Fits w (B.length + B.length) := hfit.of_le (by omega)
  have hf₄ : Fits w (B.length + B.length + B.length) := hfit.of_le (by omega)
  have hf₅ : Fits w (B.length + B.length + B.length + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F + (B.length + B.length + B.length + 1)) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hFr, g_kk, g_one]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a, a ≠ F → x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have em₁F : x₁.mem F = B.length := by subst hx₁; wram_simp
  have e₁ : x₁.regs ii = e ∧ x₁.regs kk = B.length ∧ x₁.regs ubase = pU + 2 ∧
      x₁.regs cdat = F + 1 + B.length ∧ x₁.regs cvec = F ∧ x₁.regs one = 1 ∧
      x₁.regs pone = f + 2 + R ∧ x₁.regs ll = 0 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [he, g_kk, g_ub, hFr, g_one, g_po]
  obtain ⟨e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇, e₁₈⟩ := e₁
  have hsz : pU + 2 + R * B.length ≤ F := by omega
  wram_call (coefs_exec x₁ hlt e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ hsz (hfit.of_le (by omega))
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) with x₂ hI₂
  obtain ⟨hfz₂, hM₂, hdone₂⟩ := hI₂
  -- the memory below the coefficient vector
  have hx₂y : ∀ a < F, x₂.mem a = y.mem a := fun a ha => by
    rw [hM₂ a (by omega), em₁ a (by omega)]
  -- the coefficient vector
  have hcoef : VecAt w x₂.mem F (fun l => ((M ⟨e, hlt⟩ l : ℤ) : ℚ))
      (F + (B.length + B.length + B.length + 1)) := by
    refine ⟨by omega, by rw [hM₂ F (by omega), em₁F], fun l => ?_⟩
    obtain ⟨d₁, d₂, d₃⟩ := hdone₂ l l.2
    rw [d₁]
    refine ⟨by omega, ?_, ?_⟩
    · have hidx := rowMajor_lt hlt l.2
      rw [d₂, Rat.num_intCast, em₁ _ (by omega), hmem _ (by omega)]
      have hc := hUcell ⟨e, hlt⟩ l
      rw [Matrix.of_apply] at hc
      exact (hc.mono_mem fun a ha => by rw [hx₂y a (by omega), hmem a ha]).mono (by omega)
    · rw [d₃, Rat.den_intCast]
      refine ⟨NatAddBit.holds_one hw ?_ ?_, by
        unfold blockEnd; rw [NatAddBit.digitLen_one hw]; omega⟩
      · rw [hx₂y _ (by omega), ho0]
      · rw [hx₂y _ (by omega), ho1]
  have k₂ : ∀ q : Fin 128, 106 ≤ q.val → q ∉ coefRegs → x₂.regs q = x₁.regs q :=
    fun q _ hq => hfz₂ q hq
  have x₂pb : x₂.regs pb = pB := by
    rw [k₂ pb (by decide) (by decide)]; subst hx₁; wram_simp [g_pb]
  have x₂cv : x₂.regs cvec = F := by rw [k₂ cvec (by decide) (by decide), e₁₅]
  have x₂beta : x₂.regs beta = radix w := by
    rw [k₂ beta (by decide) (by decide)]; subst hx₁; wram_simp [g_beta]
  have x₂half : x₂.regs half = w / 2 := by
    rw [k₂ half (by decide) (by decide)]; subst hx₁; wram_simp [g_half]
  have x₂fr : x₂.regs frontier = F + (B.length + B.length + B.length + 1) := by
    rw [k₂ frontier (by decide) (by decide)]; subst hx₁; wram_simp [hFr, g_kk, g_one]
  wram_exec [x₂pb, x₂cv, x₂beta, x₂half, x₂fr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r' : Fin 128, 106 ≤ r'.val → x₃.regs r' = x₂.regs r' := by
    intro r' hr'
    have n₁ : r' ≠ lPv := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ lPc := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ lBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ lHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ lFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₃; wram_simp
  have hpbF : VecListAt w x₂.mem pB B.get (F + (B.length + B.length + B.length + 1)) :=
    Proj.vecListAt_mono (hpb.mono_mem fun a ha => by rw [hx₂y a (by omega), hmem a ha])
      (by omega)
  wram_call (LinComb.exec hw (x₃.comap (natBank (k := 106) (n := 128) (by norm_num)))
    (V := B.get) (c := fun l => ((M ⟨e, hlt⟩ l : ℤ) : ℚ))
    (f := F + (B.length + B.length + B.length + 1))
    (β := β) (ℓ := ℓ)
    (by show x₃.regs lBeta = radix w; subst hx₃; wram_simp [x₂beta])
    (by show x₃.regs lHalf = w / 2; subst hx₃; wram_simp [x₂half])
    (by show x₃.regs lFrontier = F + (B.length + B.length + B.length + 1)
        subst hx₃; wram_simp [x₂fr])
    (by show VecListAt w x₃.mem (x₃.regs lPv) B.get (F + (B.length + B.length + B.length + 1))
        rw [show x₃.regs lPv = pB by subst hx₃; wram_simp [x₂pb], em₃]; exact hpbF)
    (by show VecAt w x₃.mem (x₃.regs lPc) _ (F + (B.length + B.length + B.length + 1))
        rw [show x₃.regs lPc = F by subst hx₃; wram_simp [x₂cv], em₃]; exact hcoef)
    (fun j i => hBb _ (List.get_mem B j) i) (fun j i => hBd _ (List.get_mem B j) i)
    (fun j => hMb _ j) (fun j => hMd _ j) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, habove₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = F + (B.length + B.length + B.length + 1) := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs lFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem (F + (B.length + B.length + B.length + 1))
      (∑ j, ((M ⟨e, hlt⟩ j : ℤ) : ℚ) • B.get j) F₁ := hF₁ ▸ hV₁
  rw [sum_intCast_smul_eq_intCombo] at hV₁'
  have hhi₁' : F₁ ≤ F + (B.length + B.length + B.length + 1) + LinComb.alloc n B.length β ℓ :=
    hF₁ ▸ hhi₁
  have hlo₁ : F + (B.length + B.length + B.length + 1) + n < F₁ := hV₁'.1
  have hab : HNFOut.VecAbove w y₁.mem (F + (B.length + B.length + B.length + 1))
      (intCombo B (M ⟨e, hlt⟩))
      (f + 4 + R) F₁ := vecAbove_of_out (by omega) hV₁' habove₁
  have k₄ : ∀ r' : Fin 128, 106 ≤ r'.val → r' ∉ coefRegs → y₁.regs r' = x₁.regs r' :=
    fun r' hr' hc => by rw [hout₁ r' (natBank_ne _ hr'), g₃ r' hr', k₂ r' hr' hc]
  have y₁res : y₁.regs res = f := by
    rw [k₄ res (by decide) (by decide)]; subst hx₁; wram_simp [g_res]
  have y₁two : y₁.regs two = 2 := by
    rw [k₄ two (by decide) (by decide)]; subst hx₁; wram_simp [g_two]
  have y₁ii : y₁.regs ii = e := by rw [k₄ ii (by decide) (by decide), e₁₁]
  have y₁one : y₁.regs one = 1 := by rw [k₄ one (by decide) (by decide), e₁₆]
  have hm₁ : ∀ a < F + (B.length + B.length + B.length + 1), y₁.mem a = x₂.mem a := fun a ha => by
    rw [hmem₁ a ha, em₃]
  have hy₁y : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by
    rw [hm₁ a (by omega), hx₂y a ha]
  have hff : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁res, y₁two, y₁ii, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun e' he' hlt' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₄ pb (by decide) (by decide), hpB]; subst hx₁; wram_simp [g_pb]
  · wram_simp; rw [k₄ pu (by decide) (by decide), hpU]; subst hx₁; wram_simp [g_pu]
  · wram_simp; rw [k₄ beta (by decide) (by decide)]; subst hx₁; wram_simp [g_beta]
  · wram_simp; rw [k₄ half (by decide) (by decide)]; subst hx₁; wram_simp [g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; exact y₁two
  · wram_simp; rw [k₄ rows (by decide) (by decide)]; subst hx₁; wram_simp [g_rows]
  · wram_simp; rw [k₄ kk (by decide) (by decide), e₁₂]
  · wram_simp; rw [k₄ ubase (by decide) (by decide), e₁₃, hpU]
  · wram_simp; rw [k₄ pone (by decide) (by decide), e₁₇]
  · wram_simp; omega
  · wram_simp; rw [hrA]; omega
  · wram_simp; rw [hy₁y f (by omega), hk0]
  · wram_simp; rw [hy₁y (f + 1) (by omega), hk1]
  · wram_simp; rw [hy₁y _ (by omega), ho0]
  · wram_simp; rw [hy₁y _ (by omega), ho1]
  · by_cases hee : e' = e
    · subst hee
      wram_simp
      exact hab.update_of_lt (by omega)
    · have he'' : e' < e := by omega
      have h₄ := hent e' he' he''
      have r₀ : y₁.mem (f + 2 + e') = y.mem (f + 2 + e') := hy₁y _ (by omega)
      wram_simp [r₀]
      exact ((h₄.mono_mem fun a ha => hy₁y a ha).mono (by omega)).update_of_lt (by omega)
  · wram_simp
    rw [hy₁y a (by omega), hmem a ha]

/-- **Integer combinations of a list of vectors.** For `w ≥ 2`, a list `B` of `k` vectors of
length `n` at `pb` (`VecListAt`) and the table of an integer matrix `M : R × k` at `pu`
(`IntMatTableAt`), below the frontier `f`, the radix in `beta`, `w / 2` in `half`, entries of `B`
and `M` of at most `β` bits and `ℓ` digits, and the largest address `f + alloc R k n β ℓ` fitting a
word, the program writes at `f` the list of the `R` vectors `intCombo B (M i) = Σ_l M i l • B[l]`
(`VecListAt`), leaves `f` in `res`, within `time R k n β ℓ` instructions. Memory below `f`, the
radix, `half`, `pb` and `pu` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {n R : ℕ} {B : List (Vec n)}
    {M : Fin R → Fin B.length → ℤ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpb : VecListAt w x.mem (x.regs pb) B.get f)
    (hpu : IntMatTableAt w x.mem (x.regs pu) (Matrix.of M) f)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hMb : ∀ i j, ratBits (M i j : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w (M i j : ℚ) ≤ ℓ)
    (hfit : Fits w (f + alloc R B.length n β ℓ)) :
    ∃ y, ExecWithin w program x y (time R B.length n β ℓ) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun i : Fin R => intCombo B (M i)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc R B.length n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pb = x.regs pb ∧
      y.regs pu = x.regs pu := by
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pU, hpU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  have hpb' := hpb
  rw [hpB] at hpb'
  have hpbn := hpb'.1
  have hbn := hpb'.2.2.1
  have hpu' := hpu
  rw [hpU] at hpu'
  obtain ⟨hUsz, hUr, hUc, -⟩ := intMatTableAt_iff.1 hpu'
  have hal : alloc R B.length n β ℓ = R + 4 + R * rowAlloc B.length n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfu1 : Fits w (pU + 1) := hfit.of_le (by omega)
  have hfu2 : Fits w (pU + 2) := hfit.of_le (by omega)
  have hfb1 : Fits w (pB + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + R) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 2 + R + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (f + 2 + R + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpU, hUr, hUc, hpB, hbn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x B M f (rowAlloc B.length n β ℓ) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpB], by subst hx₀; wram_simp [hpU],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpU],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun e' _ he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := rows) (N := R)
    (body := rowBody) (Inv w x B M f (rowAlloc B.length n β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_exec hw x hpb hpu hBb hBd hMb hMd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pb, g_pu, g_beta, g_half, g_res, -, -, -, -, -, -, hF0, hF, hyk0, hyk1, -, -, hent,
    hmem⟩ := hPy
  have hT : R * (B.length * 17 + LinComb.time n B.length β ℓ + 22 + 2) + 2 + 19 ≤
      time R B.length n β ℓ := by unfold time; nlinarith
  refine WP.of_execWithin hrun ⟨hT, g_res, ⟨by omega, hyk0, hyk1, fun j => ?_⟩, by omega,
    hmem, g_beta, g_half, g_pb, g_pu⟩
  exact (hent j j.2 j.2).vecAt

/-- **Integer combinations, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 128 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n R : ℕ} {B : List (Vec n)} {M : Fin R → Fin B.length → ℤ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpb : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hpu : IntMatTableAt w x.mem (x.regs (g pu)) (Matrix.of M) f)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hMb : ∀ i j, ratBits (M i j : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w (M i j : ℚ) ≤ ℓ)
    (hfit : Fits w (f + alloc R B.length n β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time R B.length n β ℓ) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (fun i : Fin R => intCombo B (M i)) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc R B.length n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pb) = x.regs (g pb) ∧
      y.regs (g pu) = x.regs (g pu) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpb hpu hBb hBd hMb hMd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ComboW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### The integral kernel on the word RAM: `IntKernelW` -/

namespace IntKernelW

open SectionsW

variable {O : SquareHNFOracle}

/-- The bank of `HNFW.program C` (registers `0, …, C.r + 149`). -/
def gW (C : SquareHNFCode O) : Fin (C.r + 150) → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `IntAugW.program` (registers `0, …, 19`). -/
def gA (C : SquareHNFCode O) : Fin 20 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `KerOut.program` (registers `0, …, 99`). -/
def gK (C : SquareHNFCode O) : Fin 100 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- Input: the address of the table of `A` (preserved). -/
def pa (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 170, by omega⟩
/-- The radix (preserved). -/
def beta (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 171, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 172, by omega⟩
/-- The frontier. -/
def frontier (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 173, by omega⟩
/-- Output: the address of the table of the kernel vectors. -/
def res (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 174, by omega⟩
/-- The address of the table of `[A | I]`. -/
def pt (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 175, by omega⟩
/-- The address of the table of the normal form of `[A | I]`. -/
def ph (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 176, by omega⟩
/-- The number `N` of columns of `A`. -/
def nn (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 177, by omega⟩
/-- Constant one. -/
def one (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 178, by omega⟩
/-- Address scratch. -/
def tmp (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 179, by omega⟩

/-- **The integral kernel on the word RAM** (`intKernel` through `toHermiteOracle` of
`SquareHNFOracle.toHNFOracle O`): the table of `[A | I]` (`IntAugW`), its Hermite normal form
(`HNFW`, calling the cited program), and the rows `r, …, k - 1` of its identity part
(`KerOut`). -/
def program (C : SquareHNFCode O) : Code .standard (C.r + 200) :=
  .seq (.op (.copy (gA C IntAugW.pa) (pa C))) <|
  .seq (.op (.copy (gA C IntAugW.frontier) (frontier C))) <|
  .seq (IntAugW.program.rename (gA C)) <|
  .seq (.op (.copy (pt C) (gA C IntAugW.res))) <|
  .seq (.op (.copy (frontier C) (gA C IntAugW.frontier))) <|
  .seq (.op (.copy (gW C (HNFW.pa C)) (pt C))) <|
  .seq (.op (.copy (gW C (HNFW.beta C)) (beta C))) <|
  .seq (.op (.copy (gW C (HNFW.half C)) (half C))) <|
  .seq (.op (.copy (gW C (HNFW.frontier C)) (frontier C))) <|
  .seq ((HNFW.program C).rename (gW C)) <|
  .seq (.op (.copy (ph C) (gW C (HNFW.res C)))) <|
  .seq (.op (.copy (frontier C) (gW C (HNFW.frontier C)))) <|
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (Op.bin .add (tmp C) (pa C) (one C))) <|
  .seq (.op (.load (nn C) (tmp C))) <|
  .seq (.op (.copy (gK C KerOut.ph) (ph C))) <|
  .seq (.op (.copy (gK C KerOut.nn) (nn C))) <|
  .seq (.op (.copy (gK C KerOut.frontier) (frontier C))) <|
  .seq (KerOut.program.rename (gK C)) <|
  .seq (.op (.copy (res C) (gK C KerOut.res))) <|
  .op (.copy (frontier C) (gK C KerOut.frontier))

/-- The part of the instruction bound outside the cited program, for a `k × N` matrix of size
`s`. -/
def polyTime (k N s : ℕ) : ℕ :=
  IntAugW.time k N + HNFW.polyTime k (N + k) (s + k + k * k) + KerOut.time k N + 20

/-- The part of the allocation outside the cited program. -/
def polyAlloc (k N s : ℕ) : ℕ :=
  IntAugW.alloc k N + HNFW.polyAlloc k (N + k) (s + k + k * k) + KerOut.alloc k

/-- The instruction bound: the contract's bound at the actual call argument `[A | I]` (through
`HNFW.callBound`) plus an explicit function of the dimensions and of the size `intMatSize A`
(the cost functions of `IntAugW`, `HNFW` and `KerOut`; `intMatSize [A | I] = intMatSize A + k + k²`
by `SectionsW.intMatSize_augmentId`). -/
def time (C : SquareHNFCode O) {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) : ℕ :=
  HNFW.callBound C (augmentId A) + polyTime k N (intMatSize A)

/-- The cells allocated at the frontier. -/
def alloc (C : SquareHNFCode O) {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) : ℕ :=
  HNFW.callBound C (augmentId A) + polyAlloc k N (intMatSize A)

/-- **The integral kernel on the word RAM.** For the cited program `C` of [KB79]
(`SquareHNFCode O`), an integer matrix `A : k × N` at `pa` below the frontier `f`
(`IntMatTableAt`), the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc C A` fitting a word, the program leaves in `res` the address of the table of the list
`intKernel (SquareHNFOracle.toHNFOracle O).toHermiteOracle A` (`IntVecListAt`; it may share the
integers of the normal form), within `time C A` instructions. Memory below `f` and the registers
`beta`, `half`, `pa` are unchanged. -/
theorem exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 200)) {k N f : ℕ}
    {A : Matrix (Fin k) (Fin N) ℤ} (hbeta : x.regs (beta C) = radix w)
    (hhalf : x.regs (half C) = w / 2) (hf : x.regs (frontier C) = f)
    (hA : IntMatTableAt w x.mem (x.regs (pa C)) A f) (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w (program C) x y (time C A) ∧
      IntVecListAt w y.mem (y.regs (res C))
        (intKernel (SquareHNFOracle.toHNFOracle O).toHermiteOracle A) (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C A ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pa C) = x.regs (pa C) := by
  obtain ⟨s, hs⟩ : ∃ s, intMatSize A = s := ⟨_, rfl⟩
  have hsz : intMatSize (augmentId A) = s + k + k * k := by rw [intMatSize_augmentId, hs]
  have hal : alloc C A = HNFW.callBound C (augmentId A) + polyAlloc k N s := by rw [alloc, hs]
  have hti : time C A = HNFW.callBound C (augmentId A) + polyTime k N s := by rw [time, hs]
  have halW : HNFW.alloc C (augmentId A) =
      HNFW.callBound C (augmentId A) + HNFW.polyAlloc k (N + k) (s + k + k * k) := by
    rw [HNFW.alloc, hsz]
  have htiW : HNFW.time C (augmentId A) =
      HNFW.callBound C (augmentId A) + HNFW.polyTime k (N + k) (s + k + k * k) := by
    rw [HNFW.time, hsz]
  rw [hal] at hfit ⊢
  rw [hti]
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs (pa C) = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  obtain ⟨hAsz, hAk, hAn, -⟩ := intMatTableAt_iff.1 hA
  have hinjW : (gW C).Injective := Fin.castLE_injective _
  have hinjA : (gA C).Injective := Fin.castLE_injective _
  have hinjK : (gK C).Injective := Fin.castLE_injective _
  have sW : ∀ (i : Fin (C.r + 150)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gW C i ≠ q :=
    fun i q hq h => by
      have : ((gW C i : Fin (C.r + 200)) : ℕ) < C.r + 150 := i.2
      rw [h] at this; omega
  have sA : ∀ (i : Fin 20) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gA C i ≠ q :=
    fun i q hq h => by
      have : ((gA C i : Fin (C.r + 200)) : ℕ) < 20 := i.2
      rw [h] at this; omega
  have sK : ∀ (i : Fin 100) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gK C i ≠ q :=
    fun i q hq h => by
      have : ((gK C i : Fin (C.r + 200)) : ℕ) < 100 := i.2
      rw [h] at this; omega
  have sWpa := fun i => sW i (pa C) (le_refl _)
  have sWbeta := fun i => sW i (beta C) (by simp [beta])
  have sWhalf := fun i => sW i (half C) (by simp [half])
  have sWfr := fun i => sW i (frontier C) (by simp [frontier])
  have sWres := fun i => sW i (res C) (by simp [res])
  have sWpt := fun i => sW i (pt C) (by simp [pt])
  have sWph := fun i => sW i (ph C) (by simp [ph])
  have sWnn := fun i => sW i (nn C) (by simp [nn])
  have sWone := fun i => sW i (one C) (by simp [one])
  have sWtmp := fun i => sW i (tmp C) (by simp [tmp])
  have sApa := fun i => sA i (pa C) (le_refl _)
  have sAbeta := fun i => sA i (beta C) (by simp [beta])
  have sAhalf := fun i => sA i (half C) (by simp [half])
  have sAfr := fun i => sA i (frontier C) (by simp [frontier])
  have sAres := fun i => sA i (res C) (by simp [res])
  have sApt := fun i => sA i (pt C) (by simp [pt])
  have sAph := fun i => sA i (ph C) (by simp [ph])
  have sAnn := fun i => sA i (nn C) (by simp [nn])
  have sAone := fun i => sA i (one C) (by simp [one])
  have sAtmp := fun i => sA i (tmp C) (by simp [tmp])
  have sKpa := fun i => sK i (pa C) (le_refl _)
  have sKbeta := fun i => sK i (beta C) (by simp [beta])
  have sKhalf := fun i => sK i (half C) (by simp [half])
  have sKfr := fun i => sK i (frontier C) (by simp [frontier])
  have sKres := fun i => sK i (res C) (by simp [res])
  have sKpt := fun i => sK i (pt C) (by simp [pt])
  have sKph := fun i => sK i (ph C) (by simp [ph])
  have sKnn := fun i => sK i (nn C) (by simp [nn])
  have sKone := fun i => sK i (one C) (by simp [one])
  have sKtmp := fun i => sK i (tmp C) (by simp [tmp])
  have hfits : ∀ v, v ≤ f + (HNFW.callBound C (augmentId A) + polyAlloc k N s) → Fits w v :=
    fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := hfits 1 (by unfold polyAlloc IntAugW.alloc; omega)
  have hpa1 : Fits w (pA + 1) := hfits _ (by omega)
  unfold program
  -- the table of `[A | I]`
  wram_exec [hpA, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gA C IntAugW.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₂ : IntMatTableAt w x₁.mem (x₁.regs (gA C IntAugW.pa)) A f := by
    have e : x₁.regs (gA C IntAugW.pa) = pA := by subst hx₁; wram_simp [hpA]
    rw [em₁, e]; exact hA
  have hfA : Fits w (f + IntAugW.alloc k N) := hfits _ (by unfold polyAlloc; omega)
  wram_call (IntAugW.exec hw (x₁.comap (gA C)) a₁ a₂ hfA)
    renamed hinjA with y₁ ⟨⟨hres₁, htab₁, hF₁, hF₁', hm₁, -⟩, hout₁⟩
  rw [hF₁] at htab₁
  have hfr₁ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sA j q hq
  have k₁pa : y₁.regs (pa C) = pA := by
    rw [hfr₁ _ (le_refl _)]; subst hx₁; wram_simp [hpA]
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  -- the normal form of `[A | I]`
  wram_exec [hres₁, hF₁, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gW C (HNFW.beta C)) = radix w := by subst hx₂; wram_simp [k₁beta]
  have b₂ : x₂.regs (gW C (HNFW.half C)) = w / 2 := by subst hx₂; wram_simp [k₁half]
  have b₃ : x₂.regs (gW C (HNFW.frontier C)) = f + 7 + k * (N + k) := by
    subst hx₂; wram_simp [hF₁]
  have b₄ : IntMatTableAt w x₂.mem (x₂.regs (gW C (HNFW.pa C))) (augmentId A)
      (f + 7 + k * (N + k)) := by
    have e : x₂.regs (gW C (HNFW.pa C)) = f + 5 := by subst hx₂; wram_simp [hres₁]
    rw [em₂, e]; exact htab₁
  have hfW : Fits w (f + 7 + k * (N + k) + HNFW.alloc C (augmentId A)) := hfits _ (by
    rw [halW]; unfold polyAlloc IntAugW.alloc; omega)
  wram_call (HNFW.exec C hw (x₂.comap (gW C)) b₁ b₂ b₃ b₄ hfW)
    renamed hinjW with y₂ ⟨⟨hhnf₂, hF₂₁, hF₂₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y₂.regs (gW C (HNFW.res C)) = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gW C (HNFW.frontier C)) = F := ⟨_, rfl⟩
  rw [hPH, hF₂] at hhnf₂
  rw [hF₂] at hF₂₁ hF₂₂
  have hfr₂ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sW j q hq
  have k₂pa : y₂.regs (pa C) = pA := by
    rw [hfr₂ _ (le_refl _)]; subst hx₂; wram_simp [k₁pa]
  have k₂beta : y₂.regs (beta C) = radix w := by
    rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
  have k₂half : y₂.regs (half C) = w / 2 := by
    rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
  have hmx₂ : ∀ a < f + 7 + k * (N + k), y₂.mem a = y₁.mem a := fun a ha => by
    rw [hm₂ a ha, em₂]
  have hn₂ : y₂.mem (pA + 1) = N := by
    rw [hmx₂ _ (by omega), hmx₁ _ (by omega)]; exact hAn
  -- the kernel rows
  wram_exec [hPH, hF₂, k₂pa, hn₂]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (gK C KerOut.frontier) = F₂ := by subst hx₃; wram_simp [hF₂]
  have c₂ : IntMatTableAt w x₃.mem (x₃.regs (gK C KerOut.ph))
      ((SquareHNFOracle.toHNFOracle O).run (augmentId A)) F₂ := by
    have e : x₃.regs (gK C KerOut.ph) = PH := by subst hx₃; wram_simp [hPH]
    rw [em₃, e]; exact hhnf₂
  have c₃ : x₃.regs (gK C KerOut.nn) = N := by subst hx₃; wram_simp [k₂pa, hn₂]
  have hfK : Fits w (F₂ + KerOut.alloc k) := hfits _ (by
    rw [halW] at hF₂₂; unfold polyAlloc at *; omega)
  wram_call (KerOut.exec hw (x₃.comap (gK C)) c₁ c₂ c₃ hfK)
    renamed hinjK with y₃ ⟨⟨hres₃, htab₃, hF₃₁, hF₃₂, hm₃, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (gK C KerOut.frontier) = F := ⟨_, rfl⟩
  rw [hF₃] at htab₃ hF₃₁ hF₃₂
  have hfr₃ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => sK j q hq
  have k₃pa : y₃.regs (pa C) = pA := by
    rw [hfr₃ _ (le_refl _)]; subst hx₃; wram_simp [k₂pa]
  have k₃beta : y₃.regs (beta C) = radix w := by
    rw [hfr₃ _ (by simp [beta])]; subst hx₃; wram_simp [k₂beta]
  have k₃half : y₃.regs (half C) = w / 2 := by
    rw [hfr₃ _ (by simp [half])]; subst hx₃; wram_simp [k₂half]
  have hmx₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
  wram_exec [hres₃, hF₃]
  refine ⟨?_, ?_, by wram_simp; omega, ?_, fun a ha => ?_, by wram_simp [k₃beta],
    by wram_simp [k₃half], by wram_simp [k₃pa]⟩
  · rw [htiW]; unfold polyTime; omega
  · wram_simp
    rw [intKernel_toHermiteOracle]
    exact intVecListAt_ofFn htab₃
  · wram_simp
    rw [halW] at hF₂₂
    unfold polyAlloc at *
    omega
  · wram_simp
    rw [hmx₃ a (by omega), hmx₂ a (by omega), hmx₁ a ha]

/-- `IntKernelW.exec` on renamed registers. -/
theorem exec_rename (C : SquareHNFCode O) {r w : ℕ} (g : Fin (C.r + 200) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {k N f : ℕ} {A : Matrix (Fin k) (Fin N) ℤ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hA : IntMatTableAt w x.mem (x.regs (g (pa C))) A f)
    (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A) ∧
      IntVecListAt w y.mem (y.regs (g (res C)))
        (intKernel (SquareHNFOracle.toHNFOracle O).toHermiteOracle A) (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C A ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pa C)) = x.regs (g (pa C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- **The instruction bound at the input size**: the contract's bound at `intMatSize [A | I]`
plus the polynomial part. -/
theorem time_le (C : SquareHNFCode O) {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
    time C A ≤ citedPolyBound C.c (intMatSize A + k + k * k) + polyTime k N (intMatSize A) := by
  unfold time
  have := HNFW.callBound_le C (augmentId A)
  rw [intMatSize_augmentId] at this
  omega

/-- **The allocation at the input size**. -/
theorem alloc_le (C : SquareHNFCode O) {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℤ) :
    alloc C A ≤ citedPolyBound C.c (intMatSize A + k + k * k) + polyAlloc k N (intMatSize A) := by
  unfold alloc
  have := HNFW.callBound_le C (augmentId A)
  rw [intMatSize_augmentId] at this
  omega

end IntKernelW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### Bases of projected lattices on the word RAM: `ProjBasisW` -/

namespace ProjBasisW

open SectionsW

variable {O : SquareHNFOracle}

/-- The bank of `ProjListW.program` (registers `0, …, 169`). -/
def gP (C : SquareHNFCode O) : Fin 170 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `SpanBasisW.program C` (registers `0, …, C.r + 169`). -/
def gS (C : SquareHNFCode O) : Fin (C.r + 170) → Fin (C.r + 200) := Fin.castLE (by omega)
/-- Input: the address of the Gram matrix `G` (preserved). -/
def pg (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 170, by omega⟩
/-- Input: the address of the list `B` (preserved). -/
def pb (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 171, by omega⟩
/-- Input: the address of the list `W` (preserved). -/
def pw (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 172, by omega⟩
/-- The radix (preserved). -/
def beta (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 173, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 174, by omega⟩
/-- The frontier. -/
def frontier (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 175, by omega⟩
/-- Output: the address of the list `projBasis G B W`. -/
def res (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 176, by omega⟩
/-- The address of the list of projections. -/
def pl (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 177, by omega⟩

/-- **A basis of the projected lattice `π_{W⊥} ℤB` on the word RAM** (`projBasis` through
`toHermiteOracle` of `SquareHNFOracle.toHNFOracle O`): the projections `projAwayF G W B[i]`
(`ProjListW`), then an integral basis of their integer span (`SpanBasisW`). -/
def program (C : SquareHNFCode O) : Code .standard (C.r + 200) :=
  .seq (.op (.copy (gP C ProjListW.pg) (pg C))) <|
  .seq (.op (.copy (gP C ProjListW.pb) (pb C))) <|
  .seq (.op (.copy (gP C ProjListW.pw) (pw C))) <|
  .seq (.op (.copy (gP C ProjListW.beta) (beta C))) <|
  .seq (.op (.copy (gP C ProjListW.half) (half C))) <|
  .seq (.op (.copy (gP C ProjListW.frontier) (frontier C))) <|
  .seq (ProjListW.program.rename (gP C)) <|
  .seq (.op (.copy (pl C) (gP C ProjListW.res))) <|
  .seq (.op (.copy (frontier C) (gP C ProjListW.frontier))) <|
  .seq (.op (.copy (gS C (SpanBasisW.pv C)) (pl C))) <|
  .seq (.op (.copy (gS C (SpanBasisW.beta C)) (beta C))) <|
  .seq (.op (.copy (gS C (SpanBasisW.half C)) (half C))) <|
  .seq (.op (.copy (gS C (SpanBasisW.frontier C)) (frontier C))) <|
  .seq ((SpanBasisW.program C).rename (gS C)) <|
  .seq (.op (.copy (res C) (gS C (SpanBasisW.res C)))) <|
  .op (.copy (frontier C) (gS C (SpanBasisW.frontier C)))

/-- The bound `k + n + k n (2 projHt)` on the size `ratVecListSize` of the list of projections. -/
def projSize (n k r H : ℕ) : ℕ := k + n + k * (n * (2 * projHt n k r H))

/-- The part of the instruction bound outside the cited program, for dimension `n`, `k = |B|`,
`r = |W|` and input heights at most `H`: the projections (`ProjListW` at `2 H` bits and digits) and
the parts `SpanBasisW.polyTime`, `HNFW.polyTime` at the size bound `projSize n k r H` (a
polynomial in `n, k, r, H`). -/
def polyTime (n k r H : ℕ) : ℕ :=
  ProjListW.time n k r (2 * H) (2 * H) +
    HNFW.polyTime k (n + k) (SpanBasisW.augSize k n (projSize n k r H)) +
    SpanBasisW.polyTime k n (projSize n k r H) + 20

/-- The part of the allocation outside the cited program. -/
def polyAlloc (n k r H : ℕ) : ℕ :=
  ProjListW.alloc n k r (2 * H) (2 * H) +
    HNFW.polyAlloc k (n + k) (SpanBasisW.augSize k n (projSize n k r H)) +
    SpanBasisW.polyAlloc k n (projSize n k r H)

/-- The instruction bound: the contract's bound at the actual call argument
`[intRows (B.map (projAwayF G W)) | I]` (through `HNFW.callBound`) plus the explicit function
`polyTime` of the dimensions and the input height `H`. -/
def time (C : SquareHNFCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (H : ℕ) : ℕ :=
  HNFW.callBound C (augmentId (intRows (B.map (projAwayF G W)))) +
    polyTime n B.length W.length H

/-- The cells allocated at the frontier. -/
def alloc (C : SquareHNFCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (H : ℕ) : ℕ :=
  HNFW.callBound C (augmentId (intRows (B.map (projAwayF G W)))) +
    polyAlloc n B.length W.length H

/-- **A basis of the projected lattice on the word RAM.** For the cited program `C` of [KB79]
(`SquareHNFCode O`), a Gram matrix `G` at `pg` (`MatAt`), lists `B`, `W` of vectors of length `n`
at `pb`, `pw` (`VecListAt`), all below the frontier `f` with entries of height at most `H`, the
radix in `beta`, `w / 2` in `half`, and the largest address `f + alloc C G B W H` fitting a word,
the program leaves in `res` the address of the list
`projBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G B W`, a basis of `π_{W⊥} ℤB`, within
`time C G B W H` instructions. Memory below `f` and the registers `beta`, `half`, `pg`, `pb`, `pw`
are unchanged. -/
theorem exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 200)) {n f H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpb : VecListAt w x.mem (x.regs (pb C)) B.get f)
    (hpw : VecListAt w x.mem (x.regs (pw C)) W.get f)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (hfit : Fits w (f + alloc C G B W H)) :
    ∃ y, ExecWithin w (program C) x y (time C G B W H) ∧
      VecListAt w y.mem (y.regs (res C))
        (projBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G B W).get
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C G B W H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pb C) = x.regs (pb C) ∧
      y.regs (pw C) = x.regs (pw C) := by
  -- sizes
  have hGb : ∀ i j, ratBits (G i j) ≤ 2 * H := fun i j => (bits_of_ht hw (hG i j)).1
  have hGd : ∀ i j, ratDigits w (G i j) ≤ 2 * H := fun i j => (bits_of_ht hw (hG i j)).2
  have hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ 2 * H := fun v hv i => (bits_of_ht hw (hB v hv i)).1
  have hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ 2 * H := fun v hv i =>
    (bits_of_ht hw (hB v hv i)).2
  have hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ 2 * H := fun v hv i => (bits_of_ht hw (hW v hv i)).1
  have hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ 2 * H := fun v hv i =>
    (bits_of_ht hw (hW v hv i)).2
  have hLlen : (B.map (projAwayF G W)).length = B.length := List.length_map _
  have hLsz : SpanBasisW.ratVecListSize (B.map (projAwayF G W)) ≤
      projSize n B.length W.length H := by
    have := ratVecListSize_le (ht_mem_map_projAwayF_le hG hB hW)
    rw [hLlen] at this
    unfold projSize
    exact this
  have hST := spanTime_le C hLlen.le hLsz
  have hSA := spanAlloc_le C hLlen.le hLsz
  obtain ⟨cb, hcb⟩ : ∃ c, HNFW.callBound C (augmentId (intRows (B.map (projAwayF G W)))) = c :=
    ⟨_, rfl⟩
  rw [hcb] at hST hSA
  have hal : alloc C G B W H = cb + polyAlloc n B.length W.length H := by rw [alloc, hcb]
  have hti : time C G B W H = cb + polyTime n B.length W.length H := by rw [time, hcb]
  rw [hal] at hfit ⊢
  rw [hti]
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  obtain ⟨pW, hpW⟩ : ∃ p, x.regs (pw C) = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpB] at hpb ⊢
  rw [hpW] at hpw ⊢
  have hinjP : (gP C).Injective := Fin.castLE_injective _
  have hinjS : (gS C).Injective := Fin.castLE_injective _
  have sP : ∀ (i : Fin 170) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gP C i ≠ q :=
    fun i q hq h => by
      have : ((gP C i : Fin (C.r + 200)) : ℕ) < 170 := i.2
      rw [h] at this; omega
  have sS : ∀ (i : Fin (C.r + 170)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gS C i ≠ q :=
    fun i q hq h => by
      have : ((gS C i : Fin (C.r + 200)) : ℕ) < C.r + 170 := i.2
      rw [h] at this; omega
  have sPpg := fun i => sP i (pg C) (le_refl _)
  have sPpb := fun i => sP i (pb C) (by simp [pb])
  have sPpw := fun i => sP i (pw C) (by simp [pw])
  have sPbeta := fun i => sP i (beta C) (by simp [beta])
  have sPhalf := fun i => sP i (half C) (by simp [half])
  have sPfr := fun i => sP i (frontier C) (by simp [frontier])
  have sPres := fun i => sP i (res C) (by simp [res])
  have sPpl := fun i => sP i (pl C) (by simp [pl])
  have sSpg := fun i => sS i (pg C) (le_refl _)
  have sSpb := fun i => sS i (pb C) (by simp [pb])
  have sSpw := fun i => sS i (pw C) (by simp [pw])
  have sSbeta := fun i => sS i (beta C) (by simp [beta])
  have sShalf := fun i => sS i (half C) (by simp [half])
  have sSfr := fun i => sS i (frontier C) (by simp [frontier])
  have sSres := fun i => sS i (res C) (by simp [res])
  have sSpl := fun i => sS i (pl C) (by simp [pl])
  have hfits : ∀ v, v ≤ f + (cb + polyAlloc n B.length W.length H) → Fits w v :=
    fun v hv => hfit.of_le hv
  unfold program
  -- the projections
  wram_exec [hpG, hpB, hpW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gP C ProjListW.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gP C ProjListW.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gP C ProjListW.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₄ : MatAt w x₁.mem (x₁.regs (gP C ProjListW.pg)) G f := by
    have e : x₁.regs (gP C ProjListW.pg) = pG := by subst hx₁; wram_simp [hpG]
    rw [em₁, e]; exact hpg
  have a₅ : VecListAt w x₁.mem (x₁.regs (gP C ProjListW.pb)) B.get f := by
    have e : x₁.regs (gP C ProjListW.pb) = pB := by subst hx₁; wram_simp [hpB]
    rw [em₁, e]; exact hpb
  have a₆ : VecListAt w x₁.mem (x₁.regs (gP C ProjListW.pw)) W.get f := by
    have e : x₁.regs (gP C ProjListW.pw) = pW := by subst hx₁; wram_simp [hpW]
    rw [em₁, e]; exact hpw
  have hfP : Fits w (f + ProjListW.alloc n B.length W.length (2 * H) (2 * H)) :=
    hfits _ (by unfold polyAlloc; omega)
  wram_call (ProjListW.exec hw (x₁.comap (gP C)) a₁ a₂ a₃ a₄ a₅ a₆ hGb hGd hBb hBd hWb hWd hfP)
    renamed hinjP with y₁ ⟨⟨hres₁, hlist₁, hF₁, hm₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁'⟩ : ∃ F, y₁.regs (gP C ProjListW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁'] at hlist₁ hF₁
  have hfr₁ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sP j q hq
  have k₁ : y₁.regs (pg C) = pG ∧ y₁.regs (pb C) = pB ∧ y₁.regs (pw C) = pW ∧
      y₁.regs (beta C) = radix w ∧ y₁.regs (half C) = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₁ _ (le_refl _)]; subst hx₁; wram_simp [hpG]
    · rw [hfr₁ _ (by simp [pb])]; subst hx₁; wram_simp [hpB]
    · rw [hfr₁ _ (by simp [pw])]; subst hx₁; wram_simp [hpW]
    · rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
    · rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  obtain ⟨k₁pg, k₁pb, k₁pw, k₁beta, k₁half⟩ := k₁
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  have hFf : f ≤ F₁ := by have := hlist₁.1; omega
  -- the integral basis
  wram_exec [hres₁, hF₁', k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gS C (SpanBasisW.beta C)) = radix w := by subst hx₂; wram_simp [k₁beta]
  have b₂ : x₂.regs (gS C (SpanBasisW.half C)) = w / 2 := by subst hx₂; wram_simp [k₁half]
  have b₃ : x₂.regs (gS C (SpanBasisW.frontier C)) = F₁ := by subst hx₂; wram_simp [hF₁']
  have b₄ : VecListAt w x₂.mem (x₂.regs (gS C (SpanBasisW.pv C)))
      (B.map (projAwayF G W)).get F₁ := by
    have e : x₂.regs (gS C (SpanBasisW.pv C)) = f := by subst hx₂; wram_simp [hres₁]
    rw [em₂, e]; exact vecListAt_map_projAwayF hlist₁
  have hfS : Fits w (F₁ + SpanBasisW.alloc C (B.map (projAwayF G W))) :=
    hfits _ (by unfold polyAlloc at *; omega)
  wram_call (SpanBasisW.exec C hw (x₂.comap (gS C)) b₁ b₂ b₃ b₄ hfS)
    renamed hinjS with y₂ ⟨⟨hbas₂, -, -, hF₂₁, hF₂₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₂.regs (gS C (SpanBasisW.res C)) = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gS C (SpanBasisW.frontier C)) = F := ⟨_, rfl⟩
  rw [hPR, hF₂] at hbas₂
  rw [hF₂] at hF₂₁ hF₂₂
  have hfr₂ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sS j q hq
  have k₂ : y₂.regs (pg C) = pG ∧ y₂.regs (pb C) = pB ∧ y₂.regs (pw C) = pW ∧
      y₂.regs (beta C) = radix w ∧ y₂.regs (half C) = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₂ _ (le_refl _)]; subst hx₂; wram_simp [k₁pg]
    · rw [hfr₂ _ (by simp [pb])]; subst hx₂; wram_simp [k₁pb]
    · rw [hfr₂ _ (by simp [pw])]; subst hx₂; wram_simp [k₁pw]
    · rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
    · rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
  obtain ⟨k₂pg, k₂pb, k₂pw, k₂beta, k₂half⟩ := k₂
  have hmx₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  wram_exec [hPR, hF₂]
  refine ⟨by unfold polyTime; omega, ?_, by wram_simp; omega,
    by wram_simp; unfold polyAlloc at *; omega, fun a ha => ?_, by wram_simp [k₂beta],
    by wram_simp [k₂half], by wram_simp [k₂pg], by wram_simp [k₂pb], by wram_simp [k₂pw]⟩
  · wram_simp
    exact hbas₂
  · wram_simp
    rw [hmx₂ a (by omega), hmx₁ a ha]

/-- `ProjBasisW.exec` on renamed registers. -/
theorem exec_rename (C : SquareHNFCode O) {r w : ℕ} (g : Fin (C.r + 200) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {n f H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hbeta : x.regs (g (beta C)) = radix w)
    (hhalf : x.regs (g (half C)) = w / 2) (hf : x.regs (g (frontier C)) = f)
    (hpg : MatAt w x.mem (x.regs (g (pg C))) G f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) B.get f)
    (hpw : VecListAt w x.mem (x.regs (g (pw C))) W.get f)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (hfit : Fits w (f + alloc C G B W H)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C G B W H) ∧
      VecListAt w y.mem (y.regs (g (res C)))
        (projBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G B W).get
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C G B W H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pb C)) = x.regs (g (pb C)) ∧ y.regs (g (pw C)) = x.regs (g (pw C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec C hw (x.comap g) hbeta hhalf hf hpg hpb hpw hG hB hW hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- **The instruction bound at the input heights**: the cited bound at
`augSize k n (projSize n k r H)` plus the polynomial part, a bound depending only on the
dimensions, the input height `H` and the constant of the cited program. -/
theorem time_le (C : SquareHNFCode O) {n H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    time C G B W H ≤
      citedPolyBound C.c (SpanBasisW.augSize B.length n (projSize n B.length W.length H)) +
        polyTime n B.length W.length H := by
  have hLlen : (B.map (projAwayF G W)).length = B.length := List.length_map _
  have hLsz : SpanBasisW.ratVecListSize (B.map (projAwayF G W)) ≤
      projSize n B.length W.length H := by
    have := ratVecListSize_le (ht_mem_map_projAwayF_le hG hB hW)
    rw [hLlen] at this
    exact this
  have := callBound_intRows_le C hLlen.le hLsz
  unfold time
  omega

/-- **The allocation at the input heights**. -/
theorem alloc_le (C : SquareHNFCode O) {n H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    alloc C G B W H ≤
      citedPolyBound C.c (SpanBasisW.augSize B.length n (projSize n B.length W.length H)) +
        polyAlloc n B.length W.length H := by
  have hLlen : (B.map (projAwayF G W)).length = B.length := List.length_map _
  have hLsz : SpanBasisW.ratVecListSize (B.map (projAwayF G W)) ≤
      projSize n B.length W.length H := by
    have := ratVecListSize_le (ht_mem_map_projAwayF_le hG hB hW)
    rw [hLlen] at this
    exact this
  have := callBound_intRows_le C hLlen.le hLsz
  unfold alloc
  omega

end ProjBasisW

/-! ### The projected lattice of the shell chain: `QuotientW` -/

namespace QuotientW

open SectionsW

variable {O : SquareHNFOracle}

/-- **The projected lattice `J = π_{V⊥} K` on the word RAM** (`quotientF`, Algorithm 1.1, line
13): `ProjBasisW.program` run on the shell `X(K) = shellOf OV G B` (in `pw`). -/
abbrev program (C : SquareHNFCode O) : Code .standard (C.r + 200) := ProjBasisW.program C

/-- **The projected lattice on the word RAM.** With the shell list `shellOf OV G B` at `pw`
(computed beforehand), `ProjBasisW` leaves in `res` the address of the list
`quotientF (SquareHNFOracle.toHNFOracle O).toHermiteOracle OV G B`, within
`ProjBasisW.time C G B (shellOf OV G B) H` instructions. -/
theorem exec (C : SquareHNFCode O) (OV : VoronoiOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (C.r + 200)) {n f H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)}
    (hbeta : x.regs (ProjBasisW.beta C) = radix w) (hhalf : x.regs (ProjBasisW.half C) = w / 2)
    (hf : x.regs (ProjBasisW.frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (ProjBasisW.pg C)) G f)
    (hpb : VecListAt w x.mem (x.regs (ProjBasisW.pb C)) B.get f)
    (hpw : VecListAt w x.mem (x.regs (ProjBasisW.pw C)) (shellOf OV G B).get f)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hX : ∀ v ∈ shellOf OV G B, ∀ j, ht (v j) ≤ H)
    (hfit : Fits w (f + ProjBasisW.alloc C G B (shellOf OV G B) H)) :
    ∃ y, ExecWithin w (program C) x y (ProjBasisW.time C G B (shellOf OV G B) H) ∧
      VecListAt w y.mem (y.regs (ProjBasisW.res C))
        (quotientF (SquareHNFOracle.toHNFOracle O).toHermiteOracle OV G B).get
        (y.regs (ProjBasisW.frontier C)) ∧
      f ≤ y.regs (ProjBasisW.frontier C) ∧
      y.regs (ProjBasisW.frontier C) ≤ f + ProjBasisW.alloc C G B (shellOf OV G B) H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (ProjBasisW.beta C) = radix w ∧
      y.regs (ProjBasisW.half C) = w / 2 ∧ y.regs (ProjBasisW.pg C) = x.regs (ProjBasisW.pg C) ∧
      y.regs (ProjBasisW.pb C) = x.regs (ProjBasisW.pb C) ∧
      y.regs (ProjBasisW.pw C) = x.regs (ProjBasisW.pw C) :=
  ProjBasisW.exec C hw x hbeta hhalf hf hpg hpb hpw hG hB hX hfit

end QuotientW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### Bases of sections on the word RAM: `SectionBasisW` -/

namespace SectionBasisW

open SectionsW

variable {O : SquareHNFOracle}

/-- The bank of `ProjListW.program` (registers `0, …, 169`). -/
def gP (C : SquareHNFCode O) : Fin 170 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `HNFDen.program` (registers `0, …, 50`). -/
def gD (C : SquareHNFCode O) : Fin 51 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `HNFAug.program` (registers `0, …, 62`). -/
def gA (C : SquareHNFCode O) : Fin 63 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `HNFW.program C` (registers `0, …, C.r + 149`). -/
def gW (C : SquareHNFCode O) : Fin (C.r + 150) → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `KerOut.program` (registers `0, …, 99`). -/
def gK (C : SquareHNFCode O) : Fin 100 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `ComboW.program` (registers `0, …, 127`). -/
def gC (C : SquareHNFCode O) : Fin 128 → Fin (C.r + 200) := Fin.castLE (by omega)
/-- The bank of `SpanBasisW.program C` (registers `0, …, C.r + 169`). -/
def gS (C : SquareHNFCode O) : Fin (C.r + 170) → Fin (C.r + 200) := Fin.castLE (by omega)
/-- Input: the address of the Gram matrix `G` (preserved). -/
def pg (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 170, by omega⟩
/-- Input: the address of the list `B` (preserved). -/
def pb (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 171, by omega⟩
/-- Input: the address of the list `W` (preserved). -/
def pw (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 172, by omega⟩
/-- The radix (preserved). -/
def beta (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 173, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 174, by omega⟩
/-- The frontier. -/
def frontier (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 175, by omega⟩
/-- Output: the address of the list `sectionBasis G B W`. -/
def res (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 176, by omega⟩
/-- The address of the list of projections. -/
def pl (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 177, by omega⟩
/-- The address of their common denominator. -/
def pd (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 178, by omega⟩
/-- The address of the table of `[sectionRows G B W | I]`. -/
def pt (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 179, by omega⟩
/-- The address of the table of its normal form. -/
def ph (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 180, by omega⟩
/-- The address of the table of the kernel vectors. -/
def pk (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 181, by omega⟩
/-- The address of the list of combinations. -/
def pc (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 182, by omega⟩
/-- The dimension `n`. -/
def nn (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 183, by omega⟩
/-- Constant one. -/
def one (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 184, by omega⟩
/-- Address scratch. -/
def tmp (C : SquareHNFCode O) : Fin (C.r + 200) := ⟨C.r + 185, by omega⟩

/-- **The integral kernel of the cleared projections**: the projections `projAwayF G W B[i]`
(`ProjListW`), their common denominator (`HNFDen`), the table of `[sectionRows G B W | I]`
(`HNFAug`), its normal form (`HNFW`, calling the cited program) and the kernel rows (`KerOut`). -/
def front (C : SquareHNFCode O) : Code .standard (C.r + 200) :=
  .seq (.op (.copy (gP C ProjListW.pg) (pg C))) <|
  .seq (.op (.copy (gP C ProjListW.pb) (pb C))) <|
  .seq (.op (.copy (gP C ProjListW.pw) (pw C))) <|
  .seq (.op (.copy (gP C ProjListW.beta) (beta C))) <|
  .seq (.op (.copy (gP C ProjListW.half) (half C))) <|
  .seq (.op (.copy (gP C ProjListW.frontier) (frontier C))) <|
  .seq (ProjListW.program.rename (gP C)) <|
  .seq (.op (.copy (pl C) (gP C ProjListW.res))) <|
  .seq (.op (.copy (frontier C) (gP C ProjListW.frontier))) <|
  .seq (.op (.copy (gD C HNFDen.pv) (pl C))) <|
  .seq (.op (.copy (gD C HNFDen.beta) (beta C))) <|
  .seq (.op (.copy (gD C HNFDen.half) (half C))) <|
  .seq (.op (.copy (gD C HNFDen.frontier) (frontier C))) <|
  .seq (HNFDen.program.rename (gD C)) <|
  .seq (.op (.copy (pd C) (gD C HNFDen.res))) <|
  .seq (.op (.copy (frontier C) (gD C HNFDen.frontier))) <|
  .seq (.op (.copy (gA C HNFAug.pv) (pl C))) <|
  .seq (.op (.copy (gA C HNFAug.pd) (pd C))) <|
  .seq (.op (.copy (gA C HNFAug.beta) (beta C))) <|
  .seq (.op (.copy (gA C HNFAug.half) (half C))) <|
  .seq (.op (.copy (gA C HNFAug.frontier) (frontier C))) <|
  .seq (HNFAug.program.rename (gA C)) <|
  .seq (.op (.copy (pt C) (gA C HNFAug.res))) <|
  .seq (.op (.copy (frontier C) (gA C HNFAug.frontier))) <|
  .seq (.op (.copy (gW C (HNFW.pa C)) (pt C))) <|
  .seq (.op (.copy (gW C (HNFW.beta C)) (beta C))) <|
  .seq (.op (.copy (gW C (HNFW.half C)) (half C))) <|
  .seq (.op (.copy (gW C (HNFW.frontier C)) (frontier C))) <|
  .seq ((HNFW.program C).rename (gW C)) <|
  .seq (.op (.copy (ph C) (gW C (HNFW.res C)))) <|
  .seq (.op (.copy (frontier C) (gW C (HNFW.frontier C)))) <|
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (Op.bin .add (tmp C) (pl C) (one C))) <|
  .seq (.op (.load (nn C) (tmp C))) <|
  .seq (.op (.copy (gK C KerOut.ph) (ph C))) <|
  .seq (.op (.copy (gK C KerOut.nn) (nn C))) <|
  .seq (.op (.copy (gK C KerOut.frontier) (frontier C))) <|
  .seq (KerOut.program.rename (gK C)) <|
  .seq (.op (.copy (pk C) (gK C KerOut.res))) <|
  .op (.copy (frontier C) (gK C KerOut.frontier))

/-- **The section basis from the kernel**: the combinations `intCombo B u` of the kernel vectors
`u` (`ComboW`), then an integral basis of their integer span (`SpanBasisW`). -/
def back (C : SquareHNFCode O) : Code .standard (C.r + 200) :=
  .seq (.op (.copy (gC C ComboW.pb) (pb C))) <|
  .seq (.op (.copy (gC C ComboW.pu) (pk C))) <|
  .seq (.op (.copy (gC C ComboW.beta) (beta C))) <|
  .seq (.op (.copy (gC C ComboW.half) (half C))) <|
  .seq (.op (.copy (gC C ComboW.frontier) (frontier C))) <|
  .seq (ComboW.program.rename (gC C)) <|
  .seq (.op (.copy (pc C) (gC C ComboW.res))) <|
  .seq (.op (.copy (frontier C) (gC C ComboW.frontier))) <|
  .seq (.op (.copy (gS C (SpanBasisW.pv C)) (pc C))) <|
  .seq (.op (.copy (gS C (SpanBasisW.beta C)) (beta C))) <|
  .seq (.op (.copy (gS C (SpanBasisW.half C)) (half C))) <|
  .seq (.op (.copy (gS C (SpanBasisW.frontier C)) (frontier C))) <|
  .seq ((SpanBasisW.program C).rename (gS C)) <|
  .seq (.op (.copy (res C) (gS C (SpanBasisW.res C)))) <|
  .op (.copy (frontier C) (gS C (SpanBasisW.frontier C)))

/-- **A basis of the section `ℤB ∩ ⟨W⟩` on the word RAM**: `front`, then `back`. -/
def program (C : SquareHNFCode O) : Code .standard (C.r + 200) := .seq (front C) (back C)

/-- The part of the instruction bound of `front` outside the cited program. -/
def frontPoly (n k r H : ℕ) : ℕ :=
  ProjListW.time n k r (2 * H) (2 * H) + HNFDen.time k n (projHt n k r H) +
    HNFAug.time k n (projHt n k r H) +
    HNFW.polyTime k (n + k) (SpanBasisW.augSize k n (projHt n k r H)) + KerOut.time k n + 40

/-- The part of the allocation of `front` outside the cited program. -/
def frontAllocP (n k r H : ℕ) : ℕ :=
  ProjListW.alloc n k r (2 * H) (2 * H) + HNFDen.alloc k n (projHt n k r H) +
    HNFAug.alloc k n (projHt n k r H) +
    HNFW.polyAlloc k (n + k) (SpanBasisW.augSize k n (projHt n k r H)) + KerOut.alloc k

/-- The bit bound `2 (H + kerHt)` of the entries of `B` and of the kernel vectors. -/
def comboBits (n k r H : ℕ) : ℕ := 2 * (H + kerHt n k r H)

/-- The bound `k + n + k n (2 comboHt)` on the size of the list of combinations. -/
def comboSize (n k r H : ℕ) : ℕ := k + n + k * (n * (2 * comboHt n k r H))

/-- The part of the instruction bound outside the cited program, for dimension `n`, `k = |B|`,
`r = |W|` and input heights at most `H`: `front`, `ComboW` and the parts of `HNFW` and `SpanBasisW`
at the explicit size bounds `projHt`, `comboBits` and `comboSize` (polynomials in `n, k, r, H`). -/
def polyTime (n k r H : ℕ) : ℕ :=
  frontPoly n k r H + ComboW.time k k n (comboBits n k r H) (comboBits n k r H) +
    HNFW.polyTime k (n + k) (SpanBasisW.augSize k n (comboSize n k r H)) +
    SpanBasisW.polyTime k n (comboSize n k r H) + 20

/-- The part of the allocation outside the cited program. -/
def polyAlloc (n k r H : ℕ) : ℕ :=
  frontAllocP n k r H + ComboW.alloc k k n (comboBits n k r H) (comboBits n k r H) +
    HNFW.polyAlloc k (n + k) (SpanBasisW.augSize k n (comboSize n k r H)) +
    SpanBasisW.polyAlloc k n (comboSize n k r H)

/-- The instruction bound: the contract's bounds at the two actual call arguments,
`[sectionRows G B W | I]` and `[intRows L | I]` for the list `L` of combinations of the kernel
vectors (through `HNFW.callBound`), plus the explicit function `polyTime` of the dimensions and
the input height `H`. -/
def time (C : SquareHNFCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (H : ℕ) : ℕ :=
  HNFW.callBound C (augmentId (sectionRows G B W)) +
    HNFW.callBound C (augmentId (intRows ((intKernel (SquareHNFOracle.toHNFOracle O).toHermiteOracle
      (sectionRows G B W)).map (intCombo B)))) + polyTime n B.length W.length H

/-- The cells allocated at the frontier. -/
def alloc (C : SquareHNFCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (H : ℕ) : ℕ :=
  HNFW.callBound C (augmentId (sectionRows G B W)) +
    HNFW.callBound C (augmentId (intRows ((intKernel (SquareHNFOracle.toHNFOracle O).toHermiteOracle
      (sectionRows G B W)).map (intCombo B)))) + polyAlloc n B.length W.length H

/-- `ComboW.time` is monotone in the number of rows. -/
theorem comboTime_mono {R R' k n β ℓ : ℕ} (h : R ≤ R') :
    ComboW.time R k n β ℓ ≤ ComboW.time R' k n β ℓ := by
  unfold ComboW.time; have := Nat.mul_le_mul_right (k * 17 + LinComb.time n k β ℓ + 24) h; omega

/-- `ComboW.alloc` is monotone in the number of rows. -/
theorem comboAlloc_mono {R R' k n β ℓ : ℕ} (h : R ≤ R') :
    ComboW.alloc R k n β ℓ ≤ ComboW.alloc R' k n β ℓ := by
  unfold ComboW.alloc; have := Nat.mul_le_mul_right (ComboW.rowAlloc k n β ℓ) h; omega

/-- The instruction bound of `front`. -/
def frontTime (C : SquareHNFCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (H : ℕ) : ℕ :=
  HNFW.callBound C (augmentId (sectionRows G B W)) + frontPoly n B.length W.length H

/-- The cells allocated by `front`. -/
def frontAlloc (C : SquareHNFCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (H : ℕ) : ℕ :=
  HNFW.callBound C (augmentId (sectionRows G B W)) + frontAllocP n B.length W.length H

/-- **The integral kernel of the cleared projections on the word RAM**: `front` leaves in `pk` the
address of the table of `kerMat` of the normal form of `[sectionRows G B W | I]`, the rows of
`intKernel (sectionRows G B W)`. -/
theorem front_exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 200)) {n f H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpb : VecListAt w x.mem (x.regs (pb C)) B.get f)
    (hpw : VecListAt w x.mem (x.regs (pw C)) W.get f)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (hfit : Fits w (f + frontAlloc C G B W H)) :
    ∃ y, ExecWithin w (front C) x y (frontTime C G B W H) ∧
      IntMatTableAt w y.mem (y.regs (pk C))
        (Matrix.of (kerMat ((SquareHNFOracle.toHNFOracle O).run (augmentId (sectionRows G B W)))))
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + frontAlloc C G B W H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pb C) = x.regs (pb C) ∧
      y.regs (pw C) = x.regs (pw C) := by
  -- sizes
  have hGb : ∀ i j, ratBits (G i j) ≤ 2 * H := fun i j => (bits_of_ht hw (hG i j)).1
  have hGd : ∀ i j, ratDigits w (G i j) ≤ 2 * H := fun i j => (bits_of_ht hw (hG i j)).2
  have hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ 2 * H := fun v hv i => (bits_of_ht hw (hB v hv i)).1
  have hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ 2 * H := fun v hv i =>
    (bits_of_ht hw (hB v hv i)).2
  have hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ 2 * H := fun v hv i => (bits_of_ht hw (hW v hv i)).1
  have hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ 2 * H := fun v hv i =>
    (bits_of_ht hw (hW v hv i)).2
  have hPb : ∀ a c, (projAwayF G W (B.get a) c).num.natAbs ≤ 2 ^ projHt n B.length W.length H ∧
      (projAwayF G W (B.get a) c).den ≤ 2 ^ projHt n B.length W.length H :=
    fun a c => num_den_le_of_ht_le (ht_projAwayF_get_le hG hB hW a c)
  have hsz : intMatSize (augmentId (sectionRows G B W)) ≤
      SpanBasisW.augSize B.length n (projHt n B.length W.length H) :=
    intMatSize_augmentId_famRows_le hPb
  have hWT : HNFW.time C (augmentId (sectionRows G B W)) ≤
      HNFW.callBound C (augmentId (sectionRows G B W)) +
        HNFW.polyTime B.length (n + B.length)
          (SpanBasisW.augSize B.length n (projHt n B.length W.length H)) := by
    unfold HNFW.time
    have := hnfPolyTime_mono (le_refl B.length) (le_refl (n + B.length)) hsz
    omega
  have hWA : HNFW.alloc C (augmentId (sectionRows G B W)) ≤
      HNFW.callBound C (augmentId (sectionRows G B W)) +
        HNFW.polyAlloc B.length (n + B.length)
          (SpanBasisW.augSize B.length n (projHt n B.length W.length H)) := by
    unfold HNFW.alloc
    have := hnfPolyAlloc_mono (le_refl B.length) (le_refl (n + B.length)) hsz
    omega
  obtain ⟨cb, hcb⟩ : ∃ c, HNFW.callBound C (augmentId (sectionRows G B W)) = c := ⟨_, rfl⟩
  rw [hcb] at hWT hWA
  have hal : frontAlloc C G B W H = cb + frontAllocP n B.length W.length H := by
    rw [frontAlloc, hcb]
  have hti : frontTime C G B W H = cb + frontPoly n B.length W.length H := by rw [frontTime, hcb]
  rw [hal] at hfit ⊢
  rw [hti]
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  obtain ⟨pW, hpW⟩ : ∃ p, x.regs (pw C) = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpB] at hpb ⊢
  rw [hpW] at hpw ⊢
  have hinjP : (gP C).Injective := Fin.castLE_injective _
  have hinjD : (gD C).Injective := Fin.castLE_injective _
  have hinjA : (gA C).Injective := Fin.castLE_injective _
  have hinjW : (gW C).Injective := Fin.castLE_injective _
  have hinjK : (gK C).Injective := Fin.castLE_injective _
  have sP : ∀ (i : Fin (170)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gP C i ≠ q :=
    fun i q hq h => by
      have : ((gP C i : Fin (C.r + 200)) : ℕ) < 170 := i.2
      rw [h] at this; omega
  have sD : ∀ (i : Fin (51)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gD C i ≠ q :=
    fun i q hq h => by
      have : ((gD C i : Fin (C.r + 200)) : ℕ) < 51 := i.2
      rw [h] at this; omega
  have sA : ∀ (i : Fin (63)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gA C i ≠ q :=
    fun i q hq h => by
      have : ((gA C i : Fin (C.r + 200)) : ℕ) < 63 := i.2
      rw [h] at this; omega
  have sW : ∀ (i : Fin (C.r + 150)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gW C i ≠ q :=
    fun i q hq h => by
      have : ((gW C i : Fin (C.r + 200)) : ℕ) < C.r + 150 := i.2
      rw [h] at this; omega
  have sK : ∀ (i : Fin (100)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gK C i ≠ q :=
    fun i q hq h => by
      have : ((gK C i : Fin (C.r + 200)) : ℕ) < 100 := i.2
      rw [h] at this; omega
  have sPpg := fun i => sP i (pg C) (le_refl _)
  have sPpb := fun i => sP i (pb C) (by simp [pb])
  have sPpw := fun i => sP i (pw C) (by simp [pw])
  have sPbeta := fun i => sP i (beta C) (by simp [beta])
  have sPhalf := fun i => sP i (half C) (by simp [half])
  have sPfrontier := fun i => sP i (frontier C) (by simp [frontier])
  have sPres := fun i => sP i (res C) (by simp [res])
  have sPpl := fun i => sP i (pl C) (by simp [pl])
  have sPpd := fun i => sP i (pd C) (by simp [pd])
  have sPpt := fun i => sP i (pt C) (by simp [pt])
  have sPph := fun i => sP i (ph C) (by simp [ph])
  have sPpk := fun i => sP i (pk C) (by simp [pk])
  have sPpc := fun i => sP i (pc C) (by simp [pc])
  have sPnn := fun i => sP i (nn C) (by simp [nn])
  have sPone := fun i => sP i (one C) (by simp [one])
  have sPtmp := fun i => sP i (tmp C) (by simp [tmp])
  have sDpg := fun i => sD i (pg C) (le_refl _)
  have sDpb := fun i => sD i (pb C) (by simp [pb])
  have sDpw := fun i => sD i (pw C) (by simp [pw])
  have sDbeta := fun i => sD i (beta C) (by simp [beta])
  have sDhalf := fun i => sD i (half C) (by simp [half])
  have sDfrontier := fun i => sD i (frontier C) (by simp [frontier])
  have sDres := fun i => sD i (res C) (by simp [res])
  have sDpl := fun i => sD i (pl C) (by simp [pl])
  have sDpd := fun i => sD i (pd C) (by simp [pd])
  have sDpt := fun i => sD i (pt C) (by simp [pt])
  have sDph := fun i => sD i (ph C) (by simp [ph])
  have sDpk := fun i => sD i (pk C) (by simp [pk])
  have sDpc := fun i => sD i (pc C) (by simp [pc])
  have sDnn := fun i => sD i (nn C) (by simp [nn])
  have sDone := fun i => sD i (one C) (by simp [one])
  have sDtmp := fun i => sD i (tmp C) (by simp [tmp])
  have sApg := fun i => sA i (pg C) (le_refl _)
  have sApb := fun i => sA i (pb C) (by simp [pb])
  have sApw := fun i => sA i (pw C) (by simp [pw])
  have sAbeta := fun i => sA i (beta C) (by simp [beta])
  have sAhalf := fun i => sA i (half C) (by simp [half])
  have sAfrontier := fun i => sA i (frontier C) (by simp [frontier])
  have sAres := fun i => sA i (res C) (by simp [res])
  have sApl := fun i => sA i (pl C) (by simp [pl])
  have sApd := fun i => sA i (pd C) (by simp [pd])
  have sApt := fun i => sA i (pt C) (by simp [pt])
  have sAph := fun i => sA i (ph C) (by simp [ph])
  have sApk := fun i => sA i (pk C) (by simp [pk])
  have sApc := fun i => sA i (pc C) (by simp [pc])
  have sAnn := fun i => sA i (nn C) (by simp [nn])
  have sAone := fun i => sA i (one C) (by simp [one])
  have sAtmp := fun i => sA i (tmp C) (by simp [tmp])
  have sWpg := fun i => sW i (pg C) (le_refl _)
  have sWpb := fun i => sW i (pb C) (by simp [pb])
  have sWpw := fun i => sW i (pw C) (by simp [pw])
  have sWbeta := fun i => sW i (beta C) (by simp [beta])
  have sWhalf := fun i => sW i (half C) (by simp [half])
  have sWfrontier := fun i => sW i (frontier C) (by simp [frontier])
  have sWres := fun i => sW i (res C) (by simp [res])
  have sWpl := fun i => sW i (pl C) (by simp [pl])
  have sWpd := fun i => sW i (pd C) (by simp [pd])
  have sWpt := fun i => sW i (pt C) (by simp [pt])
  have sWph := fun i => sW i (ph C) (by simp [ph])
  have sWpk := fun i => sW i (pk C) (by simp [pk])
  have sWpc := fun i => sW i (pc C) (by simp [pc])
  have sWnn := fun i => sW i (nn C) (by simp [nn])
  have sWone := fun i => sW i (one C) (by simp [one])
  have sWtmp := fun i => sW i (tmp C) (by simp [tmp])
  have sKpg := fun i => sK i (pg C) (le_refl _)
  have sKpb := fun i => sK i (pb C) (by simp [pb])
  have sKpw := fun i => sK i (pw C) (by simp [pw])
  have sKbeta := fun i => sK i (beta C) (by simp [beta])
  have sKhalf := fun i => sK i (half C) (by simp [half])
  have sKfrontier := fun i => sK i (frontier C) (by simp [frontier])
  have sKres := fun i => sK i (res C) (by simp [res])
  have sKpl := fun i => sK i (pl C) (by simp [pl])
  have sKpd := fun i => sK i (pd C) (by simp [pd])
  have sKpt := fun i => sK i (pt C) (by simp [pt])
  have sKph := fun i => sK i (ph C) (by simp [ph])
  have sKpk := fun i => sK i (pk C) (by simp [pk])
  have sKpc := fun i => sK i (pc C) (by simp [pc])
  have sKnn := fun i => sK i (nn C) (by simp [nn])
  have sKone := fun i => sK i (one C) (by simp [one])
  have sKtmp := fun i => sK i (tmp C) (by simp [tmp])
  have hfits : ∀ v, v ≤ f + (cb + frontAllocP n B.length W.length H) → Fits w v :=
    fun v hv => hfit.of_le hv
  unfold front
  -- the projections
  wram_exec [hpG, hpB, hpW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gP C ProjListW.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gP C ProjListW.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gP C ProjListW.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₄ : MatAt w x₁.mem (x₁.regs (gP C ProjListW.pg)) G f := by
    have e : x₁.regs (gP C ProjListW.pg) = pG := by subst hx₁; wram_simp [hpG]
    rw [em₁, e]; exact hpg
  have a₅ : VecListAt w x₁.mem (x₁.regs (gP C ProjListW.pb)) B.get f := by
    have e : x₁.regs (gP C ProjListW.pb) = pB := by subst hx₁; wram_simp [hpB]
    rw [em₁, e]; exact hpb
  have a₆ : VecListAt w x₁.mem (x₁.regs (gP C ProjListW.pw)) W.get f := by
    have e : x₁.regs (gP C ProjListW.pw) = pW := by subst hx₁; wram_simp [hpW]
    rw [em₁, e]; exact hpw
  have hfP : Fits w (f + ProjListW.alloc n B.length W.length (2 * H) (2 * H)) :=
    hfits _ (by unfold frontAllocP; omega)
  wram_call (ProjListW.exec hw (x₁.comap (gP C)) a₁ a₂ a₃ a₄ a₅ a₆ hGb hGd hBb hBd hWb hWd hfP)
    renamed hinjP with y₁ ⟨⟨hres₁, hlist₁, hF₁, hm₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁'⟩ : ∃ F, y₁.regs (gP C ProjListW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁'] at hlist₁ hF₁
  have hfr₁ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sP j q hq
  have k₁ : y₁.regs (pg C) = pG ∧ y₁.regs (pb C) = pB ∧ y₁.regs (pw C) = pW ∧
      y₁.regs (beta C) = radix w ∧ y₁.regs (half C) = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₁ _ (le_refl _)]; subst hx₁; wram_simp [hpG]
    · rw [hfr₁ _ (by simp [pb])]; subst hx₁; wram_simp [hpB]
    · rw [hfr₁ _ (by simp [pw])]; subst hx₁; wram_simp [hpW]
    · rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
    · rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  obtain ⟨k₁pg, k₁pb, k₁pw, k₁beta, k₁half⟩ := k₁
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  have hl₁ := hlist₁.1
  have hl₁n : y₁.mem (f + 1) = n := hlist₁.2.2.1
  -- the common denominator of the projections
  wram_exec [hres₁, hF₁', k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gD C HNFDen.beta) = radix w := by subst hx₂; wram_simp [k₁beta]
  have b₂ : x₂.regs (gD C HNFDen.half) = w / 2 := by subst hx₂; wram_simp [k₁half]
  have b₃ : x₂.regs (gD C HNFDen.frontier) = F₁ := by subst hx₂; wram_simp [hF₁']
  have b₄ : VecListAt w x₂.mem (x₂.regs (gD C HNFDen.pv))
      (fun i : Fin B.length => projAwayF G W (B.get i)) F₁ := by
    have e : x₂.regs (gD C HNFDen.pv) = f := by subst hx₂; wram_simp [hres₁]
    rw [em₂, e]; exact hlist₁
  have hfD : Fits w (F₁ + HNFDen.alloc B.length n (projHt n B.length W.length H)) :=
    hfits _ (by unfold frontAllocP; omega)
  wram_call (HNFDen.exec hw (x₂.comap (gD C)) (fun a c => (hPb a c).2) b₁ b₂ b₃ b₄ hfD)
    renamed hinjD with y₂ ⟨⟨hden₂, hF₂₁, hF₂₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gD C HNFDen.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, y₂.regs (gD C HNFDen.res) = p := ⟨_, rfl⟩
  rw [hF₂, hPD] at hden₂
  rw [hF₂] at hF₂₁ hF₂₂
  have hfr₂ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sD j q hq
  have k₂ : y₂.regs (pg C) = pG ∧ y₂.regs (pb C) = pB ∧ y₂.regs (pw C) = pW ∧
      y₂.regs (beta C) = radix w ∧ y₂.regs (half C) = w / 2 ∧ y₂.regs (pl C) = f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₂ _ (le_refl _)]; subst hx₂; wram_simp [k₁pg]
    · rw [hfr₂ _ (by simp [pb])]; subst hx₂; wram_simp [k₁pb]
    · rw [hfr₂ _ (by simp [pw])]; subst hx₂; wram_simp [k₁pw]
    · rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
    · rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
    · rw [hfr₂ _ (by simp [pl])]; subst hx₂; wram_simp [hres₁]
  obtain ⟨k₂pg, k₂pb, k₂pw, k₂beta, k₂half, k₂pl⟩ := k₂
  have hmx₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  -- the table of `[sectionRows G B W | I]`
  wram_exec [k₂pl, hPD, hF₂, k₂beta, k₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (gA C HNFAug.beta) = radix w := by subst hx₃; wram_simp [k₂beta]
  have c₂ : x₃.regs (gA C HNFAug.half) = w / 2 := by subst hx₃; wram_simp [k₂half]
  have c₃ : x₃.regs (gA C HNFAug.frontier) = F₂ := by subst hx₃; wram_simp [hF₂]
  have c₄ : VecListAt w x₃.mem (x₃.regs (gA C HNFAug.pv))
      (fun i : Fin B.length => projAwayF G W (B.get i)) F₂ := by
    have e : x₃.regs (gA C HNFAug.pv) = f := by subst hx₃; wram_simp [k₂pl]
    rw [em₃, e]
    exact Proj.vecListAt_mono (hlist₁.mono_mem hmx₂) hF₂₁
  have c₅ : x₃.regs (gA C HNFAug.pd) = PD := by subst hx₃; wram_simp [hPD]
  have c₆ : NatAt w x₃.mem PD (famDen fun i : Fin B.length => projAwayF G W (B.get i)) F₂ := by
    rw [em₃]; exact hden₂
  have hfA : Fits w (F₂ + HNFAug.alloc B.length n (projHt n B.length W.length H)) :=
    hfits _ (by unfold frontAllocP; omega)
  wram_call (HNFAug.exec hw (x₃.comap (gA C)) hPb c₁ c₂ c₃ c₄ c₅ c₆ hfA)
    renamed hinjA with y₃ ⟨⟨hres₃, htab₃, hF₃₁, hF₃₂, hm₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (gA C HNFAug.frontier) = F := ⟨_, rfl⟩
  rw [hF₃] at htab₃ hF₃₁ hF₃₂
  have hfr₃ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => sA j q hq
  have k₃ : y₃.regs (pg C) = pG ∧ y₃.regs (pb C) = pB ∧ y₃.regs (pw C) = pW ∧
      y₃.regs (beta C) = radix w ∧ y₃.regs (half C) = w / 2 ∧ y₃.regs (pl C) = f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₃ _ (le_refl _)]; subst hx₃; wram_simp [k₂pg]
    · rw [hfr₃ _ (by simp [pb])]; subst hx₃; wram_simp [k₂pb]
    · rw [hfr₃ _ (by simp [pw])]; subst hx₃; wram_simp [k₂pw]
    · rw [hfr₃ _ (by simp [beta])]; subst hx₃; wram_simp [k₂beta]
    · rw [hfr₃ _ (by simp [half])]; subst hx₃; wram_simp [k₂half]
    · rw [hfr₃ _ (by simp [pl])]; subst hx₃; wram_simp [k₂pl]
  obtain ⟨k₃pg, k₃pb, k₃pw, k₃beta, k₃half, k₃pl⟩ := k₃
  have hmx₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
  -- the normal form
  wram_exec [hres₃, hF₃, k₃beta, k₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (gW C (HNFW.beta C)) = radix w := by subst hx₄; wram_simp [k₃beta]
  have d₂ : x₄.regs (gW C (HNFW.half C)) = w / 2 := by subst hx₄; wram_simp [k₃half]
  have d₃ : x₄.regs (gW C (HNFW.frontier C)) = F₃ := by subst hx₄; wram_simp [hF₃]
  have d₄ : IntMatTableAt w x₄.mem (x₄.regs (gW C (HNFW.pa C)))
      (augmentId (sectionRows G B W)) F₃ := by
    have e : x₄.regs (gW C (HNFW.pa C)) = F₂ + 5 := by subst hx₄; wram_simp [hres₃]
    rw [em₄, e]; exact htab₃
  have hfW : Fits w (F₃ + HNFW.alloc C (augmentId (sectionRows G B W))) :=
    hfits _ (by unfold frontAllocP at *; omega)
  wram_call (HNFW.exec C hw (x₄.comap (gW C)) d₁ d₂ d₃ d₄ hfW)
    renamed hinjW with y₄ ⟨⟨hhnf₄, hF₄₁, hF₄₂, hm₄, -, -, -⟩, hout₄⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y₄.regs (gW C (HNFW.res C)) = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (gW C (HNFW.frontier C)) = F := ⟨_, rfl⟩
  rw [hPH, hF₄] at hhnf₄
  rw [hF₄] at hF₄₁ hF₄₂
  have hfr₄ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => sW j q hq
  have k₄ : y₄.regs (pg C) = pG ∧ y₄.regs (pb C) = pB ∧ y₄.regs (pw C) = pW ∧
      y₄.regs (beta C) = radix w ∧ y₄.regs (half C) = w / 2 ∧ y₄.regs (pl C) = f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₄ _ (le_refl _)]; subst hx₄; wram_simp [k₃pg]
    · rw [hfr₄ _ (by simp [pb])]; subst hx₄; wram_simp [k₃pb]
    · rw [hfr₄ _ (by simp [pw])]; subst hx₄; wram_simp [k₃pw]
    · rw [hfr₄ _ (by simp [beta])]; subst hx₄; wram_simp [k₃beta]
    · rw [hfr₄ _ (by simp [half])]; subst hx₄; wram_simp [k₃half]
    · rw [hfr₄ _ (by simp [pl])]; subst hx₄; wram_simp [k₃pl]
  obtain ⟨k₄pg, k₄pb, k₄pw, k₄beta, k₄half, k₄pl⟩ := k₄
  have hmx₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hm₄ a ha, em₄]
  have hn₄ : y₄.mem (f + 1) = n := by
    rw [hmx₄ _ (by omega), hmx₃ _ (by omega), hmx₂ _ (by omega)]; exact hl₁n
  have hf1 : Fits w (f + 1) := hfits _ (by unfold frontAllocP KerOut.alloc; omega)
  have h1 : Fits w 1 := hfits _ (by unfold frontAllocP KerOut.alloc; omega)
  -- the kernel rows
  wram_exec [hPH, hF₄, k₄pl, hn₄]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₁ : x₅.regs (gK C KerOut.frontier) = F₄ := by subst hx₅; wram_simp [hF₄]
  have g₂ : IntMatTableAt w x₅.mem (x₅.regs (gK C KerOut.ph))
      ((SquareHNFOracle.toHNFOracle O).run (augmentId (sectionRows G B W))) F₄ := by
    have e : x₅.regs (gK C KerOut.ph) = PH := by subst hx₅; wram_simp [hPH]
    rw [em₅, e]; exact hhnf₄
  have g₃ : x₅.regs (gK C KerOut.nn) = n := by subst hx₅; wram_simp [k₄pl, hn₄]
  have hfK : Fits w (F₄ + KerOut.alloc B.length) := hfits _ (by unfold frontAllocP at *; omega)
  wram_call (KerOut.exec hw (x₅.comap (gK C)) g₁ g₂ g₃ hfK)
    renamed hinjK with y₅ ⟨⟨hres₅, htab₅, hF₅₁, hF₅₂, hm₅, -, -⟩, hout₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs (gK C KerOut.frontier) = F := ⟨_, rfl⟩
  rw [hF₅] at htab₅ hF₅₁ hF₅₂
  have hfr₅ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q fun j => sK j q hq
  have k₅ : y₅.regs (pg C) = pG ∧ y₅.regs (pb C) = pB ∧ y₅.regs (pw C) = pW ∧
      y₅.regs (beta C) = radix w ∧ y₅.regs (half C) = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₅ _ (le_refl _)]; subst hx₅; wram_simp [k₄pg]
    · rw [hfr₅ _ (by simp [pb])]; subst hx₅; wram_simp [k₄pb]
    · rw [hfr₅ _ (by simp [pw])]; subst hx₅; wram_simp [k₄pw]
    · rw [hfr₅ _ (by simp [beta])]; subst hx₅; wram_simp [k₄beta]
    · rw [hfr₅ _ (by simp [half])]; subst hx₅; wram_simp [k₄half]
  obtain ⟨k₅pg, k₅pb, k₅pw, k₅beta, k₅half⟩ := k₅
  have hmx₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a ha => by rw [hm₅ a ha, em₅]
  wram_exec [hres₅, hF₅]
  refine ⟨by unfold frontPoly; omega, ?_, by wram_simp; omega,
    by wram_simp; unfold frontAllocP at *; omega, fun a ha => ?_, by wram_simp [k₅beta],
    by wram_simp [k₅half], by wram_simp [k₅pg], by wram_simp [k₅pb], by wram_simp [k₅pw]⟩
  · wram_simp
    exact htab₅
  · wram_simp
    rw [hmx₅ a (by omega), hmx₄ a (by omega), hmx₃ a (by omega), hmx₂ a (by omega), hmx₁ a ha]

/-- **The section basis from a coefficient matrix on the word RAM**: for a list `B` at `pb` and the
table of an integer matrix `M` at `pk`, `back` leaves in `res` the address of the list
`spanBasis ((List.ofFn M).map (intCombo B))`. -/
theorem back_exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 200)) {n R f β : ℕ}
    {B : List (Vec n)} {M : Fin R → Fin B.length → ℤ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hpb : VecListAt w x.mem (x.regs (pb C)) B.get f)
    (hpk : IntMatTableAt w x.mem (x.regs (pk C)) (Matrix.of M) f)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ β)
    (hMb : ∀ i j, ratBits (M i j : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w (M i j : ℚ) ≤ β)
    (hfit : Fits w (f + (ComboW.alloc R B.length n β β +
      SpanBasisW.alloc C ((List.ofFn M).map (intCombo B))))) :
    ∃ y, ExecWithin w (back C) x y (ComboW.time R B.length n β β +
        SpanBasisW.time C ((List.ofFn M).map (intCombo B)) + 13) ∧
      VecListAt w y.mem (y.regs (res C))
        (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle
          ((List.ofFn M).map (intCombo B))).get (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧
      y.regs (frontier C) ≤ f + (ComboW.alloc R B.length n β β +
        SpanBasisW.alloc C ((List.ofFn M).map (intCombo B))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pb C) = x.regs (pb C) ∧
      y.regs (pw C) = x.regs (pw C) := by
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  obtain ⟨pK, hpK⟩ : ∃ p, x.regs (pk C) = p := ⟨_, rfl⟩
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨pW, hpW⟩ : ∃ p, x.regs (pw C) = p := ⟨_, rfl⟩
  rw [hpB] at hpb ⊢
  rw [hpK] at hpk
  rw [hpG, hpW]
  have hinjC : (gC C).Injective := Fin.castLE_injective _
  have hinjS : (gS C).Injective := Fin.castLE_injective _
  have sC : ∀ (i : Fin (128)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gC C i ≠ q :=
    fun i q hq h => by
      have : ((gC C i : Fin (C.r + 200)) : ℕ) < 128 := i.2
      rw [h] at this; omega
  have sS : ∀ (i : Fin (C.r + 170)) (q : Fin (C.r + 200)), C.r + 170 ≤ (q : ℕ) → gS C i ≠ q :=
    fun i q hq h => by
      have : ((gS C i : Fin (C.r + 200)) : ℕ) < C.r + 170 := i.2
      rw [h] at this; omega
  have sCpg := fun i => sC i (pg C) (le_refl _)
  have sCpb := fun i => sC i (pb C) (by simp [pb])
  have sCpw := fun i => sC i (pw C) (by simp [pw])
  have sCbeta := fun i => sC i (beta C) (by simp [beta])
  have sChalf := fun i => sC i (half C) (by simp [half])
  have sCfrontier := fun i => sC i (frontier C) (by simp [frontier])
  have sCres := fun i => sC i (res C) (by simp [res])
  have sCpl := fun i => sC i (pl C) (by simp [pl])
  have sCpd := fun i => sC i (pd C) (by simp [pd])
  have sCpt := fun i => sC i (pt C) (by simp [pt])
  have sCph := fun i => sC i (ph C) (by simp [ph])
  have sCpk := fun i => sC i (pk C) (by simp [pk])
  have sCpc := fun i => sC i (pc C) (by simp [pc])
  have sCnn := fun i => sC i (nn C) (by simp [nn])
  have sCone := fun i => sC i (one C) (by simp [one])
  have sCtmp := fun i => sC i (tmp C) (by simp [tmp])
  have sSpg := fun i => sS i (pg C) (le_refl _)
  have sSpb := fun i => sS i (pb C) (by simp [pb])
  have sSpw := fun i => sS i (pw C) (by simp [pw])
  have sSbeta := fun i => sS i (beta C) (by simp [beta])
  have sShalf := fun i => sS i (half C) (by simp [half])
  have sSfrontier := fun i => sS i (frontier C) (by simp [frontier])
  have sSres := fun i => sS i (res C) (by simp [res])
  have sSpl := fun i => sS i (pl C) (by simp [pl])
  have sSpd := fun i => sS i (pd C) (by simp [pd])
  have sSpt := fun i => sS i (pt C) (by simp [pt])
  have sSph := fun i => sS i (ph C) (by simp [ph])
  have sSpk := fun i => sS i (pk C) (by simp [pk])
  have sSpc := fun i => sS i (pc C) (by simp [pc])
  have sSnn := fun i => sS i (nn C) (by simp [nn])
  have sSone := fun i => sS i (one C) (by simp [one])
  have sStmp := fun i => sS i (tmp C) (by simp [tmp])
  have hfits : ∀ v, v ≤ f + (ComboW.alloc R B.length n β β +
      SpanBasisW.alloc C ((List.ofFn M).map (intCombo B))) → Fits w v :=
    fun v hv => hfit.of_le hv
  unfold back
  -- the combinations
  wram_exec [hpB, hpK, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gC C ComboW.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gC C ComboW.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gC C ComboW.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₄ : VecListAt w x₁.mem (x₁.regs (gC C ComboW.pb)) B.get f := by
    have e : x₁.regs (gC C ComboW.pb) = pB := by subst hx₁; wram_simp [hpB]
    rw [em₁, e]; exact hpb
  have a₅ : IntMatTableAt w x₁.mem (x₁.regs (gC C ComboW.pu)) (Matrix.of M) f := by
    have e : x₁.regs (gC C ComboW.pu) = pK := by subst hx₁; wram_simp [hpK]
    rw [em₁, e]; exact hpk
  have hfC : Fits w (f + ComboW.alloc R B.length n β β) := hfits _ (by omega)
  wram_call (ComboW.exec hw (x₁.comap (gC C)) a₁ a₂ a₃ a₄ a₅ hBb hBd hMb hMd hfC)
    renamed hinjC with y₁ ⟨⟨hres₁, hlist₁, hF₁, hm₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁'⟩ : ∃ F, y₁.regs (gC C ComboW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁'] at hlist₁ hF₁
  have hfr₁ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sC j q hq
  have k₁ : y₁.regs (pg C) = pG ∧ y₁.regs (pb C) = pB ∧ y₁.regs (pw C) = pW ∧
      y₁.regs (beta C) = radix w ∧ y₁.regs (half C) = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₁ _ (le_refl _)]; subst hx₁; wram_simp [hpG]
    · rw [hfr₁ _ (by simp [pb])]; subst hx₁; wram_simp [hpB]
    · rw [hfr₁ _ (by simp [pw])]; subst hx₁; wram_simp [hpW]
    · rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
    · rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  obtain ⟨k₁pg, k₁pb, k₁pw, k₁beta, k₁half⟩ := k₁
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  have hFf : f ≤ F₁ := by have := hlist₁.1; omega
  -- the integral basis
  wram_exec [hres₁, hF₁', k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gS C (SpanBasisW.beta C)) = radix w := by subst hx₂; wram_simp [k₁beta]
  have b₂ : x₂.regs (gS C (SpanBasisW.half C)) = w / 2 := by subst hx₂; wram_simp [k₁half]
  have b₃ : x₂.regs (gS C (SpanBasisW.frontier C)) = F₁ := by subst hx₂; wram_simp [hF₁']
  have b₄ : VecListAt w x₂.mem (x₂.regs (gS C (SpanBasisW.pv C)))
      ((List.ofFn M).map (intCombo B)).get F₁ := by
    have e : x₂.regs (gS C (SpanBasisW.pv C)) = f := by subst hx₂; wram_simp [hres₁]
    rw [em₂, e]; exact vecListAt_map_intCombo hlist₁
  have hfS : Fits w (F₁ + SpanBasisW.alloc C ((List.ofFn M).map (intCombo B))) :=
    hfits _ (by omega)
  wram_call (SpanBasisW.exec C hw (x₂.comap (gS C)) b₁ b₂ b₃ b₄ hfS)
    renamed hinjS with y₂ ⟨⟨hbas₂, -, -, hF₂₁, hF₂₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₂.regs (gS C (SpanBasisW.res C)) = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gS C (SpanBasisW.frontier C)) = F := ⟨_, rfl⟩
  rw [hPR, hF₂] at hbas₂
  rw [hF₂] at hF₂₁ hF₂₂
  have hfr₂ : ∀ q : Fin (C.r + 200), C.r + 170 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sS j q hq
  have k₂ : y₂.regs (pg C) = pG ∧ y₂.regs (pb C) = pB ∧ y₂.regs (pw C) = pW ∧
      y₂.regs (beta C) = radix w ∧ y₂.regs (half C) = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr₂ _ (le_refl _)]; subst hx₂; wram_simp [k₁pg]
    · rw [hfr₂ _ (by simp [pb])]; subst hx₂; wram_simp [k₁pb]
    · rw [hfr₂ _ (by simp [pw])]; subst hx₂; wram_simp [k₁pw]
    · rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
    · rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
  obtain ⟨k₂pg, k₂pb, k₂pw, k₂beta, k₂half⟩ := k₂
  have hmx₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  wram_exec [hPR, hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [k₂beta], by wram_simp [k₂half], by wram_simp [k₂pg], by wram_simp [k₂pb],
    by wram_simp [k₂pw]⟩
  · wram_simp
    exact hbas₂
  · wram_simp
    rw [hmx₂ a (by omega), hmx₁ a ha]

/-- **A basis of the section `ℤB ∩ ⟨W⟩` on the word RAM.** For the cited program `C` of [KB79]
(`SquareHNFCode O`), a Gram matrix `G` at `pg` (`MatAt`), lists `B`, `W` of vectors of length `n`
at `pb`, `pw` (`VecListAt`), all below the frontier `f` with entries of height at most `H`, the
radix in `beta`, `w / 2` in `half`, and the largest address `f + alloc C G B W H` fitting a word,
the program leaves in `res` the address of the list
`sectionBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G B W`, within `time C G B W H`
instructions. Memory below `f` and the registers `beta`, `half`, `pg`, `pb`, `pw` are
unchanged. -/
theorem exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 200)) {n f H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpb : VecListAt w x.mem (x.regs (pb C)) B.get f)
    (hpw : VecListAt w x.mem (x.regs (pw C)) W.get f)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (hfit : Fits w (f + alloc C G B W H)) :
    ∃ y, ExecWithin w (program C) x y (time C G B W H) ∧
      VecListAt w y.mem (y.regs (res C))
        (sectionBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G B W).get
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C G B W H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pb C) = x.regs (pb C) ∧
      y.regs (pw C) = x.regs (pw C) := by
  have hker : intKernel (SquareHNFOracle.toHNFOracle O).toHermiteOracle (sectionRows G B W) =
      List.ofFn (kerMat ((SquareHNFOracle.toHNFOracle O).run (augmentId (sectionRows G B W)))) :=
    intKernel_toHermiteOracle _ _
  obtain ⟨hLlen, hLsz⟩ := combo_sizes (SquareHNFOracle.toHNFOracle O) hG hB hW
  rw [hker] at hLlen hLsz
  have hLsz' : SpanBasisW.ratVecListSize ((List.ofFn (kerMat ((SquareHNFOracle.toHNFOracle O).run
      (augmentId (sectionRows G B W))))).map (intCombo B)) ≤ comboSize n B.length W.length H :=
    hLsz
  have hST := spanTime_le C hLlen hLsz'
  have hSA := spanAlloc_le C hLlen hLsz'
  -- the sizes of the entries
  have hMh : ∀ i j, ht ((kerMat ((SquareHNFOracle.toHNFOracle O).run
      (augmentId (sectionRows G B W))) i j : ℤ) : ℚ) ≤ kerHt n B.length W.length H :=
    fun i j => ht_kernel_le _ hG hB hW (by rw [hker]; exact List.mem_ofFn.2 ⟨i, rfl⟩) j
  have hMb : ∀ i j, ratBits ((kerMat ((SquareHNFOracle.toHNFOracle O).run
      (augmentId (sectionRows G B W))) i j : ℤ) : ℚ) ≤ comboBits n B.length W.length H :=
    fun i j => (bits_of_ht hw (hMh i j)).1.trans (by unfold comboBits; omega)
  have hMd : ∀ i j, ratDigits w ((kerMat ((SquareHNFOracle.toHNFOracle O).run
      (augmentId (sectionRows G B W))) i j : ℤ) : ℚ) ≤ comboBits n B.length W.length H :=
    fun i j => (bits_of_ht hw (hMh i j)).2.trans (by unfold comboBits; omega)
  have hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ comboBits n B.length W.length H := fun v hv i =>
    (bits_of_ht hw (hB v hv i)).1.trans (by unfold comboBits; omega)
  have hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ comboBits n B.length W.length H := fun v hv i =>
    (bits_of_ht hw (hB v hv i)).2.trans (by unfold comboBits; omega)
  have hR : B.length - HNFOut.outRank ((SquareHNFOracle.toHNFOracle O).run
      (augmentId (sectionRows G B W))) ≤ B.length := Nat.sub_le _ _
  have hCT := comboTime_mono (k := B.length) (n := n) (β := comboBits n B.length W.length H)
    (ℓ := comboBits n B.length W.length H) hR
  have hCA := comboAlloc_mono (k := B.length) (n := n) (β := comboBits n B.length W.length H)
    (ℓ := comboBits n B.length W.length H) hR
  obtain ⟨cb₁, hcb₁⟩ : ∃ c, HNFW.callBound C (augmentId (sectionRows G B W)) = c := ⟨_, rfl⟩
  obtain ⟨cb₂, hcb₂⟩ : ∃ c, HNFW.callBound C (augmentId (intRows ((List.ofFn
      (kerMat ((SquareHNFOracle.toHNFOracle O).run (augmentId (sectionRows G B W))))).map
        (intCombo B)))) = c := ⟨_, rfl⟩
  rw [hcb₂] at hST hSA
  have hal : alloc C G B W H = cb₁ + cb₂ + polyAlloc n B.length W.length H := by
    rw [alloc, hker, hcb₁, hcb₂]
  have hti : time C G B W H = cb₁ + cb₂ + polyTime n B.length W.length H := by
    rw [time, hker, hcb₁, hcb₂]
  have hfA : frontAlloc C G B W H = cb₁ + frontAllocP n B.length W.length H := by
    rw [frontAlloc, hcb₁]
  have hfT : frontTime C G B W H = cb₁ + frontPoly n B.length W.length H := by
    rw [frontTime, hcb₁]
  rw [hal] at hfit ⊢
  rw [hti]
  -- the integral kernel
  obtain ⟨y₁, hy₁, htab₁, hF₁₀, hF₁₁, hm₁, k₁beta, k₁half, k₁pg, k₁pb, k₁pw⟩ :=
    front_exec C hw x hbeta hhalf hf hpg hpb hpw hG hB hW
      (hfit.of_le (by rw [hfA]; unfold polyAlloc; omega))
  rw [hfA] at hF₁₁
  -- the section basis from the kernel
  have hpb₁ : VecListAt w y₁.mem (y₁.regs (pb C)) B.get (y₁.regs (frontier C)) := by
    rw [k₁pb]; exact Proj.vecListAt_mono (hpb.mono_mem hm₁) hF₁₀
  obtain ⟨y₂, hy₂, hbas₂, hF₂₀, hF₂₁, hm₂, k₂beta, k₂half, k₂pg, k₂pb, k₂pw⟩ :=
    back_exec C hw y₁ k₁beta k₁half rfl hpb₁ htab₁ hBb hBd hMb hMd
      (hfit.of_le (by unfold polyAlloc at *; omega))
  refine ⟨y₂, (hy₁.seq hy₂).mono ?_, ?_, by omega, by unfold polyAlloc at *; omega,
    fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], k₂beta, k₂half, by rw [k₂pg, k₁pg],
    by rw [k₂pb, k₁pb], by rw [k₂pw, k₁pw]⟩
  · rw [hfT]; unfold polyTime; omega
  · rw [sectionBasis, hker]
    exact hbas₂

/-- `SectionBasisW.exec` on renamed registers. -/
theorem exec_rename (C : SquareHNFCode O) {r w : ℕ} (g : Fin (C.r + 200) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {n f H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hbeta : x.regs (g (beta C)) = radix w)
    (hhalf : x.regs (g (half C)) = w / 2) (hf : x.regs (g (frontier C)) = f)
    (hpg : MatAt w x.mem (x.regs (g (pg C))) G f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) B.get f)
    (hpw : VecListAt w x.mem (x.regs (g (pw C))) W.get f)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) (hfit : Fits w (f + alloc C G B W H)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C G B W H) ∧
      VecListAt w y.mem (y.regs (g (res C)))
        (sectionBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle G B W).get
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C G B W H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pb C)) = x.regs (g (pb C)) ∧ y.regs (g (pw C)) = x.regs (g (pw C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec C hw (x.comap g) hbeta hhalf hf hpg hpb hpw hG hB hW hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- **The instruction bound at the input heights**: the cited bounds at the size bounds
`augSize k n (projHt n k r H)` (via `intMatSize [sectionRows | I]`) and
`augSize k n (comboSize n k r H)` plus the polynomial part. -/
theorem time_le (C : SquareHNFCode O) {n H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    time C G B W H ≤
      citedPolyBound C.c (SpanBasisW.augSize B.length n (projHt n B.length W.length H)) +
        citedPolyBound C.c (SpanBasisW.augSize B.length n (comboSize n B.length W.length H)) +
        polyTime n B.length W.length H := by
  have hPb : ∀ a c, (projAwayF G W (B.get a) c).num.natAbs ≤ 2 ^ projHt n B.length W.length H ∧
      (projAwayF G W (B.get a) c).den ≤ 2 ^ projHt n B.length W.length H :=
    fun a c => num_den_le_of_ht_le (ht_projAwayF_get_le hG hB hW a c)
  have h₁ := (HNFW.callBound_le C (augmentId (sectionRows G B W))).trans
    (HNFW.citedPolyBound_mono C.c (intMatSize_augmentId_famRows_le hPb))
  obtain ⟨hLlen, hLsz⟩ := combo_sizes (SquareHNFOracle.toHNFOracle O) hG hB hW
  have h₂ := callBound_intRows_le C hLlen hLsz
  unfold time
  unfold comboSize
  omega

/-- **The allocation at the input heights**. -/
theorem alloc_le (C : SquareHNFCode O) {n H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    alloc C G B W H ≤
      citedPolyBound C.c (SpanBasisW.augSize B.length n (projHt n B.length W.length H)) +
        citedPolyBound C.c (SpanBasisW.augSize B.length n (comboSize n B.length W.length H)) +
        polyAlloc n B.length W.length H := by
  have hPb : ∀ a c, (projAwayF G W (B.get a) c).num.natAbs ≤ 2 ^ projHt n B.length W.length H ∧
      (projAwayF G W (B.get a) c).den ≤ 2 ^ projHt n B.length W.length H :=
    fun a c => num_den_le_of_ht_le (ht_projAwayF_get_le hG hB hW a c)
  have h₁ := (HNFW.callBound_le C (augmentId (sectionRows G B W))).trans
    (HNFW.citedPolyBound_mono C.c (intMatSize_augmentId_famRows_le hPb))
  obtain ⟨hLlen, hLsz⟩ := combo_sizes (SquareHNFOracle.toHNFOracle O) hG hB hW
  have h₂ := callBound_intRows_le C hLlen hLsz
  unfold alloc
  unfold comboSize
  omega

end SectionBasisW

end SingleExponentialLIP.WordRAM
