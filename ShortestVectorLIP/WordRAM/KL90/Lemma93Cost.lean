import ShortestVectorLIP.WordRAM.KL90.Lemma93W2
import ShortestVectorLIP.WordRAM.KL90.P6CodeW
import ShortestVectorLIP.WordRAM.KL90.ActCostW

/-!
# [KL90] stage W3 on the word RAM: the cited bound of Lemma 9.3′ and the P6(i) code

The bound of the Lemma-9.3′ code `lemma93CodeOf C` (`Lemma93W2.lean`; the monotone envelope of
`time + alloc` of `Lemma93W`) is an explicit composition of the costs of the action on a minimal
block system (`PrimActW`, whose generic `PolyB` lemmas are in `ActCostW.lean`), Lemma 9.2
(`Lemma92W`), the brute force (`BruteW`, an orbit enumeration of the elements) and the group tools.
This file puts these costs in the growth class `PolyB` of `Cost/PolyB.lean` and states the cited
bound of `lemma93CodeOf C`, whose constant is read off the proof by `extract_witness`
(`Tools/ExtractWitness.lean`). With it, the P6(i) code of `P6CodeW.lean` becomes one fixed instance,
computable like its constant. No result of the paper is proved here.

## Main results

* `PolyB` lemmas for `Lemma92W`, `BruteW`, `MovedPtW`, the branch of Lemma 9.2 (`bigTime`,
  `bigAlloc`, a supremum over at most `n` blocks) and `Lemma93W`;
* **`exists_lemma93CodeOf_le`**: `∃ c, 2 ≤ c ∧ ∀ n s, (lemma93CodeOf C).time n s ≤
  citedPolyBound c (n + s)`; the constant `lemma93Const C` read off this proof
  (`lemma93Const_spec`) with `two_le_lemma93Const` and
  **`lemma93CodeOf_le`** (the hypothesis `hL` of `exists_radTime_le` and of `p6Code`);
* `exists_radTime_lemma93_le`: the cited bound of the radical-chain code over `lemma93CodeOf C`,
  with its constant `radTimeLemma93Const C` and `radTimeLemma93Const_spec`;
* **`p6CodeOf C : QuotientCentralizerCode (kl90CentralizerOracle O)`** (`p6Code` of `P6CodeW.lean`
  at `L = lemma93CodeOf C`) and `p6CodeOf_code` (rfl).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### `PrimActW`, `Lemma92W`, `BruteW` -/

section Parts

variable {α : Type*} {sz : SizeFun α} {O : MembershipOracle} (C : MembershipCode O)

/-- `Lemma92W.time` is `PolyB`. -/
theorem l93c_lemma92_time_polyB {m s b k : α → ℕ} (hm : PolyB sz m) (hs : PolyB sz s)
    (hb : PolyB sz b) (hk : PolyB sz k) :
    PolyB sz (fun x => Lemma92W.time C (m x) (s x) (b x) (k x)) := by
  have hmm : PolyB sz (fun x => m x * m x) := PolyB.mul hm hm
  have hCe : PolyB sz fun x => (pairEqCode C).time (m x) (s x) 0 :=
    StabEqW.time_polyB C 2 hm hs
  have h1 := PrimActW.time_polyB finPairActCode (pairEqCode C) hm hs hmm hmm hmm
    (PolyB.const 16) hCe
  have h2 := KernelGensW.time_polyB C hm hb hs
  have h3 := TrivBW.time_polyB hm hk
  have h4 := SubBW.time_polyB C hm hs hk
  unfold Lemma92W.time
  fun_prop

/-- `Lemma92W.alloc` is `PolyB`. -/
theorem l93c_lemma92_alloc_polyB {m s b k : α → ℕ} (hm : PolyB sz m) (hs : PolyB sz s)
    (hb : PolyB sz b) (hk : PolyB sz k) :
    PolyB sz (fun x => Lemma92W.alloc C (m x) (s x) (b x) (k x)) := by
  have hmm : PolyB sz (fun x => m x * m x) := PolyB.mul hm hm
  have hCe : PolyB sz fun x => (pairEqCode C).time (m x) (s x) 0 :=
    StabEqW.time_polyB C 2 hm hs
  have h1 := PrimActW.alloc_polyB finPairActCode (pairEqCode C) hm hs hmm hmm hmm
    (PolyB.const 16) hCe
  have h2 := KernelGensW.alloc_polyB C hm hb hs
  unfold Lemma92W.alloc
  fun_prop

/-- `BruteW.time` is `PolyB`. -/
theorem l93c_brute_time_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun x => BruteW.time C (n x) (s x)) := by
  have hnn : PolyB sz (fun x => n x * n x) := PolyB.mul hn hn
  have hCa : PolyB sz fun x => elemActCode.time (n x) 0 := by
    show PolyB sz fun x => PermMul.time (n x); fun_prop
  have hCe : PolyB sz fun x => permEqCode.time (n x) 0 (0 + 0) := by
    show PolyB sz fun x => PermEq.time (n x); unfold PermEq.time; fun_prop
  have h1 : PolyB sz fun x => OrbitPtsW.time elemActCode permEqCode (n x) (s x) 0 0 (n x * n x) :=
    OrbitPtsW.time_polyB (cs := fun _ => 0) (s := fun _ => 0) elemActCode permEqCode hn hs hnn
      hCa hCe
  have h2 : PolyB sz (fun x => BruteW.bodyTime C (n x) (s x)) := by
    unfold BruteW.bodyTime; fun_prop
  unfold BruteW.time
  fun_prop

/-- `BruteW.alloc` is `PolyB`. -/
theorem l93c_brute_alloc_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun x => BruteW.alloc C (n x) (s x)) := by
  have hnn : PolyB sz (fun x => n x * n x) := PolyB.mul hn hn
  have hCa : PolyB sz fun x => elemActCode.time (n x) 0 := by
    show PolyB sz fun x => PermMul.time (n x); fun_prop
  have hCe : PolyB sz fun x => permEqCode.time (n x) 0 (0 + 0) := by
    show PolyB sz fun x => PermEq.time (n x); unfold PermEq.time; fun_prop
  have h1 : PolyB sz fun x => OrbitPtsW.alloc elemActCode permEqCode (n x) 0 0 (n x * n x) :=
    OrbitPtsW.alloc_polyB (cs := fun _ => 0) (s := fun _ => 0) elemActCode permEqCode hn hnn
      hCa hCe
  have h2 : PolyB sz (fun x => BruteW.bodyAlloc C (n x) (s x)) := by
    unfold BruteW.bodyAlloc; fun_prop
  unfold BruteW.alloc
  fun_prop

/-- `MovedPtW.time` is `PolyB`. -/
theorem l93c_movedPt_time_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun x => MovedPtW.time (n x) (s x)) := by
  unfold MovedPtW.time; fun_prop

end Parts

/-! ### The branch of Lemma 9.2 -/

section Big

variable {O : MembershipOracle} (C : MembershipCode O)

/-- The bound of the branch of Lemma 9.2 at `b` blocks, as a function of `(n, b, s)`. -/
theorem l93c_big_term_polyB : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p =>
    (Lemma92W.time C p.2.1 p.2.2 (p.2.1 * p.2.1)
      ((p.2.1 + p.2.1 * p.2.1) * (p.2.1 + p.2.1 * p.2.1)) +
      PreimageGensW.time C p.1 p.2.1 p.2.2 p.2.2
        ((p.2.1 + p.2.1 * p.2.1) * (p.2.1 + p.2.1 * p.2.1))) +
    (Lemma92W.alloc C p.2.1 p.2.2 (p.2.1 * p.2.1)
      ((p.2.1 + p.2.1 * p.2.1) * (p.2.1 + p.2.1 * p.2.1)) +
      PreimageGensW.alloc C p.1 p.2.1 p.2.2 p.2.2
        ((p.2.1 + p.2.1 * p.2.1) * (p.2.1 + p.2.1 * p.2.1)))) := by
  have h1 := kl90_triple_fst_polyB
  have h2 := kl90_triple_snd_polyB
  have h3 := kl90_triple_thd_polyB
  have hbb : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.2.1 * p.2.1) :=
    PolyB.mul h2 h2
  have hk : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => (p.2.1 + p.2.1 * p.2.1) * (p.2.1 + p.2.1 * p.2.1)) := by fun_prop
  exact PolyB.add (PolyB.add (l93c_lemma92_time_polyB C h2 h3 hbb hk)
    (PreimageGensW.time_polyB C h1 h2 h3 h3 hk))
    (PolyB.add (l93c_lemma92_alloc_polyB C h2 h3 hbb hk)
    (PreimageGensW.alloc_polyB C h1 h2 h3 h3 hk))

/-- `bigTime + bigAlloc` within a polynomial in `n + s`. -/
theorem l93c_exists_big_le : ∃ A e, ∀ n s,
    Lemma93W.bigTime C n s + Lemma93W.bigAlloc C n s ≤ A * (n + n + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ := l93c_big_term_polyB C
  refine ⟨A + A, e, fun n s => ?_⟩
  have hb : ∀ b ∈ Finset.range (n + 1),
      (Lemma92W.time C b s (b * b) ((b + b * b) * (b + b * b)) +
        PreimageGensW.time C n b s s ((b + b * b) * (b + b * b))) +
      (Lemma92W.alloc C b s (b * b) ((b + b * b) * (b + b * b)) +
        PreimageGensW.alloc C n b s s ((b + b * b) * (b + b * b))) ≤ A * (n + n + s + 1) ^ e := by
    intro b hb
    have hb' := Finset.mem_range.1 hb
    refine (h (n, b, s)).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left ?_ e))
    show n + b + s + 1 ≤ n + n + s + 1
    omega
  have hT : Lemma93W.bigTime C n s ≤ A * (n + n + s + 1) ^ e := by
    unfold Lemma93W.bigTime
    exact Finset.sup_le fun b hb' => le_trans (Nat.le_add_right _ _) (hb b hb')
  have hA : Lemma93W.bigAlloc C n s ≤ A * (n + n + s + 1) ^ e := by
    unfold Lemma93W.bigAlloc
    exact Finset.sup_le fun b hb' => le_trans (Nat.le_add_left _ _) (hb b hb')
  rw [Nat.add_mul]
  omega

/-- `bigTime + bigAlloc` is `PolyB` in `(n, s)`. -/
theorem l93c_big_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
    (fun p => Lemma93W.bigTime C p.1 p.2 + Lemma93W.bigAlloc C p.1 p.2) := by
  obtain ⟨A, e, h⟩ := l93c_exists_big_le C
  have h1 := kl90_pair_fst_polyB
  have h2 := kl90_pair_snd_polyB
  have hP : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => A * (p.1 + p.1 + p.2 + 1) ^ e) := by
    fun_prop
  exact hP.mono fun p => h p.1 p.2

end Big

/-! ### Lemma 9.3′ -/

section Main

variable {O : MembershipOracle} (C : MembershipCode O)

/-- `Lemma93W.time` without the branch of Lemma 9.2 is `PolyB` in `(n, s)`. -/
theorem l93c_time_rest_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p =>
    MovedPtW.time p.1 p.2 + PrimActW.time finActCode finEqCode p.1 p.2 0 p.1 p.1 p.1 +
      KernelGensW.time C p.1 p.1 p.2 + TrivBW.time p.1 ((p.1 + p.1) * (p.1 + p.1)) +
      SubBW.time C p.1 p.2 ((p.1 + p.1) * (p.1 + p.1)) + OrderW.time C p.1 p.2 +
      BruteW.time C p.1 p.2) := by
  have h1 := kl90_pair_fst_polyB
  have h2 := kl90_pair_snd_polyB
  have a1 := l93c_movedPt_time_polyB h1 h2
  have a2 : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p =>
      PrimActW.time finActCode finEqCode p.1 p.2 0 p.1 p.1 p.1) :=
    PrimActW.time_polyB (cs := fun _ => 0) finActCode finEqCode h1 h2 h1 h1 h1 (PolyB.const 10)
      (PolyB.const 5)
  have a3 := KernelGensW.time_polyB C h1 h1 h2
  have a7 := l93c_brute_time_polyB C h1 h2
  fun_prop

/-- `Lemma93W.alloc` without the branch of Lemma 9.2 is `PolyB` in `(n, s)`. -/
theorem l93c_alloc_rest_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p =>
    1 + p.1 * p.2 + PrimActW.alloc finActCode finEqCode p.1 p.2 0 p.1 p.1 p.1 +
      KernelGensW.alloc C p.1 p.1 p.2 + (p.1 + p.1) * (p.1 + p.1) * p.1 +
      citedPolyBound C.c (p.1 + (p.1 + p.1) * (p.1 + p.1)) + OrderW.alloc C p.1 p.2 +
      BruteW.alloc C p.1 p.2 + 4 * (p.1 * p.1) * (p.1 * p.1)) := by
  have h1 := kl90_pair_fst_polyB
  have h2 := kl90_pair_snd_polyB
  have a2 : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p =>
      PrimActW.alloc finActCode finEqCode p.1 p.2 0 p.1 p.1 p.1) :=
    PrimActW.alloc_polyB (cs := fun _ => 0) finActCode finEqCode h1 h2 h1 h1 h1 (PolyB.const 10)
      (PolyB.const 5)
  have a3 := KernelGensW.alloc_polyB C h1 h1 h2
  have a7 := l93c_brute_alloc_polyB C h1 h2
  fun_prop

/-- `time + alloc` of `Lemma93W` is `PolyB` in `(n, s)`. -/
theorem l93c_total_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
    (fun p => Lemma93W.time C p.1 p.2 + Lemma93W.alloc C p.1 p.2) := by
  refine (PolyB.add (PolyB.add (l93c_time_rest_polyB C) (l93c_alloc_rest_polyB C))
    (PolyB.add (l93c_big_polyB C) (PolyB.const 200))).mono fun p => ?_
  unfold Lemma93W.time Lemma93W.alloc
  omega

/-- **The Lemma-9.3′ code within a cited bound**: the bound of `lemma93CodeOf C` (the envelope of
`time + alloc` of `Lemma93W`) is at most `citedPolyBound c (n + s)`, with `2 ≤ c`. -/
theorem exists_lemma93CodeOf_le :
    ∃ c, 2 ≤ c ∧ ∀ n s, (lemma93CodeOf C).time n s ≤ citedPolyBound c (n + s) := by
  obtain ⟨A, e, h⟩ := l93c_total_polyB C
  refine ⟨max 1 (max (A + 2) e),
    le_trans (by omega) (le_trans (le_max_left _ e) (le_max_right _ _)),
    fun n s => ?_⟩
  rw [lemma93CodeOf_time]
  unfold lemma93Bound
  exact monoEnv_le _ (fun a b => citedPolyBound (max 1 (max (A + 2) e)) (a + b))
    (fun ha hb => citedPolyBound_le_of_le _ (by omega))
    (fun a b => le_citedPolyBound_of_polyBound ((h (a, b)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right A 2)))) n s

/-- **The constant of the cited bound of the Lemma-9.3′ code**: the witness of
`exists_lemma93CodeOf_le C`, read off its proof by `extract_witness` (a computable term in `C`);
`lemma93Const_spec` is its bound. -/
extract_witness lemma93Const := exists_lemma93CodeOf_le C

/-- The constant is at least `2`. -/
theorem two_le_lemma93Const : 2 ≤ lemma93Const C :=
  (lemma93Const_spec C).1

/-- **The cited bound of the Lemma-9.3′ code** (the hypothesis `hL` of `exists_radTime_le` and of
`p6Code`). -/
theorem lemma93CodeOf_le (n s : ℕ) :
    (lemma93CodeOf C).time n s ≤ citedPolyBound (lemma93Const C) (n + s) :=
  (lemma93Const_spec C).2 n s

/-- **The radical-chain code** `radImagesCodeOf C (lemma93CodeOf C) (centralizerCodeOf C)` (P16/P15
of `KLW23Cost.lean`) **within a cited bound**. -/
theorem exists_radTime_lemma93_le :
    ∃ c, ∀ n s, (radImagesCodeOf C (lemma93CodeOf C) (centralizerCodeOf C)).time n s ≤
      citedPolyBound c (n + s) :=
  exists_radTime_le C (lemma93CodeOf C) (centralizerCodeOf C) (lemma93CodeOf_le C)
    (centralizerConst_spec C)

/-- **The constant of the cited bound of the radical-chain code** `radImagesCodeOf C
(lemma93CodeOf C) (centralizerCodeOf C)`: the witness of `exists_radTime_lemma93_le C`, read off
its proof by `extract_witness` (a computable term in `C`); `radTimeLemma93Const_spec` is its
bound. -/
extract_witness radTimeLemma93Const := exists_radTime_lemma93_le C

/-! ### The cited P6(i) code -/

/-- **[KL90, P6(i)] for `K = Rad G` as a cited code** (`QuotientCentralizerCode` of
`WordRAM/OracleContracts.lean`) for the oracle `kl90CentralizerOracle O`: `p6Code` at the
Lemma-9.3′ code `lemma93CodeOf C`. -/
def p6CodeOf : QuotientCentralizerCode (KL90.kl90CentralizerOracle O) :=
  p6Code C (lemma93CodeOf C) (lemma93CodeOf_le C)

/-- The program of the cited P6 code is one fixed term in the membership code. -/
theorem p6CodeOf_code : (p6CodeOf C).code = P6CodeW.program C (lemma93CodeOf C) := rfl

end Main

end ShortestVectorLIP.WordRAM.KL90W
