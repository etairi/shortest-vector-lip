import ShortestVectorLIP.WordRAM.KL90.PNSWConcrete
import ShortestVectorLIP.WordRAM.KL90.ActCostW
import ShortestVectorLIP.WordRAM.KL90.ChiefWCost

/-!
# [KL90] stage W4 on the word RAM: the running time of Luks's simplicity test

The instruction bound `(PnsConcreteW.roundCode C).time m s` of one round of Luks's simplicity test
(`PNSWConcrete.lean`, Luk87, p. 95) is polynomial in `m + s` (`PolyB`, `Cost/PolyB.lean`). The
bound is assembled from the TEST_ACTION bound `TestActW.time` (the monotone envelope `monoEnv5` of
`TestActW.rawTime`, polynomial for any action and test with polynomial costs, by the generic
lemmas of `ActCostW.lean`), the bounds of Steps 3–6 and of Steps 2–7, and that of the round. With
it the codes of [KL90, P11] (`ChiefW.chiefCode`) and [KL90, P15(i)] (`SocleW.socleCode`) are
instantiated with the concrete test, with the constants of the cited bounds of the test and of the
socle-factor loop read off their proofs by `extract_witness` (`Tools/ExtractWitness.lean`), so that
the codes are computable. No result of the paper is proved here.

## Main results

* `polyB_comp_sum₅`, `monoEnv_polyB_sum`, `monoEnv5_polyB_sum` (bounds in the sum of the
  arguments);
* `TestActW.kerB_le`, `TestActW.rawTime_polyB`, **`TestActW.time_polyB`**: TEST_ACTION is
  polynomial in `N + s + c + z + u` for an action and a test with polynomial costs;
* the four TEST_ACTION instances (`PnsConcreteW.ptTest_time_polyB`, `pairSetTest_time_polyB`,
  `cosetTest_time_polyB`, `setTest_time_polyB`);
* `PnsStep3W.time_polyB`, `PnsStep4W.time_polyB`, `PnsStep5W.time_polyB`,
  `PnsStep6W.time_polyB`, `PnsConcreteW.restCode_time_polyB`;
* **`PnsConcreteW.roundCode_time_polyB C`**: `PolyB (fun q : ℕ × ℕ => q.1 + q.2)
  (fun q => (PnsConcreteW.roundCode C).time q.1 q.2)`;
* `pnsFnRoundConst C`, `sfLoopConst C` (with `_spec`): the constants of the cited bounds of Luks's
  test `pnsFnCodeOf (PnsConcreteW.roundCode C) C` and of the socle-factor loop over it;
* **`ChiefW.kl90ChiefSeriesCodeC C hFT hS`** (P11) and
  **`SocleW.kl90SocleCodeC C Z R hFT hS hZ hR`** (P15(i)) with Luks's test
  `PnsConcreteW.roundCode C`, and their programs (`_code`, rfl).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW
open scoped Pointwise

/-! ### Sizes of tuples, composition and envelopes -/

/-- The size of a pair: the sum of its entries. -/
abbrev pnsSz2 (q : ℕ × ℕ) : ℕ := q.1 + q.2

/-- The size of a triple: the sum of its entries. -/
abbrev pnsSz3 (q : ℕ × ℕ × ℕ) : ℕ := q.1 + q.2.1 + q.2.2

/-- The size of a 5-tuple: the sum of its entries. -/
abbrev pnsSz5 (q : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := q.1 + q.2.1 + q.2.2.1 + q.2.2.2.1 + q.2.2.2.2

theorem pnsSz2_fst : PolyB pnsSz2 (fun q => q.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz2]; omega
theorem pnsSz2_snd : PolyB pnsSz2 (fun q => q.2) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz2]; omega
theorem pnsSz3_p1 : PolyB pnsSz3 (fun q => q.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz3]; omega
theorem pnsSz3_p2 : PolyB pnsSz3 (fun q => q.2.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz3]; omega
theorem pnsSz3_p3 : PolyB pnsSz3 (fun q => q.2.2) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz3]; omega
theorem pnsSz5_p1 : PolyB pnsSz5 (fun q => q.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz5]; omega
theorem pnsSz5_p2 : PolyB pnsSz5 (fun q => q.2.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz5]; omega
theorem pnsSz5_p3 : PolyB pnsSz5 (fun q => q.2.2.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz5]; omega
theorem pnsSz5_p4 : PolyB pnsSz5 (fun q => q.2.2.2.1) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz5]; omega
theorem pnsSz5_p5 : PolyB pnsSz5 (fun q => q.2.2.2.2) :=
  PolyB.of_le_size fun _ => by simp only [pnsSz5]; omega

section Compose

variable {α : Type*} {sz : SizeFun α}

/-- A bound polynomial in the sum of its five arguments composes polynomially. -/
theorem polyB_comp_sum₅ {F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hF : PolyB pnsSz5 (fun q => F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    {a b c d f : α → ℕ} (ha : PolyB sz a) (hb : PolyB sz b) (hc : PolyB sz c) (hd : PolyB sz d)
    (hf : PolyB sz f) : PolyB sz (fun x => F (a x) (b x) (c x) (d x) (f x)) := by
  obtain ⟨A, e, h⟩ := hF
  have hB : PolyB sz (fun x => A * (a x + b x + c x + d x + f x + 1) ^ e) := by fun_prop
  exact hB.mono fun x => h (a x, b x, c x, d x, f x)

end Compose

/-- The monotone envelope of a bound polynomial in the sum of its two arguments is polynomial. -/
theorem monoEnv_polyB_sum {T : ℕ → ℕ → ℕ} (hT : PolyB pnsSz2 (fun q => T q.1 q.2)) :
    PolyB pnsSz2 (fun q => monoEnv T q.1 q.2) := by
  obtain ⟨A, e, h⟩ := hT
  refine ⟨A, e, fun q => ?_⟩
  exact monoEnv_le T (fun a b => A * (a + b + 1) ^ e)
    (fun ha hb => Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e))
    (fun a b => h (a, b)) q.1 q.2

/-- The monotone envelope of a bound polynomial in the sum of its five arguments is
polynomial. -/
theorem monoEnv5_polyB_sum {T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : PolyB pnsSz5 (fun q => T q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    PolyB pnsSz5 (fun q => monoEnv5 T q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  obtain ⟨A, e, h⟩ := hT
  refine ⟨A, e, fun q => ?_⟩
  exact monoEnv5_le T (fun a b c d f => A * (a + b + c + d + f + 1) ^ e)
    (fun ha hb hc hd hf => Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e))
    (fun a b c d f => h (a, b, c, d, f)) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-! ### TEST_ACTION -/

section TestAct

variable {O : MembershipOracle} {X : ℕ → Type} {R : PtRep X}
  {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PtRep Cx}
  {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)

/-- **The kernel bound of TEST_ACTION** (a maximum over the numbers of blocks `m ≤ u`) is at most
a polynomial in `N + s + u`. -/
theorem TestActW.kerB_le : ∃ A e, ∀ N s u, TestActW.kerB C N s u ≤ A * (N + s + u + 1) ^ e := by
  have p1 := pnsSz3_p1
  have p2 := pnsSz3_p2
  have p3 := pnsSz3_p3
  obtain ⟨A, e, h⟩ : PolyB pnsSz3 (fun q => KernelGensW.time C q.1 q.2.2 q.2.1 +
      KernelGensW.alloc C q.1 q.2.2 q.2.1 + TrivBW.time q.1 ((q.1 + q.2.2) * (q.1 + q.2.2)) +
      (q.1 + q.2.2) * (q.1 + q.2.2) * q.1) := by fun_prop
  refine ⟨A, e, fun N s u => ?_⟩
  unfold TestActW.kerB
  refine Finset.sup_le fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  refine (h (N, s, m)).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left ?_ e))
  simp only [pnsSz3]
  omega

/-- The kernel bound of TEST_ACTION is `PolyB` in the size of 5-tuples. -/
theorem TestActW.kerB_polyB :
    PolyB pnsSz5 (fun q => TestActW.kerB C q.1 q.2.1 q.2.2.2.2) := by
  obtain ⟨A, e, h⟩ := TestActW.kerB_le C
  have p1 := pnsSz5_p1
  have p2 := pnsSz5_p2
  have p5 := pnsSz5_p5
  have hB : PolyB pnsSz5 (fun q => A * (q.1 + q.2.1 + q.2.2.2.2 + 1) ^ e) := by fun_prop
  exact hB.mono fun q => h q.1 q.2.1 q.2.2.2.2

variable {Ca Ce} in
/-- **The raw bound of TEST_ACTION is polynomial** in `N + s + c + z + u`, for an action and a
test whose costs are polynomial in the sums of their arguments. -/
theorem TestActW.rawTime_polyB (hCa : PolyB pnsSz2 (fun q => Ca.time q.1 q.2))
    (hCe : PolyB pnsSz3 (fun q => Ce.time q.1 q.2.1 q.2.2)) :
    PolyB pnsSz5 (fun q => TestActW.rawTime Ca Ce C q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have p1 := pnsSz5_p1
  have p2 := pnsSz5_p2
  have p3 := pnsSz5_p3
  have p4 := pnsSz5_p4
  have p5 := pnsSz5_p5
  have hl : PolyB pnsSz5 (fun q => TestActW.lenB q.2.2.2.2 q.2.1) := by
    unfold TestActW.lenB; fun_prop
  have hCa' : PolyB pnsSz5 (fun q => Ca.time q.1 q.2.2.2.1) := polyB_comp_sum₂ hCa p1 p4
  have hCe' : PolyB pnsSz5 (fun q => Ce.time q.1 q.2.2.1 (q.2.2.2.1 + q.2.2.2.1)) :=
    polyB_comp_sum₃ hCe p1 p3 (p4.add p4)
  have hCa0 : PolyB pnsSz5 (fun q => Ca.time q.1 0) := polyB_comp_sum₂ hCa p1 (PolyB.const 0)
  have hCe0 : PolyB pnsSz5 (fun q => Ce.time q.1 q.2.2.1 0) :=
    polyB_comp_sum₃ hCe p1 p3 (PolyB.const 0)
  have a1 := ActOrbitFW.time_polyB Ca Ce p1 p2 hl hCa' hCe'
  have a2 := ActOrbitFW.alloc_polyB Ca Ce p1 hl hCa' hCe'
  have a3 := PrimActW.time_polyB Ca Ce p1 p2 p5 p5 p5 hCa0 hCe0
  have a4 := PrimActW.alloc_polyB Ca Ce p1 p2 p5 p5 p5 hCa0 hCe0
  have a5 := TestActW.kerB_polyB C
  unfold TestActW.rawTime
  exact (((((a1.add a2).add a3).add a4).add a5).add ((PolyB.const 2).mul p5)).add
    (PolyB.const 100)

variable {Ca Ce} in
/-- **TEST_ACTION is polynomial** in `N + s + c + z + u` (the bound `TestActW.time`, the monotone
envelope of `rawTime`), for an action and a test whose costs are polynomial in the sums of their
arguments. -/
theorem TestActW.time_polyB (hCa : PolyB pnsSz2 (fun q => Ca.time q.1 q.2))
    (hCe : PolyB pnsSz3 (fun q => Ce.time q.1 q.2.1 q.2.2)) :
    PolyB pnsSz5 (fun q => TestActW.time Ca Ce C q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  monoEnv5_polyB_sum (TestActW.rawTime_polyB C hCa hCe)

end TestAct

/-! ### The concrete actions and tests -/

/-- Points: the action costs `10`. -/
theorem pnsc_finAct_polyB : PolyB pnsSz2 (fun q => finActCode.time q.1 q.2) := PolyB.const 10

/-- Points: the equality test costs `5`. -/
theorem pnsc_finEq_polyB : PolyB pnsSz3 (fun q => finEqCode.time q.1 q.2.1 q.2.2) :=
  PolyB.const 5

/-- Pairs: the action costs `16`. -/
theorem pnsc_finPairAct_polyB : PolyB pnsSz2 (fun q => finPairActCode.time q.1 q.2) :=
  PolyB.const 16

/-- Pairs: the equality test costs `12`. -/
theorem pnsc_finPairEq_polyB : PolyB pnsSz3 (fun q => finPairEqCode.time q.1 q.2.1 q.2.2) :=
  PolyB.const 12

/-- Sets of pairs: the action is polynomial. -/
theorem pnsc_finsetPairAct_polyB : PolyB pnsSz2 (fun q => finsetPairActCode.time q.1 q.2) := by
  have p1 := pnsSz2_fst
  show PolyB pnsSz2 (fun q => FinsetPairActW.time q.1)
  unfold FinsetPairActW.time; fun_prop

/-- Sets of pairs: the equality test is polynomial. -/
theorem pnsc_finsetPairEq_polyB :
    PolyB pnsSz3 (fun q => finsetPairEqCode.time q.1 q.2.1 q.2.2) := by
  have p1 := pnsSz3_p1
  show PolyB pnsSz3 (fun q => VecEqW.time (q.1 * q.1) + 1)
  unfold VecEqW.time; fun_prop

/-- Sets of points: the action is polynomial. -/
theorem pnsc_finsetAct_polyB : PolyB pnsSz2 (fun q => finsetActCode.time q.1 q.2) := by
  have p1 := pnsSz2_fst
  show PolyB pnsSz2 (fun q => FinsetActW.time q.1)
  unfold FinsetActW.time; fun_prop

/-- Sets of points: the equality test is polynomial. -/
theorem pnsc_finsetEq_polyB : PolyB pnsSz3 (fun q => finsetEqCode.time q.1 q.2.1 q.2.2) := by
  have p1 := pnsSz3_p1
  show PolyB pnsSz3 (fun q => VecEqW.time q.1)
  unfold VecEqW.time; fun_prop

/-- Permutations: left multiplication is polynomial. -/
theorem pnsc_elemAct_polyB : PolyB pnsSz2 (fun q => elemActCode.time q.1 q.2) := by
  have p1 := pnsSz2_fst
  show PolyB pnsSz2 (fun q => PermMul.time q.1)
  fun_prop

/-- Permutations: the equality test is polynomial. -/
theorem pnsc_permEq_polyB : PolyB pnsSz3 (fun q => permEqCode.time q.1 q.2.1 q.2.2) := by
  have p1 := pnsSz3_p1
  show PolyB pnsSz3 (fun q => PermEq.time q.1)
  unfold PermEq.time; fun_prop

/-- Cosets: the test is polynomial. -/
theorem pnsc_cosetEq_polyB {O : MembershipOracle} (C : MembershipCode O) :
    PolyB pnsSz3 (fun q => (cosetEqCode C).time q.1 q.2.1 q.2.2) := by
  have p1 := pnsSz3_p1
  have p2 := pnsSz3_p2
  show PolyB pnsSz3 (fun q => PairSetEqvW.congrTime C q.1 q.2.1 + 6)
  fun_prop

namespace PnsConcreteW

variable {O : MembershipOracle} (C : MembershipCode O)

/-- TEST_ACTION on points is polynomial. -/
theorem ptTest_time_polyB :
    PolyB pnsSz5 (fun q => (ptTest C).time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  TestActW.time_polyB C pnsc_finAct_polyB pnsc_finEq_polyB

/-- TEST_ACTION on sets of pairs is polynomial. -/
theorem pairSetTest_time_polyB :
    PolyB pnsSz5 (fun q => (pairSetTest C).time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  TestActW.time_polyB C pnsc_finsetPairAct_polyB pnsc_finsetPairEq_polyB

/-- TEST_ACTION on cosets is polynomial. -/
theorem cosetTest_time_polyB :
    PolyB pnsSz5 (fun q => (cosetTest C).time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  TestActW.time_polyB C pnsc_elemAct_polyB (pnsc_cosetEq_polyB C)

/-- TEST_ACTION on sets of points is polynomial. -/
theorem setTest_time_polyB :
    PolyB pnsSz5 (fun q => (setTest C).time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  TestActW.time_polyB C pnsc_finsetAct_polyB pnsc_finsetEq_polyB

end PnsConcreteW

/-! ### Steps 3–6 -/

section Steps

variable {O : MembershipOracle} (C : MembershipCode O)

/-- `Step5HW.time` (the generators of `⟨G_{xy}, G_{zw}⟩`) is polynomial. -/
theorem Step5HW.time_polyB : PolyB pnsSz2 (fun q => Step5HW.time C q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  unfold Step5HW.time; fun_prop

/-- **Step 3 is polynomial.** -/
theorem PnsStep3W.time_polyB : PolyB pnsSz2 (fun q => PnsStep3W.time C q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  have hl : PolyB pnsSz2 (fun q => PnsStep3W.lenB q.1 q.2) := by
    unfold PnsStep3W.lenB; fun_prop
  have hCa : PolyB pnsSz2 (fun q => elemActCode.time q.1 0) :=
    polyB_comp_sum₂ pnsc_elemAct_polyB p1 (PolyB.const 0)
  have hCe : PolyB pnsSz2 (fun q => permEqCode.time q.1 0 (0 + 0)) :=
    polyB_comp_sum₃ pnsc_permEq_polyB p1 (PolyB.const 0) (PolyB.const 0)
  have a1 : PolyB pnsSz2 (fun q =>
      ActOrbitFW.time elemActCode permEqCode q.1 q.2 0 0 (PnsStep3W.lenB q.1 q.2)) :=
    ActOrbitFW.time_polyB (cs := fun _ => 0) (s := fun _ => 0) elemActCode permEqCode p1 p2 hl
      hCa hCe
  have a2 : PolyB pnsSz2 (fun q =>
      ActOrbitFW.alloc elemActCode permEqCode q.1 0 0 (PnsStep3W.lenB q.1 q.2)) :=
    ActOrbitFW.alloc_polyB (cs := fun _ => 0) (s := fun _ => 0) elemActCode permEqCode p1 hl
      hCa hCe
  have a3 : PolyB pnsSz2 (fun q => PnsStep3W.candTime C q.1 q.2) := by
    unfold PnsStep3W.candTime PermEq.time; fun_prop
  have b1 : PolyB pnsSz2 (fun q => PermOne.time q.1) := by fun_prop
  have b2 : PolyB pnsSz2 (fun q => PermOne.alloc q.1) := by fun_prop
  have b5 : PolyB pnsSz2 (fun q => (q.1 + 1) * (q.1 + 1) * (PnsStep3W.candTime C q.1 q.2 + 8)) := by
    fun_prop
  have hr : PolyB pnsSz2 (fun q => PnsStep3W.rawTime C q.1 q.2) := by
    unfold PnsStep3W.rawTime
    exact ((((b1.add b2).add a1).add a2).add b5).add (PolyB.const 80)
  exact monoEnv_polyB_sum hr

/-- **Step 4 is polynomial**, for a polynomial TEST_ACTION on sets of pairs. -/
theorem PnsStep4W.time_polyB (A : PairSetTestCode O)
    (hA : PolyB pnsSz5 (fun q => A.time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    PolyB pnsSz2 (fun q => PnsStep4W.time C A q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  have hAt : PolyB pnsSz2 (fun q => A.time q.1 q.2 0 0 (q.1 * q.1)) :=
    polyB_comp_sum₅ hA p1 p2 (PolyB.const 0) (PolyB.const 0) (p1.mul p1)
  have hc : PolyB pnsSz2 (fun q => PnsStep4W.candTime A q.1 q.2) := by
    unfold PnsStep4W.candTime; fun_prop
  have hCa : PolyB pnsSz2 (fun q => finPairActCode.time q.1 0) :=
    polyB_comp_sum₂ pnsc_finPairAct_polyB p1 (PolyB.const 0)
  have hCe : PolyB pnsSz2 (fun q => finPairEqCode.time q.1 0 (0 + 0)) :=
    polyB_comp_sum₃ pnsc_finPairEq_polyB p1 (PolyB.const 0) (PolyB.const 0)
  have hkk : PolyB pnsSz2 (fun q => q.1 * q.1) := p1.mul p1
  have a1 : PolyB pnsSz2 (fun q =>
      ActOrbitFW.time finPairActCode finPairEqCode q.1 q.2 0 0 (q.1 * q.1)) :=
    ActOrbitFW.time_polyB (cs := fun _ => 0) (s := fun _ => 0) finPairActCode finPairEqCode p1
      p2 hkk hCa hCe
  have a2 : PolyB pnsSz2 (fun q =>
      ActOrbitFW.alloc finPairActCode finPairEqCode q.1 0 0 (q.1 * q.1)) :=
    ActOrbitFW.alloc_polyB (cs := fun _ => 0) (s := fun _ => 0) finPairActCode finPairEqCode p1
      hkk hCa hCe
  have hF : PolyB pnsSz2 (fun q => PnsStep4W.orbF q.1 q.2) := by
    unfold PnsStep4W.orbF; exact a1.add a2
  have hB : PolyB pnsSz2 (fun q => PnsStep4W.orbB q.1 q.2) := monoEnv_polyB_sum hF
  have hH := Step5HW.time_polyB C
  unfold PnsStep4W.time; fun_prop

/-- **Step 5 is polynomial**, for a polynomial TEST_ACTION on cosets. -/
theorem PnsStep5W.time_polyB (A : CosetTestCode O)
    (hA : PolyB pnsSz5 (fun q => A.time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    PolyB pnsSz2 (fun q => PnsStep5W.time C A q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  have hAt : PolyB pnsSz2 (fun q => A.time q.1 q.2 (2 * (q.1 * q.1)) 0 (q.1 * q.1)) :=
    polyB_comp_sum₅ hA p1 p2 ((PolyB.const 2).mul (p1.mul p1)) (PolyB.const 0) (p1.mul p1)
  have hH := Step5HW.time_polyB C
  have hc : PolyB pnsSz2 (fun q => PnsStep5W.candTime C A q.1 q.2) := by
    unfold PnsStep5W.candTime; fun_prop
  unfold PnsStep5W.time; fun_prop

/-- **Step 6 is polynomial**, for a polynomial TEST_ACTION on sets of points. -/
theorem PnsStep6W.time_polyB (A : SetTestCode O)
    (hA : PolyB pnsSz5 (fun q => A.time q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    PolyB pnsSz2 (fun q => PnsStep6W.time A q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  have hAt : PolyB pnsSz2 (fun q => A.time q.1 q.2 0 0 (q.1 * q.1)) :=
    polyB_comp_sum₅ hA p1 p2 (PolyB.const 0) (PolyB.const 0) (p1.mul p1)
  have hc : PolyB pnsSz2 (fun q => PnsStep6W.candTime A q.1 q.2) := by
    unfold PnsStep6W.candTime; fun_prop
  unfold PnsStep6W.time; fun_prop

end Steps

/-! ### Steps 2–7, the round, and the codes of P11 and P15(i) -/

namespace PnsConcreteW

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **Steps 2–7 are polynomial.** -/
theorem restCode_time_polyB : PolyB pnsSz2 (fun q => (restCode C).time q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  have h3 : PolyB pnsSz2 (fun q => (PnsStep3W.stepCode C).time q.1 q.2) :=
    PnsStep3W.time_polyB C
  have h4 : PolyB pnsSz2 (fun q => (PnsStep4W.stepCode C (pairSetTest C)).time q.1 q.2) :=
    PnsStep4W.time_polyB C _ (pairSetTest_time_polyB C)
  have h5 : PolyB pnsSz2 (fun q => (PnsStep5W.stepCode C (cosetTest C)).time q.1 q.2) :=
    PnsStep5W.time_polyB C _ (cosetTest_time_polyB C)
  have h6 : PolyB pnsSz2 (fun q => (PnsStep6W.stepCode (setTest C)).time q.1 q.2) :=
    PnsStep6W.time_polyB _ (setTest_time_polyB C)
  show PolyB pnsSz2 (fun q => PnsRestW.time C (PnsStep3W.stepCode C)
    (PnsStep4W.stepCode C (pairSetTest C)) (PnsStep5W.stepCode C (cosetTest C))
    (PnsStep6W.stepCode (setTest C)) q.1 q.2)
  unfold PnsRestW.time PnsRestW.time3 PnsRestW.time4; fun_prop

/-- **One round of Luks's simplicity test is polynomial**: the instruction bound of
`roundCode C` is `PolyB` in `m + s` (degree `m`, `s` generators). -/
theorem roundCode_time_polyB :
    PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => (roundCode C).time q.1 q.2) := by
  have p1 := pnsSz2_fst
  have p2 := pnsSz2_snd
  have hA : PolyB pnsSz2 (fun q => (ptTest C).time q.1 q.2 0 0 q.1) :=
    polyB_comp_sum₅ (ptTest_time_polyB C) p1 p2 (PolyB.const 0) (PolyB.const 0) p1
  have hR := restCode_time_polyB C
  have hM : PolyB pnsSz2 (fun q => MovedPtW.time q.1 q.2) := by
    unfold MovedPtW.time; fun_prop
  show PolyB pnsSz2 (fun q => PnsRoundW.time (ptTest C) (restCode C) C q.1 q.2)
  unfold PnsRoundW.time PnsRoundW.restTime; fun_prop

end PnsConcreteW

section Codes

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The constant of the cited bound of Luks's simplicity test** `pnsFnCodeOf
(PnsConcreteW.roundCode C) C`: the witness of `pnsFnCodeOf_exists_time_le` at the round code
`PnsConcreteW.roundCode C`, read off its proof by `extract_witness` (a computable term in `C`);
`pnsFnRoundConst_spec` is its bound. -/
extract_witness pnsFnRoundConst :=
  pnsFnCodeOf_exists_time_le (PnsConcreteW.roundCode C) C (PnsConcreteW.roundCode_time_polyB C)

/-- **The constant of the cited bound of the socle factors with Luks's test** (the code
`SfLoopW.sfCodeW C (pnsFnCodeOf (PnsConcreteW.roundCode C) C) (centralizerCodeOf C) _` of
`kl90SocleFactors O`): the witness of `SfLoopW.exists_time_le` at the cited bounds
`pnsFnRoundConst_spec C` and `centralizerConst_spec C`, read off its proof by `extract_witness` (a
computable term in `C`); `sfLoopConst_spec` is its bound. -/
extract_witness sfLoopConst :=
  SfLoopW.exists_time_le C (pnsFnCodeOf (PnsConcreteW.roundCode C) C) (centralizerCodeOf C)
    (pnsFnRoundConst_spec C) (centralizerConst_spec C)

/-- **The code of `kl90ChiefSeriesOracle O hFT hS`** ([KL90, P11]) with Luks's simplicity test
`PnsConcreteW.roundCode C`: the program `ChiefW.program C (mnActCodeW C)
(pnsFnCodeOf (PnsConcreteW.roundCode C) C)`, with the cited bounds `mnActConst_spec C` of the coset
action and `pnsFnRoundConst_spec C` of the test. -/
def ChiefW.kl90ChiefSeriesCodeC (hFT : FeitThompson) (hS : SchreierConjecture) :
    QuotientChiefSeriesCode (kl90ChiefSeriesOracle O hFT hS) :=
  ChiefW.chiefCode C (mnActCodeW C) (pnsFnCodeOf (PnsConcreteW.roundCode C) C)
    (pnsSizeOK_pnsFn O) (pnsFn_spec O hFT hS) (mnActConst_spec C).2 (pnsFnRoundConst_spec C)

/-- **One fixed program**: the code of `ChiefW.kl90ChiefSeriesCodeC` reads only `C`. -/
theorem ChiefW.kl90ChiefSeriesCodeC_code (hFT : FeitThompson) (hS : SchreierConjecture) :
    (ChiefW.kl90ChiefSeriesCodeC C hFT hS).code =
      ChiefW.program C (mnActCodeW C) (pnsFnCodeOf (PnsConcreteW.roundCode C) C) := rfl

/-- **The code of `kl90SocleOracle O hFT hS`** ([KL90, P15(i)] for `K = Rad G`) with Luks's
simplicity test `PnsConcreteW.roundCode C`, for a centralizer code `Z` and a radical-chain code `R`
with cited polynomial bounds: the program `SocleW.program C (pnsFnCodeOf (roundCode C) C) Z R`,
with the cited bound `pnsFnRoundConst_spec C` of the test. -/
def SocleW.kl90SocleCodeC (Z : CentralizerCodeW O) (R : RadImagesCodeW O)
    (hFT : FeitThompson) (hS : SchreierConjecture) {cZ cR : ℕ}
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    QuotientSocleCode (kl90SocleOracle O hFT hS) :=
  SocleW.socleCode C (pnsFnCodeOf (PnsConcreteW.roundCode C) C) Z R (pnsSizeOK_pnsFn O)
    (pnsFn_spec O hFT hS) (pnsFnRoundConst_spec C) hZ hR

/-- **One fixed program**: the code of `SocleW.kl90SocleCodeC` reads only `C`, `Z` and `R`. -/
theorem SocleW.kl90SocleCodeC_code (Z : CentralizerCodeW O) (R : RadImagesCodeW O)
    (hFT : FeitThompson) (hS : SchreierConjecture) {cZ cR : ℕ}
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) :
    (SocleW.kl90SocleCodeC C Z R hFT hS hZ hR).code =
      SocleW.program C (pnsFnCodeOf (PnsConcreteW.roundCode C) C) Z R := rfl

end Codes

end ShortestVectorLIP.WordRAM.KL90W
