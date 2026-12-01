import ShortestVectorLIP.WordRAM.MV13.VRelevantW

/-!
# [MV13] on the word RAM, XI: monotonicity of the cost functions

Every instruction and cell bound of the word-RAM implementation of the Voronoi cell algorithm of
Micciancio–Voulgaris is monotone in all its arguments. The lemmas are tagged `@[gcongr]`, so that
`gcongr` goes through the compositions; the bounds of a level and of the whole run are then
bounded by their values at the largest level (`WordRAM/MV13/CostW.lean`). It proves no numbered
lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open ShortestVectorLIP.WordRAM

/-! ### Library routines -/

/-- `LLLVec.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_LLLVec_time {N N' K K' : ℕ} (hN : N ≤ N') (hK : K ≤ K') :
    LLLVec.time N K ≤ LLLVec.time N' K' := by
  unfold LLLVec.time LLLVec.cellTime; gcongr

/-- `LLLVec.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_LLLVec_alloc {N N' K K' : ℕ} (hN : N ≤ N') (hK : K ≤ K') :
    LLLVec.alloc N K ≤ LLLVec.alloc N' K' := by
  unfold LLLVec.alloc LLLVec.cellAlloc; gcongr

/-- `IntAdd.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntAdd_time {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntAdd.time a b ≤ IntAdd.time a' b' := by unfold IntAdd.time; omega

/-- `IntAdd.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntAdd_alloc {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntAdd.alloc a b ≤ IntAdd.alloc a' b' := by unfold IntAdd.alloc; omega

/-- `IntMul.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntMul_time {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntMul.time a b ≤ IntMul.time a' b' := by unfold IntMul.time; gcongr

/-- `IntMul.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntMul_alloc {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntMul.alloc a b ≤ IntMul.alloc a' b' := by unfold IntMul.alloc; omega

/-- `IntCmp.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntCmp_time {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntCmp.time a b ≤ IntCmp.time a' b' := by unfold IntCmp.time; omega

/-- `IntNeg.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntNeg_time {a a' : ℕ} (ha : a ≤ a') : IntNeg.time a ≤ IntNeg.time a' := by
  unfold IntNeg.time; omega

/-- `IntNeg.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_IntNeg_alloc {a a' : ℕ} (ha : a ≤ a') :
    IntNeg.alloc a ≤ IntNeg.alloc a' := by unfold IntNeg.alloc; omega

/-! ### Vector and list routines -/

/-- `AxpyW.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_AxpyW_time {m m' K K' : ℕ} (hm : m ≤ m') (hK : K ≤ K') :
    AxpyW.time m K ≤ AxpyW.time m' K' := by unfold AxpyW.time; gcongr

/-- `AxpyW.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_AxpyW_alloc {m m' K K' : ℕ} (hm : m ≤ m') (hK : K ≤ K') :
    AxpyW.alloc m K ≤ AxpyW.alloc m' K' := by unfold AxpyW.alloc; gcongr

/-- `NormRecW.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_NormRecW_time {m m' K K' : ℕ} (hm : m ≤ m') (hK : K ≤ K') :
    NormRecW.time m K ≤ NormRecW.time m' K' := by unfold NormRecW.time; gcongr

/-- `NormRecW.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_NormRecW_alloc {m m' K K' : ℕ} (hm : m ≤ m') (hK : K ≤ K') :
    NormRecW.alloc m K ≤ NormRecW.alloc m' K' := by unfold NormRecW.alloc; gcongr

/-- `AppendW.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_AppendW_time {n n' : ℕ} (hn : n ≤ n') :
    AppendW.time n ≤ AppendW.time n' := by unfold AppendW.time; omega

/-- `ConcatW.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_ConcatW_time {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    ConcatW.time a b ≤ ConcatW.time a' b' := by unfold ConcatW.time; omega

/-- `MapAxpyW.bodyTime` is monotone in all its arguments. -/
@[gcongr] theorem mono_MapAxpyW_bodyTime {m m' N N' K K' L L' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') (hL : L ≤ L') :
    MapAxpyW.bodyTime m N K L ≤ MapAxpyW.bodyTime m' N' K' L' := by
  unfold MapAxpyW.bodyTime; gcongr

/-- `MapAxpyW.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_MapAxpyW_time {m m' N N' K K' L L' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') (hL : L ≤ L') : MapAxpyW.time m N K L ≤ MapAxpyW.time m' N' K' L' := by
  unfold MapAxpyW.time; gcongr

/-- `MapAxpyW.bodyAlloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_MapAxpyW_bodyAlloc {m m' N N' K K' L L' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') (hL : L ≤ L') :
    MapAxpyW.bodyAlloc m N K L ≤ MapAxpyW.bodyAlloc m' N' K' L' := by
  unfold MapAxpyW.bodyAlloc; gcongr

/-- `MapAxpyW.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_MapAxpyW_alloc {m m' N N' K K' L L' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') (hL : L ≤ L') : MapAxpyW.alloc m N K L ≤ MapAxpyW.alloc m' N' K' L' := by
  unfold MapAxpyW.alloc; gcongr

/-- `TargetW.time` is monotone in all its arguments. -/
@[gcongr] theorem mono_TargetW_time {n n' m m' K K' : ℕ} (hn : n ≤ n') (hm : m ≤ m')
    (hK : K ≤ K') : TargetW.time n m K ≤ TargetW.time n' m' K' := by
  unfold TargetW.time TargetW.bodyTime; gcongr

/-- `TargetW.alloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_TargetW_alloc {n n' m m' K K' : ℕ} (hn : n ≤ n') (hm : m ≤ m')
    (hK : K ≤ K') : TargetW.alloc n m K ≤ TargetW.alloc n' m' K' := by
  unfold TargetW.alloc; gcongr

/-! ### `RankReduce` -/

/-- `RankReduceW.chooseTime` is monotone in all its arguments. -/
@[gcongr] theorem mono_chooseTime {K K' : ℕ} (hK : K ≤ K') :
    RankReduceW.chooseTime K ≤ RankReduceW.chooseTime K' := by
  unfold RankReduceW.chooseTime; gcongr

/-- `RankReduceW.chooseAlloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_chooseAlloc {K K' : ℕ} (hK : K ≤ K') :
    RankReduceW.chooseAlloc K ≤ RankReduceW.chooseAlloc K' := by
  unfold RankReduceW.chooseAlloc; gcongr

/-- `RankReduceW.testTime` is monotone in all its arguments. -/
@[gcongr] theorem mono_testTime {K K' : ℕ} (hK : K ≤ K') :
    RankReduceW.testTime K ≤ RankReduceW.testTime K' := by
  unfold RankReduceW.testTime; gcongr

/-- `RankReduceW.testAlloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_testAlloc {K K' : ℕ} (hK : K ≤ K') :
    RankReduceW.testAlloc K ≤ RankReduceW.testAlloc K' := by
  unfold RankReduceW.testAlloc; gcongr

/-- `RankReduceW.updateTime` is monotone in all its arguments. -/
@[gcongr] theorem mono_updateTime {K K' : ℕ} (hK : K ≤ K') :
    RankReduceW.updateTime K ≤ RankReduceW.updateTime K' := by
  unfold RankReduceW.updateTime; gcongr

/-- `RankReduceW.callTime` is monotone in all its arguments. -/
theorem mono_callTime (S : CvppSpec) {m m' N N' P P' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hP : P ≤ P') (hK : K ≤ K') :
    RankReduceW.callTime S m N P K ≤ RankReduceW.callTime S m' N' P' K' := by
  unfold RankReduceW.callTime
  have := S.time_mono hm hN hP hK
  gcongr

/-- `RankReduceW.callAlloc` is monotone in all its arguments. -/
theorem mono_callAlloc (S : CvppSpec) {m m' N N' P P' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hP : P ≤ P') (hK : K ≤ K') :
    RankReduceW.callAlloc S m N P K ≤ RankReduceW.callAlloc S m' N' P' K' := by
  unfold RankReduceW.callAlloc
  have := S.time_mono hm hN hP hK
  gcongr

/-- `RankReduceW.bodyTime` is monotone in all its arguments. -/
theorem mono_RR_bodyTime (S : CvppSpec) {m m' N N' P P' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hP : P ≤ P') (hK : K ≤ K') :
    RankReduceW.bodyTime S m N P K ≤ RankReduceW.bodyTime S m' N' P' K' := by
  unfold RankReduceW.bodyTime
  have := mono_callTime S hm hN hP hK
  gcongr

/-- `RankReduceW.bodyAlloc` is monotone in all its arguments. -/
theorem mono_RR_bodyAlloc (S : CvppSpec) {m m' N N' P P' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hP : P ≤ P') (hK : K ≤ K') :
    RankReduceW.bodyAlloc S m N P K ≤ RankReduceW.bodyAlloc S m' N' P' K' := by
  unfold RankReduceW.bodyAlloc
  have := mono_callAlloc S hm hN hP hK
  gcongr

/-- `RankReduceW.time` is monotone in all its arguments. -/
theorem mono_RR_time (S : CvppSpec) {m m' N N' P P' K K' L L' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hP : P ≤ P') (hK : K ≤ K') (hL : L ≤ L') :
    RankReduceW.time S m N P K L ≤ RankReduceW.time S m' N' P' K' L' := by
  unfold RankReduceW.time
  have := mono_RR_bodyTime S hm hN hP hK
  gcongr

/-- `RankReduceW.alloc` is monotone in all its arguments. -/
theorem mono_RR_alloc (S : CvppSpec) {m m' N N' P P' K K' L L' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hP : P ≤ P') (hK : K ≤ K') (hL : L ≤ L') :
    RankReduceW.alloc S m N P K L ≤ RankReduceW.alloc S m' N' P' K' L' := by
  unfold RankReduceW.alloc
  have := mono_RR_bodyAlloc S hm hN hP hK
  gcongr

/-! ### `VRelevant` -/

/-- `VRelevantW.preTime` is monotone in all its arguments. -/
@[gcongr] theorem mono_preTime {m m' N N' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N') (hK : K ≤ K') :
    VRelevantW.preTime m N K ≤ VRelevantW.preTime m' N' K' := by
  unfold VRelevantW.preTime; gcongr

/-- `VRelevantW.preAlloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_preAlloc {m m' N N' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') : VRelevantW.preAlloc m N K ≤ VRelevantW.preAlloc m' N' K' := by
  unfold VRelevantW.preAlloc; gcongr

/-- `VRelevantW.postTime` is monotone in all its arguments. -/
@[gcongr] theorem mono_postTime {m m' N N' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') : VRelevantW.postTime m N K ≤ VRelevantW.postTime m' N' K' := by
  unfold VRelevantW.postTime; gcongr

/-- `VRelevantW.postAlloc` is monotone in all its arguments. -/
@[gcongr] theorem mono_postAlloc {m m' N N' K K' : ℕ} (hm : m ≤ m') (hN : N ≤ N')
    (hK : K ≤ K') : VRelevantW.postAlloc m N K ≤ VRelevantW.postAlloc m' N' K' := by
  unfold VRelevantW.postAlloc; gcongr

/-- `VRelevantW.bodyTime` is monotone in all its arguments. -/
theorem mono_VR_bodyTime (S : CvppSpec) {m m' j j' N N' K K' : ℕ} (hm : m ≤ m') (hj : j ≤ j')
    (hN : N ≤ N') (hK : K ≤ K') :
    VRelevantW.bodyTime S m j N K ≤ VRelevantW.bodyTime S m' j' N' K' := by
  unfold VRelevantW.bodyTime
  have h1 : 2 ^ (j + 1) ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (j + 2) ≤ 2 ^ (j' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := mono_RR_time S hm hN h1 hK h2
  gcongr

/-- `VRelevantW.bodyAlloc` is monotone in all its arguments. -/
theorem mono_VR_bodyAlloc (S : CvppSpec) {m m' j j' N N' K K' : ℕ} (hm : m ≤ m') (hj : j ≤ j')
    (hN : N ≤ N') (hK : K ≤ K') :
    VRelevantW.bodyAlloc S m j N K ≤ VRelevantW.bodyAlloc S m' j' N' K' := by
  unfold VRelevantW.bodyAlloc
  have h1 : 2 ^ (j + 1) ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (j + 2) ≤ 2 ^ (j' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := mono_RR_alloc S hm hN h1 hK h2
  gcongr

/-- `VRelevantW.time` is monotone in all its arguments. -/
theorem mono_VR_time (S : CvppSpec) {m m' j j' N N' K K' : ℕ} (hm : m ≤ m') (hj : j ≤ j')
    (hN : N ≤ N') (hK : K ≤ K') :
    VRelevantW.time S m j N K ≤ VRelevantW.time S m' j' N' K' := by
  unfold VRelevantW.time
  have h2 : 2 ^ (j + 2) ≤ 2 ^ (j' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := mono_VR_bodyTime S hm hj hN hK
  gcongr

/-- `VRelevantW.alloc` is monotone in all its arguments. -/
theorem mono_VR_alloc (S : CvppSpec) {m m' j j' N N' K K' : ℕ} (hm : m ≤ m') (hj : j ≤ j')
    (hN : N ≤ N') (hK : K ≤ K') :
    VRelevantW.alloc S m j N K ≤ VRelevantW.alloc S m' j' N' K' := by
  unfold VRelevantW.alloc
  have h2 : 2 ^ (j + 2) ≤ 2 ^ (j' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := mono_VR_bodyAlloc S hm hj hN hK
  gcongr

end ShortestVectorLIP.WordRAM.MV13W
