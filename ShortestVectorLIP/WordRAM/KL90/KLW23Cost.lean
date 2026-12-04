import ShortestVectorLIP.WordRAM.KL90.CostW
import ShortestVectorLIP.Tools.ExtractWitness
import ShortestVectorLIP.WordRAM.KL90.SolNormCost
import ShortestVectorLIP.WordRAM.KL90.RadicalGensW
import ShortestVectorLIP.WordRAM.KL90.CentralizerModRadW
import ShortestVectorLIP.WordRAM.KL90.CentralizerW

/-!
# [KL90] stages W2–W3 on the word RAM: closed forms of the costs

The cost functions of SOL-NORM (`solTimeB`, `SolNormCost.lean`), of the radical chain
(`RadImagesW`, `RadicalChainW.lean`; the code `radImagesCodeOf`), of P16 for `K = 1`
(`RadicalGensW`) and of P6 for `K = Rad G` (`CentralizerModRadW`) are explicit compositions of the
costs of the toolkit and of the bounds of the Lemma-9.3′ code `L` and the centralizer code `Z`. This
file puts them in the growth class `PolyB` of `Cost/PolyB.lean` and states the cited bounds
`citedPolyBound c (…)` of `WordRAM/OracleContracts.lean`, given such bounds for `L` and `Z`; and it
states the cited bound of the centralizer code `centralizerCodeOf C` of `CentralizerW.lean`. No result
of the paper is proved here.

## Main results

* `PolyB` lemmas (`@[fun_prop]`) for the costs of `PermFnW`, `ConjTableW`, `ConjMapW`, `HtrW`,
  `OrbitLabelsW`, `ConjActW`, and for `solLq`;
* `polyB_of_cited₂`, `polyB_of_cited₃`: a cited bound gives `PolyB` at polynomial arguments;
* `solTimeB_polyB`, `RadImagesW.time_polyB`, `RadImagesW.alloc_polyB` (given cited bounds of `L`
  and `Z`);
* **`exists_solTimeB_le`**, **`exists_radTime_le`** (the bound of `radImagesCodeOf C L Z`),
  **`exists_radicalGens_le`**, **`exists_centralizerModRad_le`** (`time + alloc` of the P16 and P6
  programs, given a cited bound of the radical-chain code `R`), and
  **`exists_centralizerCodeOf_le`** (the bound of `centralizerCodeOf C`), with its constant
  `centralizerConst C` read off the proof by `extract_witness` (`Tools/ExtractWitness.lean`) and
  `centralizerConst_spec`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open ShortestVectorLIP.WordRAM
open Algorithm

variable {O : MembershipOracle}

/-! ### `PolyB` lemmas -/

section PolyBLemmas

variable {α : Type*} {sz : SizeFun α}

/-- `PermFnW.time` is `PolyB`. -/
@[fun_prop]
theorem PermFnW.time_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun a => PermFnW.time (m a)) := by
  unfold PermFnW.time; fun_prop

/-- `PermFnW.alloc` is `PolyB`. -/
@[fun_prop]
theorem PermFnW.alloc_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun a => PermFnW.alloc (m a)) := by
  unfold PermFnW.alloc; fun_prop

/-- `ConjTableW.time` is `PolyB`. -/
@[fun_prop]
theorem ConjTableW.time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ConjTableW.time (n a)) := by
  unfold ConjTableW.time; fun_prop

/-- `ConjTableW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ConjTableW.alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => ConjTableW.alloc (n a)) := by
  unfold ConjTableW.alloc; fun_prop

/-- `ConjMapW.time` is `PolyB`. -/
@[fun_prop]
theorem ConjMapW.time_polyB {n k : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) :
    PolyB sz (fun a => ConjMapW.time (n a) (k a)) := by
  unfold ConjMapW.time ConjMapW.stepTime; fun_prop

/-- `ConjMapW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ConjMapW.alloc_polyB {n k : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) :
    PolyB sz (fun a => ConjMapW.alloc (n a) (k a)) := by
  unfold ConjMapW.alloc; fun_prop

/-- `HtrW.time` is `PolyB`. -/
@[fun_prop]
theorem HtrW.time_polyB {n h : α → ℕ} (hn : PolyB sz n) (hh : PolyB sz h) :
    PolyB sz (fun a => HtrW.time (n a) (h a)) := by
  unfold HtrW.time HtrW.stepTime; fun_prop

/-- `HtrW.alloc` is `PolyB`. -/
@[fun_prop]
theorem HtrW.alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => HtrW.alloc (n a)) := by
  unfold HtrW.alloc HtrW.stepAlloc; fun_prop

/-- `OrbitLabelsW.time` is `PolyB`. -/
@[fun_prop]
theorem OrbitLabelsW.time_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => OrbitLabelsW.time (M a) (l a)) := by
  unfold OrbitLabelsW.time BlockLabelsW.time PairLabelsW.time BlockLoopW.time
    BlockLoopW.iterTime FindViolationW.time MergeLW.time
  fun_prop

/-- `OrbitLabelsW.alloc` is `PolyB`. -/
@[fun_prop]
theorem OrbitLabelsW.alloc_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => OrbitLabelsW.alloc (M a) (l a)) := by
  unfold OrbitLabelsW.alloc; fun_prop

/-- `ConjActW.time` is `PolyB`. -/
@[fun_prop]
theorem ConjActW.time_polyB {n s t : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s)
    (ht : PolyB sz t) : PolyB sz (fun a => ConjActW.time (n a) (s a) (t a)) := by
  unfold ConjActW.time; fun_prop

/-- `ConjActW.alloc` is `PolyB`. -/
@[fun_prop]
theorem ConjActW.alloc_polyB {n s t : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s)
    (ht : PolyB sz t) : PolyB sz (fun a => ConjActW.alloc (n a) (s a) (t a)) := by
  unfold ConjActW.alloc; fun_prop

/-- `solLq` is `PolyB`. -/
@[fun_prop]
theorem solLq_polyB {n : α → ℕ} (hn : PolyB sz n) : PolyB sz (fun a => solLq (n a)) := by
  unfold solLq; fun_prop

/-- A bound in the cited form, in two arguments, is `PolyB` at `PolyB` arguments. -/
theorem polyB_of_cited₂ {f : ℕ → ℕ → ℕ} {c : ℕ} (hf : ∀ n s, f n s ≤ citedPolyBound c (n + s))
    {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) : PolyB sz (fun a => f (n a) (s a)) :=
  (citedPolyBound_polyB (sz := sz) c (PolyB.add hn hs)).mono fun a => hf (n a) (s a)

/-- A bound in the cited form, in three arguments, is `PolyB` at `PolyB` arguments. -/
theorem polyB_of_cited₃ {f : ℕ → ℕ → ℕ → ℕ} {c : ℕ}
    (hf : ∀ n s h, f n s h ≤ citedPolyBound c (n + s + h)) {n s h : α → ℕ} (hn : PolyB sz n)
    (hs : PolyB sz s) (hh : PolyB sz h) : PolyB sz (fun a => f (n a) (s a) (h a)) :=
  (citedPolyBound_polyB (sz := sz) c (PolyB.add (PolyB.add hn hs) hh)).mono
    fun a => hf (n a) (s a) (h a)

variable (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) {cL cZ : ℕ}
  (hL : ∀ n s, L.time n s ≤ citedPolyBound cL (n + s))
  (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
include hL hZ

/-- **The instruction bound of SOL-NORM is `PolyB`**, for cited bounds of `L` and `Z`. -/
theorem solTimeB_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun a => solTimeB C L Z (n a) (s a)) := by
  have hq : PolyB sz (fun a => max (s a) (solLq (n a))) := by fun_prop
  have hL1 : PolyB sz (fun a => L.time (n a) (max (s a) (solLq (n a)))) :=
    polyB_of_cited₂ hL hn hq
  have hZ1 : PolyB sz (fun a => Z.time (n a) (max (s a) (solLq (n a))) (solLq (n a))) :=
    polyB_of_cited₃ hZ hn hq (by fun_prop)
  unfold solTimeB SolW.solB SolW.startTime SolW.solvTime SolW.solvAlloc SolW.resumeB
  fun_prop

/-- The instruction bound of the radical chain is `PolyB`. -/
theorem RadImagesW.time_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun a => RadImagesW.time C L Z (n a) (s a)) := by
  have := solTimeB_polyB C L Z hL hZ hn hs
  unfold RadImagesW.time RadImagesW.iterTime
  fun_prop

/-- The cells of the radical chain are `PolyB`. -/
theorem RadImagesW.alloc_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun a => RadImagesW.alloc C L Z (n a) (s a)) := by
  have := solTimeB_polyB C L Z hL hZ hn hs
  unfold RadImagesW.alloc RadImagesW.iterAlloc
  fun_prop

end PolyBLemmas

/-! ### Cited bounds -/

/-- A polynomial bound `A (x + 1)^e` is a bound `citedPolyBound c x` of the cited contracts. -/
theorem le_citedPolyBound_of_polyBound {A e : ℕ} {x y : ℕ} (h : y ≤ A * (x + 1) ^ e) :
    y ≤ citedPolyBound (max 1 (max A e)) x := by
  unfold citedPolyBound
  set c := max 1 (max A e) with hc
  have h1 : 1 ≤ c := le_max_left _ _
  have hA : A ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : e ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  calc y ≤ A * (x + 1) ^ e := h
    _ ≤ c ^ c * (x + 1) ^ c := by
      gcongr
      · exact le_trans hA (by
          calc c = c ^ 1 := (pow_one c).symm
            _ ≤ c ^ c := Nat.pow_le_pow_right h1 h1)
    _ = (c * (x + 1)) ^ c := (mul_pow c (x + 1) c).symm

section Closed

variable (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) {cL cZ : ℕ}
  (hL : ∀ n s, L.time n s ≤ citedPolyBound cL (n + s))
  (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
include hL hZ

/-- **SOL-NORM within a cited bound** `citedPolyBound c (n + s)`, for cited bounds of `L` and
`Z`. -/
theorem exists_solTimeB_le : ∃ c, ∀ n s, solTimeB C L Z n s ≤ citedPolyBound c (n + s) := by
  obtain ⟨A, e, h⟩ := solTimeB_polyB C L Z hL hZ kl90_pair_fst_polyB kl90_pair_snd_polyB
  exact ⟨max 1 (max A e), fun n s => le_citedPolyBound_of_polyBound (h (n, s))⟩

/-- **The radical-chain code within a cited bound**: the bound of `radImagesCodeOf C L Z` (the
envelope of `time + alloc` of `RadImagesW`) is at most `citedPolyBound c (n + s)`, for cited bounds
of `L` and `Z`. -/
theorem exists_radTime_le :
    ∃ c, ∀ n s, (radImagesCodeOf C L Z).time n s ≤ citedPolyBound c (n + s) := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => RadImagesW.time C L Z p.1 p.2 + RadImagesW.alloc C L Z p.1 p.2) :=
    PolyB.add (RadImagesW.time_polyB C L Z hL hZ kl90_pair_fst_polyB kl90_pair_snd_polyB)
      (RadImagesW.alloc_polyB C L Z hL hZ kl90_pair_fst_polyB kl90_pair_snd_polyB)
  refine ⟨max 1 (max A e), fun n s => ?_⟩
  exact monoEnv_le _ (fun a b => citedPolyBound (max 1 (max A e)) (a + b))
    (fun ha hb => citedPolyBound_le_of_le _ (by omega))
    (fun a b => le_citedPolyBound_of_polyBound (h (a, b))) n s

end Closed

section ClosedR

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O) {cR cZ : ℕ}
  (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))

include hR in
/-- **P16 (`K = 1`) within a cited bound**: `time + alloc` of `RadicalGensW C R` is at most
`citedPolyBound c (n + s)`, for a cited bound of the radical-chain code `R`. -/
theorem exists_radicalGens_le :
    ∃ c, ∀ n s, RadicalGensW.time C R n s + RadicalGensW.alloc C R n s ≤ citedPolyBound c (n + s) := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => RadicalGensW.time C R p.1 p.2 + RadicalGensW.alloc C R p.1 p.2) := by
    have h1 := kl90_pair_fst_polyB
    have h2 := kl90_pair_snd_polyB
    have hR' : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => R.time p.1 p.2) :=
      polyB_of_cited₂ hR h1 h2
    unfold RadicalGensW.time RadicalGensW.alloc
    fun_prop
  exact ⟨max 1 (max A e), fun n s => le_citedPolyBound_of_polyBound (h (n, s))⟩

include hR in
/-- **P6 (`K = Rad G`) within a cited bound**: `time + alloc` of `CentralizerModRadW C R Z` is at
most `citedPolyBound c (n + g + a + b)`, for cited bounds of `R` and `Z`. -/
theorem exists_centralizerModRad_le (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) :
    ∃ c, ∀ n g a b, CentralizerModRadW.time C R Z n g a b + CentralizerModRadW.alloc C R Z n g a b ≤
      citedPolyBound c (n + g + a + b) := by
  obtain ⟨A, e, h⟩ : PolyB quadSize (fun p => CentralizerModRadW.time C R Z p.1 p.2.1 p.2.2.1 p.2.2.2 +
      CentralizerModRadW.alloc C R Z p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have h1 : PolyB quadSize (fun p => p.1) := PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h2 : PolyB quadSize (fun p => p.2.1) := PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h3 : PolyB quadSize (fun p => p.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h4 : PolyB quadSize (fun p => p.2.2.2) :=
      PolyB.of_le_size fun _ => by unfold quadSize; omega
    have hR' : PolyB quadSize (fun p => R.time p.1 p.2.1) := polyB_of_cited₂ hR h1 h2
    have hZ' : PolyB quadSize (fun p => Z.time p.1 p.2.2.1 p.2.2.2) := polyB_of_cited₃ hZ h1 h3 h4
    unfold CentralizerModRadW.time CentralizerModRadW.alloc CentralizerModRadW.cz
    fun_prop
  exact ⟨max 1 (max A e), fun n g a b => le_citedPolyBound_of_polyBound (h (n, g, a, b))⟩

end ClosedR

/-! ### The centralizer code -/

section Centralizer

variable {α : Type*} {sz : SizeFun α} (C : MembershipCode O)

/-- `StabEqW.time` is `PolyB`. -/
theorem StabEqW.time_polyB (k : ℕ) {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun a => StabEqW.time C k (N a) (s a)) := by
  unfold StabEqW.time; fun_prop

/-- The bound of `centralizerCodeOf C` at the actual sizes is `PolyB`. -/
theorem CentralizerW.time_add_alloc_polyB {n s h m k : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s)
    (hh : PolyB sz h) (hm : PolyB sz m) (hk : PolyB sz k) :
    PolyB sz (fun a => CentralizerW.time C (n a) (s a) (h a) (m a) (k a) +
      CentralizerW.alloc C (n a) (s a) (h a) (m a) (k a)) := by
  have e1 : ∀ N cs t, (stabEqCode C).time N cs t = StabEqW.time C 1 N cs := fun _ _ _ => rfl
  have e2 : ∀ N t, finActCode.time N t = 10 := fun _ _ => rfl
  have h1 := StabEqW.time_polyB C 1 hn hh
  unfold CentralizerW.time CentralizerW.alloc FirstRepsW.time FirstRepsW.pointTime
    FirstRepsW.alloc ActKernelW.time ActKernelW.alloc ActImagesW.time ActImagesW.genTime
    ActImagesW.pointTime ActImagesW.alloc
  simp only [e1, e2]
  fun_prop

/-- **The centralizer code within a cited bound**: the bound of `centralizerCodeOf C` is at most
`citedPolyBound c (n + s + h)`. -/
theorem exists_centralizerCodeOf_le :
    ∃ c, ∀ n s h, (centralizerCodeOf C).time n s h ≤ citedPolyBound c (n + s + h) := by
  obtain ⟨A, e, hAe⟩ : PolyB quintSize (fun p => CentralizerW.time C p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2 + CentralizerW.alloc C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    have h1 : PolyB quintSize (fun p => p.1) := PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h2 : PolyB quintSize (fun p => p.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h3 : PolyB quintSize (fun p => p.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h4 : PolyB quintSize (fun p => p.2.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h5 : PolyB quintSize (fun p => p.2.2.2.2) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    exact CentralizerW.time_add_alloc_polyB C h1 h2 h3 h4 h5
  -- a monotone majorant in `n, s, h`
  obtain ⟨B, d, hBd⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => A * (p.1 + p.2.1 + p.2.2 + p.1 + (p.1 + p.1) * (p.1 + p.1) + 1) ^ e) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  refine ⟨max 1 (max B d), fun n s h => ?_⟩
  have hP : ∀ {a a' b b' c c' : ℕ}, a ≤ a' → b ≤ b' → c ≤ c' →
      A * (a + b + c + a + (a + a) * (a + a) + 1) ^ e ≤
        A * (a' + b' + c' + a' + (a' + a') * (a' + a') + 1) ^ e := by
    intro a a' b b' c c' ha hb hc
    have : (a + a) * (a + a) ≤ (a' + a') * (a' + a') := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e)
  refine le_trans (monoEnv3_le _ (fun a b c => A * (a + b + c + a + (a + a) * (a + a) + 1) ^ e)
    hP (fun a b c => ?_) n s h) (le_citedPolyBound_of_polyBound (hBd (n, s, h)))
  refine Finset.sup_le fun m hm => Finset.sup_le fun k hk => ?_
  have hm' := Finset.mem_range.1 hm
  have hk' := Finset.mem_range.1 hk
  refine (hAe (a, b, c, m, k)).trans ?_
  have hsz : quintSize (a, b, c, m, k) + 1 ≤ a + b + c + a + (a + a) * (a + a) + 1 := by
    show a + b + c + m + k + 1 ≤ _
    omega
  exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left hsz e)

/-- **The constant of the cited bound of the centralizer code**: the witness of
`exists_centralizerCodeOf_le C`, read off its proof by `extract_witness` (a computable term in
`C`); `centralizerConst_spec` is its bound. -/
extract_witness centralizerConst := exists_centralizerCodeOf_le C

end Centralizer

end ShortestVectorLIP.WordRAM.KL90W
