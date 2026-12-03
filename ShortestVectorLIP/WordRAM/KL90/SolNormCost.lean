import ShortestVectorLIP.WordRAM.KL90.SolNormW

/-!
# [KL90] stage W3 on the word RAM: the running time of SOL-NORM

A bound on the instruction count `SolNormW.solTime C L Z w S` of SOL-NORM on the word RAM
(`SolNormW.lean`) in the degree `n` and the number of generators `|S|` only, from the generic cost
bound of the driver (`GMachineDriver.time_init_nodes_le_of_exec`: at most `2 · nodes · (B + 34) + 10`
when every executed transition costs at most `B`) and the counting lemmas of Level F
(`Algorithm/KL90/SolNorm.lean`). No result of the paper is proved here.

## Level F

* `length_le_of_solExecCall`: every executed request of SOL-NORM from `S` has at most
  `max |S| Lq` generators, `Lq = (n + n²)² + (2n)²` (`solLq`);
* `solSusp_spec`: a suspended state of one level holds the input `S` of the level and a list
  of at most `Lq` generators;
* `solExecResume_bound`: the states and answers of the executed resume transitions are bounded.

## Main results

* `SolW.startTime_mono`: the start bound is monotone in the number of generators;
* `solTime_le`: `solTime C L Z w S ≤ solTimeB C L Z n |S| = 2 (2n² + 1)(solB C L Z n |S| + 34) +
  n² + 50`, with `solB` the start bound at `max |S| Lq` generators plus the resume bound at
  `max |S| Lq` generators, answers of `max (max |S| Lq) n²` generators and centralizer arguments of
  `Lq` generators.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F: sizes along the executed call tree -/

section LevelF

variable {O : MembershipOracle} {n : ℕ}

/-- The request bound of SOL-NORM: `(n + n²)² + (2n)²` (Lemma 9.3′ outputs and centralizers). -/
def solLq (n : ℕ) : ℕ := (n + n * n) * (n + n * n) + (n + n) * (n + n)

/-- **Executed requests** have at most `max |S| Lq` generators. -/
theorem length_le_of_solExecCall {k k' : ℕ} {S r : List (Equiv.Perm (Fin n))}
    (h : GMachine.ExecCall (solCo O) none (fun _ => 2) (solStep O) k S k' r) :
    r.length ≤ max S.length (solLq n) := by
  induction h with
  | root => exact le_max_left _ _
  | child _ hr _ =>
    rw [GMachine.execCalls, callsOf_solCo] at hr
    exact (length_le_of_mem_solCalls _ _ hr).trans (le_max_right _ _)

/-- **Suspended states** of one level from `S`: the state holds `S` and a list of at most `Lq`
generators. -/
theorem solSusp_spec (f : List (Equiv.Perm (Fin n)) → Option (List (Equiv.Perm (Fin n))))
    (S : List (Equiv.Perm (Fin n))) {r : List (Equiv.Perm (Fin n))} {s : SolState n}
    (h : (r, s) ∈ GYield.suspensions (solResume O) f 2 (solStart O S)) :
    SolW.stS s = S ∧ (SolW.stN s).length ≤ solLq n := by
  unfold solStart at h
  by_cases h1 : solvB O S = true
  · rw [ite_eq_left h1, GYield.suspensions_done] at h
    exact absurd h (List.not_mem_nil)
  · rw [ite_eq_right h1] at h
    cases h93 : lemma93 O S with
    | none =>
      rw [h93] at h
      simp only [GYield.suspensions_done] at h
      exact absurd h (List.not_mem_nil)
    | some N =>
      rw [h93] at h
      simp only [GYield.suspensions_succ_call, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h
        exact ⟨rfl, length_lemma93_le h93⟩
      · cases hN : f N with
        | some R =>
          rw [hN] at h
          simp only [solResume, GYield.suspensions_done] at h
          exact absurd h (List.not_mem_nil)
        | none =>
          rw [hN] at h
          simp only [solResume, GYield.suspensions_succ_call, List.mem_cons] at h
          rcases h with h | h
          · obtain ⟨-, rfl⟩ := Prod.mk.inj h
            exact ⟨rfl, by simp [SolW.stN]⟩
          · cases hC : f (centralizerGens O S N) with
            | some R =>
              rw [hC] at h
              simp only [GYield.suspensions_done] at h
              exact absurd h (List.not_mem_nil)
            | none =>
              rw [hC] at h
              simp only [GYield.suspensions_done] at h
              exact absurd h (List.not_mem_nil)

/-- **Executed resume transitions**: the state's input has at most `max |S| Lq` generators, its
list at most `Lq`, and the answer at most `max (max |S| Lq) n²`. -/
theorem solExecResume_bound {k : ℕ} {S r'' : List (Equiv.Perm (Fin n))} {s : SolState n}
    {a : Option (List (Equiv.Perm (Fin n)))}
    (h : GMachine.ExecResume (solCo O) none (fun _ => 2) (solStep O) k S r'' s a) :
    (SolW.stS s).length ≤ max S.length (solLq n) ∧ (SolW.stN s).length ≤ solLq n ∧
      SolW.ansLen a ≤ max (max S.length (solLq n)) (n * n) := by
  obtain ⟨k₁, hc₁, ha⟩ := h.execCall
  obtain ⟨k', r', hc, hs, -⟩ := h
  obtain ⟨hS, hN⟩ := solSusp_spec _ r' hs
  refine ⟨by rw [hS]; exact length_le_of_solExecCall hc, hN, ?_⟩
  have hr'' : r''.length ≤ max S.length (solLq n) := length_le_of_solExecCall hc₁
  subst ha
  cases k₁ with
  | zero => simp [SolW.ansLen]
  | succ k₂ =>
    rw [GMachine.fuelRec_succ]
    cases hR : solStep O (GMachine.fuelRec none (solStep O) k₂) r'' with
    | none => simp [SolW.ansLen]
    | some R =>
      have := length_solStep_le _ r'' R hR
      simp only [SolW.ansLen]
      omega

/-- **Executed start transitions**: their requests have at most `max |S| Lq` generators. -/
theorem length_le_of_solExecStart {k : ℕ} {S r : List (Equiv.Perm (Fin n))}
    (h : GMachine.ExecStart (solCo O) none (fun _ => 2) (solStep O) k S r) :
    r.length ≤ max S.length (solLq n) := by
  obtain ⟨k', hc⟩ := h
  exact length_le_of_solExecCall hc

end LevelF

/-! ### Monotonicity of the transition bounds -/

namespace SolW

variable {O : MembershipOracle} (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O)

/-- `DerivedIterW.time` is monotone in the number of generators. -/
theorem derivedIter_time_mono (n k : ℕ) {a a' : ℕ} (h : a ≤ a') :
    DerivedIterW.time C n a k ≤ DerivedIterW.time C n a' k := by
  unfold DerivedIterW.time DerivedIterW.iterTime
  have := DerivedW.time_mono C n (max_le_max h (le_refl (n * n)))
  have := Nat.mul_le_mul_left k (show DerivedW.time C n (max a (n * n)) + 10 + 2 ≤
    DerivedW.time C n (max a' (n * n)) + 10 + 2 by omega)
  omega

/-- `DerivedIterW.alloc` is monotone in the number of generators. -/
theorem derivedIter_alloc_mono (n k : ℕ) {a a' : ℕ} (h : a ≤ a') :
    DerivedIterW.alloc C n a k ≤ DerivedIterW.alloc C n a' k := by
  unfold DerivedIterW.alloc
  exact Nat.mul_le_mul_left k (DerivedW.alloc_mono C n (max_le_max h (le_refl (n * n))))

/-- `TrivBW.time` is monotone in the number of entries. -/
theorem trivB_time_mono (n : ℕ) {l l' : ℕ} (h : l ≤ l') : TrivBW.time n l ≤ TrivBW.time n l' := by
  unfold TrivBW.time
  have := Nat.mul_le_mul_right n h
  omega

/-- The start bound is monotone in the number of generators. -/
theorem startTime_mono (n : ℕ) {s s' : ℕ} (h : s ≤ s') :
    startTime C L n s ≤ startTime C L n s' := by
  unfold startTime solvTime solvAlloc
  have h1 := derivedIter_time_mono C n (n * n) h
  have h2 := derivedIter_alloc_mono C n (n * n) h
  have h3 := trivB_time_mono n (max_le_max h (le_refl (n * n)))
  have h4 := L.time_mono (le_refl n) h
  omega

/-- The resume bound at given sizes. -/
def resumeB (n s r : ℕ) : ℕ :=
  NormalClosureW.time C n s r + NormalClosureW.alloc C n s r + Z.time n s (solLq n) + 40

/-- The resume bound of a state and an answer within sizes. -/
theorem resumeTime_le {n : ℕ} {st : SolState n} {a : Option (List (Equiv.Perm (Fin n)))}
    {s r : ℕ} (hs : (stS st).length ≤ s) (hN : (stN st).length ≤ solLq n) (ha : ansLen a ≤ r) :
    resumeTime C Z st a ≤ resumeB C Z n s r := by
  unfold resumeTime resumeB
  have h1 := NormalClosureW.time_mono C n hs ha
  have h2 := NormalClosureW.alloc_mono C n hs ha
  have h3 := Z.time_mono (le_refl n) hs hN
  omega

/-- **The uniform transition bound** of SOL-NORM from `s` generators. -/
def solB (n s : ℕ) : ℕ :=
  startTime C L n (max s (solLq n)) + resumeB C Z n (max s (solLq n)) (max (max s (solLq n)) (n * n))

end SolW

/-- **The instruction bound of SOL-NORM** in the degree `n` and the number `s` of generators. -/
def solTimeB {O : MembershipOracle} (C : MembershipCode O) (L : Lemma93Code O)
    (Z : CentralizerCodeW O) (n s : ℕ) : ℕ :=
  2 * (2 * (n * n) + 1) * (SolW.solB C L Z n s + 34) + n * n + 50

/-- **The running time of SOL-NORM on the word RAM** is at most `solTimeB C L Z n |S|`, at every
width. -/
theorem solTime_le {O : MembershipOracle} (C : MembershipCode O) (L : Lemma93Code O)
    (Z : CentralizerCodeW O) (w : ℕ) {n : ℕ} (S : List (Equiv.Perm (Fin n))) :
    SolNormW.solTime C L Z w S ≤ solTimeB C L Z n S.length := by
  have hB := GMachineDriver.time_init_nodes_le_of_exec (SolW.solTrans C L Z n) none
    (solCo_computes (O := O)) w (k := n * n + 1) (r := S) (B := SolW.solB C L Z n S.length)
    (fun r' hr' => by
      show SolW.startTime C L n r'.length ≤ _
      unfold SolW.solB
      have := SolW.startTime_mono C L n (length_le_of_solExecStart hr')
      omega)
    (fun r'' s a hr => by
      show SolW.resumeTime C Z s a ≤ _
      obtain ⟨h1, h2, h3⟩ := solExecResume_bound hr
      unfold SolW.solB
      have := SolW.resumeTime_le C Z h1 h2 h3
      omega)
  have hN := execNodes_solNorm_le (O := O) S
  have hmul : 2 * GMachine.execNodes (solCo O) none (fun _ => 2) (solStep O) (n * n + 1) S *
      (SolW.solB C L Z n S.length + 34) ≤
      2 * (2 * (n * n) + 1) * (SolW.solB C L Z n S.length + 34) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hN)
  unfold SolNormW.solTime SolNormW.solGas solTimeB
  omega

end ShortestVectorLIP.WordRAM.KL90W
