import ShortestVectorLIP.WordRAM.MV13.LevelF

/-!
# [MV13] on the word RAM, VI: the loop of `RankReduce` by iterations

The integer loop `MV13W.rrLoopI` of `RankReduce` ([MV13, Algorithm 2]) has a fuel; the word-RAM
program runs it as a `while` loop instead, whose `j`-th state is `rrIter j`. The run with fuel `F`
that makes `L < F` oracle calls (`rrTargetsI`, by Lemma 4.7 of [MV13]) is exactly `L` successful
iterations followed by one failing test (`rrLoopI_iter`, `rrTest_iter_of_lt`,
`rrTest_iter_last`), so the `while` loop computes the same output. Along the iterations the
pointers stay ordered and bounded and the current vector never grows (`rrIter_bounds`). It proves no
numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open ShortestVectorLIP.MV13

variable {m : ℕ}

/-- The state `(lo, hi, x)` of the loop of `RankReduce` after `j` iterations from `s₀`. -/
def rrIter (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) (c : ℤ)
    (s₀ : ℤ × ℤ × (Fin m → ℤ)) : ℕ → ℤ × ℤ × (Fin m → ℤ)
  | 0 => s₀
  | j + 1 => rrNext cvp t bn c (rrIter cvp t bn c s₀ j).1 (rrIter cvp t bn c s₀ j).2.1
      (rrIter cvp t bn c s₀ j).2.2

section Iter

variable {cvp : (Fin m → ℤ) → (Fin m → ℤ)} {t bn : Fin m → ℤ} {c D d : ℤ}

/-- One more step of the integral `RankReduce` loop. -/
theorem rrLoopI_succ (f : ℕ) (lo hi : ℤ) (x : Fin m → ℤ) :
    rrLoopI cvp t bn c D d (f + 1) lo hi x =
      if rrTest c D d lo hi x then
        rrLoopI cvp t bn c D d f (rrNext cvp t bn c lo hi x).1 (rrNext cvp t bn c lo hi x).2.1
          (rrNext cvp t bn c lo hi x).2.2
      else x := rfl

/-- One more step of the targets of the integral `RankReduce` loop. -/
theorem rrTargetsI_succ (f : ℕ) (lo hi : ℤ) (x : Fin m → ℤ) :
    rrTargetsI cvp t bn c D d (f + 1) lo hi x =
      if rrTest c D d lo hi x then
        (t + rrChooseI c lo hi • bn) :: rrTargetsI cvp t bn c D d f
          (rrNext cvp t bn c lo hi x).1 (rrNext cvp t bn c lo hi x).2.1
          (rrNext cvp t bn c lo hi x).2.2
      else [] := rfl

/-- **The loop by iterations.** If the run with fuel `F` from `s₀` makes `L < F` oracle calls,
then for `j ≤ L` the run from the `j`-th state with fuel `F − j` has the same output, and its
calls are those of the whole run after the first `j`. -/
theorem rrLoopI_iter {F L : ℕ} {s₀ : ℤ × ℤ × (Fin m → ℤ)}
    (hL : (rrTargetsI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2).length = L) (hLF : L < F) :
    ∀ j ≤ L,
      rrLoopI cvp t bn c D d (F - j) (rrIter cvp t bn c s₀ j).1 (rrIter cvp t bn c s₀ j).2.1
          (rrIter cvp t bn c s₀ j).2.2 = rrLoopI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2 ∧
      rrTargetsI cvp t bn c D d (F - j) (rrIter cvp t bn c s₀ j).1 (rrIter cvp t bn c s₀ j).2.1
          (rrIter cvp t bn c s₀ j).2.2 =
        (rrTargetsI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2).drop j := by
  intro j
  induction j with
  | zero => intro _; simp [rrIter]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    set s := rrIter cvp t bn c s₀ j with hs
    obtain ⟨f, hf⟩ : ∃ f, F - j = f + 1 := ⟨F - j - 1, by omega⟩
    rw [hf] at h1 h2
    have hlen : (rrTargetsI cvp t bn c D d (f + 1) s.1 s.2.1 s.2.2).length = L - j := by
      rw [h2, List.length_drop, hL]
    have htest : rrTest c D d s.1 s.2.1 s.2.2 := by
      by_contra hn
      rw [rrTargetsI_succ, ite_eq_right hn] at hlen
      simp at hlen
      omega
    have hF' : F - (j + 1) = f := by omega
    rw [hF']
    refine ⟨?_, ?_⟩
    · rw [← h1, rrLoopI_succ, ite_eq_left htest]
      rfl
    · rw [rrTargetsI_succ, ite_eq_left htest] at h2
      have h3 := congrArg List.tail h2
      rw [List.tail_cons, List.tail_drop] at h3
      rw [← h3]
      rfl

/-- **Before the last iteration the test holds.** -/
theorem rrTest_iter_of_lt {F L : ℕ} {s₀ : ℤ × ℤ × (Fin m → ℤ)}
    (hL : (rrTargetsI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2).length = L) (hLF : L < F) {j : ℕ}
    (hj : j < L) :
    rrTest c D d (rrIter cvp t bn c s₀ j).1 (rrIter cvp t bn c s₀ j).2.1
        (rrIter cvp t bn c s₀ j).2.2 ∧
      t + rrChooseI c (rrIter cvp t bn c s₀ j).1 (rrIter cvp t bn c s₀ j).2.1 • bn ∈
        rrTargetsI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2 := by
  obtain ⟨-, h2⟩ := rrLoopI_iter hL hLF j hj.le
  set s := rrIter cvp t bn c s₀ j with hs
  obtain ⟨f, hf⟩ : ∃ f, F - j = f + 1 := ⟨F - j - 1, by omega⟩
  rw [hf] at h2
  have hlen : (rrTargetsI cvp t bn c D d (f + 1) s.1 s.2.1 s.2.2).length = L - j := by
    rw [h2, List.length_drop, hL]
  have htest : rrTest c D d s.1 s.2.1 s.2.2 := by
    by_contra hn
    rw [rrTargetsI_succ, ite_eq_right hn] at hlen
    simp at hlen
    omega
  refine ⟨htest, ?_⟩
  rw [rrTargetsI_succ, ite_eq_left htest] at h2
  have : t + rrChooseI c s.1 s.2.1 • bn ∈
      (rrTargetsI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2).drop j := by
    rw [← h2]; exact List.mem_cons_self
  exact List.mem_of_mem_drop this

/-- **At the last iteration the test fails, and the output is the current vector.** -/
theorem rrTest_iter_last {F L : ℕ} {s₀ : ℤ × ℤ × (Fin m → ℤ)}
    (hL : (rrTargetsI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2).length = L) (hLF : L < F) :
    ¬ rrTest c D d (rrIter cvp t bn c s₀ L).1 (rrIter cvp t bn c s₀ L).2.1
        (rrIter cvp t bn c s₀ L).2.2 ∧
      rrLoopI cvp t bn c D d F s₀.1 s₀.2.1 s₀.2.2 = (rrIter cvp t bn c s₀ L).2.2 := by
  obtain ⟨h1, h2⟩ := rrLoopI_iter hL hLF L le_rfl
  set s := rrIter cvp t bn c s₀ L with hs
  obtain ⟨f, hf⟩ : ∃ f, F - L = f + 1 := ⟨F - L - 1, by omega⟩
  rw [hf] at h1 h2
  have hlen : (rrTargetsI cvp t bn c D d (f + 1) s.1 s.2.1 s.2.2).length = 0 := by
    rw [h2, List.length_drop, hL, Nat.sub_self]
  have htest : ¬ rrTest c D d s.1 s.2.1 s.2.2 := by
    intro h
    rw [rrTargetsI_succ, ite_eq_left h] at hlen
    simp at hlen
  refine ⟨htest, ?_⟩
  rw [← h1, rrLoopI_succ, ite_eq_right htest]

/-- **The iterations keep the pointers ordered and bounded and never lengthen the vector.** -/
theorem rrIter_bounds (s₀ : ℤ × ℤ × (Fin m → ℤ)) (h₀ : s₀.1 < s₀.2.1) :
    ∀ j, (rrIter cvp t bn c s₀ j).1 < (rrIter cvp t bn c s₀ j).2.1 ∧
      |(rrIter cvp t bn c s₀ j).1| ≤ |s₀.1| + j ∧ |(rrIter cvp t bn c s₀ j).2.1| ≤ |s₀.2.1| + j ∧
      (rrIter cvp t bn c s₀ j).2.2 ⬝ᵥ (rrIter cvp t bn c s₀ j).2.2 ≤ s₀.2.2 ⬝ᵥ s₀.2.2 := by
  intro j
  induction j with
  | zero => simp [rrIter, h₀]
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set s := rrIter cvp t bn c s₀ j with hs
    show (rrNext cvp t bn c s.1 s.2.1 s.2.2).1 < (rrNext cvp t bn c s.1 s.2.1 s.2.2).2.1 ∧
      |(rrNext cvp t bn c s.1 s.2.1 s.2.2).1| ≤ |s₀.1| + ↑(j + 1) ∧
      |(rrNext cvp t bn c s.1 s.2.1 s.2.2).2.1| ≤ |s₀.2.1| + ↑(j + 1) ∧
      (rrNext cvp t bn c s.1 s.2.1 s.2.2).2.2 ⬝ᵥ (rrNext cvp t bn c s.1 s.2.1 s.2.2).2.2 ≤
        s₀.2.2 ⬝ᵥ s₀.2.2
    unfold rrNext
    simp only
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs
      · omega
      · have := abs_sub (s.1) 1
        rw [abs_one] at this
        omega
    · split_ifs
      · have := abs_add_le (s.2.1) 1
        rw [abs_one] at this
        omega
      · omega
    · split_ifs with h
      · omega
      · omega

end Iter

end ShortestVectorLIP.WordRAM.MV13W
