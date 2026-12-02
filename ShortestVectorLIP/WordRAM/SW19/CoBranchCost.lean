import ShortestVectorLIP.WordRAM.SW19.CoApiBranch2
import ShortestVectorLIP.WordRAM.SW19.CoIntCost
import ShortestVectorLIP.Algorithm.SW19.SizesSteps

/-!
# [SW19] on the word RAM: the costs of the branch loop in closed form (M9, W7)

The branch loop of the transitive cases of CL_Diag and CL_Hyper (`BranchStartW`, `BranchResumeW`,
`WordRAM/SW19/CoApiBranch.lean`, `CoApiBranch2.lean`) has explicit instruction and cell bounds:
`AnsGetW` at the ground set, the builder of the procedure, `SerW` on the object `(emb x, Δρ)`,
one `LexCmpW` on the key, and at the end `MergeW` on the answers of least key. This file writes
them as functions of size parameters (the builder's time or cells `b`, the ground set `M`, the tree
size `n` of the object, the key length `κ`, the length `L` of the final list and the sum `G` of its
generator counts plus one), proves their monotonicity and closed forms in the growth class `PolyB`
of `Cost/PolyB.lean`, parametric in the builder, and bounds the parameters at every suspended state
of the loop (`mem_suspensions_branch`). It proves no numbered statement of [SW19] or of the paper.

## Main results

* `BranchCost.time_eq`, `BranchCost.alloc_eq`: `BranchResumeW.time C B st a` and
  `BranchResumeW.alloc C B st a` are `resumeTimeOf` and `resumeAllocOf` of the size parameters
  (proof `rfl`).
* `BranchCost.resumeTimeOf_mono`, `resumeAllocOf_mono` (at a fixed ground set), and the closed forms
  `resumeTimeOf_closed`, `resumeAllocOf_closed`: `≤ b + A (M + n + κ + L + G + 1)^e`;
  `branchStart_time_closed`, `branchStart_alloc_closed`.
* `BranchCost.finalList_length_le`, `finalList_gens_le`, `key_length_le`: the parameters at a
  suspended state `⟨r, bs, j, …⟩` of the loop resumed with the answer to branch `j`: `L ≤ |bs|`,
  `G ≤ |bs| (g + 1)` if every answer to a branch has at most `g` generators, and
  `κ ≤ (M³ + M + 3) · objSize (reqObj r)`.
* **`BranchCost.resume_time_le`, `resume_alloc_le`**: at such a state, the bounds are at most
  `b + A (M + n + (M³ + M + 3) n + |bs| + |bs| (g + 1) + 1)^e` for every `n ≥ objSize (reqObj r)`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

namespace BranchCost

variable {O : MembershipOracle} {i : ℕ}

/-! ### The bounds as functions of size parameters -/

/-- **The instruction bound of one resumption of the branch loop** as a function of the builder's
time `b`, the ground set `M`, the tree size `n` of the object, the key length `κ`, the length `L`
of the final list and the sum `G` of its generator counts plus one. -/
def resumeTimeOf (C : MembershipCode O) (b M n κ L G : ℕ) : ℕ :=
  (AnsGetW.time M + b + SerW.time C M n + 60) + (LexCmpW.time κ + 30) +
    (L * 8 + MergeW.time C M L G + 40) + 80

/-- **The cells of one resumption of the branch loop** as a function of the builder's cells `b`,
the ground set `M`, the tree size `n` of the object, the length `L` of the final list and the sum
`G` of its generator counts plus one. -/
def resumeAllocOf (C : MembershipCode O) (b M n L G : ℕ) : ℕ :=
  (AnsGetW.alloc M + b + SerW.alloc C M n) + (L + 3 + MergeW.alloc C M L G) + 20

/-- **The instruction bound of a resumption** in terms of the size parameters (proof `rfl`). -/
theorem time_eq (C : MembershipCode O) (B : ObjBuilder i) (st : BranchSt) (a : Ans) :
    BranchResumeW.time C B st a =
      resumeTimeOf C (B.time st.r) st.r.deg (Keys.objSize (reqObj st.r))
        (brKey O st.r (BranchResumeW.ansOf st a)).length
        (BranchResumeW.finalList O st a).length
        ((BranchResumeW.finalList O st a).map fun c => c.2.length + 1).sum :=
  rfl

/-- **The cells of a resumption** in terms of the size parameters (proof `rfl`). -/
theorem alloc_eq (C : MembershipCode O) (B : ObjBuilder i) (st : BranchSt) (a : Ans) :
    BranchResumeW.alloc C B st a =
      resumeAllocOf C (B.alloc st.r) st.r.deg (Keys.objSize (reqObj st.r))
        (BranchResumeW.finalList O st a).length
        ((BranchResumeW.finalList O st a).map fun c => c.2.length + 1).sum :=
  rfl

/-! ### Monotonicity -/

/-- `LexCmpW.time` is monotone. -/
theorem lexCmp_time_mono {n n' : ℕ} (h : n ≤ n') : LexCmpW.time n ≤ LexCmpW.time n' := by
  unfold LexCmpW.time
  omega

/-- **The instruction bound of a resumption is monotone** in the builder's time, the tree size, the
key length and the final list, at a fixed ground set. -/
theorem resumeTimeOf_mono (C : MembershipCode O) (M : ℕ) {b b' n n' κ κ' L L' G G' : ℕ}
    (hb : b ≤ b') (hn : n ≤ n') (hκ : κ ≤ κ') (hL : L ≤ L') (hG : G ≤ G') :
    resumeTimeOf C b M n κ L G ≤ resumeTimeOf C b' M n' κ' L' G' := by
  have h1 := SerW.time_mono C M hn
  have h2 := lexCmp_time_mono hκ
  have h3 := MergeW.time_mono C (le_refl M) hL hG
  unfold resumeTimeOf
  have h4 : L * 8 ≤ L' * 8 := Nat.mul_le_mul_right 8 hL
  omega

/-- **The cells of a resumption are monotone** in the builder's cells, the tree size and the final
list, at a fixed ground set. -/
theorem resumeAllocOf_mono (C : MembershipCode O) (M : ℕ) {b b' n n' L L' G G' : ℕ}
    (hb : b ≤ b') (hn : n ≤ n') (hL : L ≤ L') (hG : G ≤ G') :
    resumeAllocOf C b M n L G ≤ resumeAllocOf C b' M n' L' G' := by
  have h1 := SerW.alloc_mono C M hn
  have h3 := MergeW.alloc_mono C (le_refl M) hL hG
  unfold resumeAllocOf
  omega

/-- The builder's time enters additively. -/
theorem resumeTimeOf_eq_add (C : MembershipCode O) (b M n κ L G : ℕ) :
    resumeTimeOf C b M n κ L G = b + resumeTimeOf C 0 M n κ L G := by
  unfold resumeTimeOf
  omega

/-- The builder's cells enter additively. -/
theorem resumeAllocOf_eq_add (C : MembershipCode O) (b M n L G : ℕ) :
    resumeAllocOf C b M n L G = b + resumeAllocOf C 0 M n L G := by
  unfold resumeAllocOf
  omega

/-! ### Closed forms -/

/-- The size of five parameters. -/
abbrev sz5 : SizeFun (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2

theorem sz5_p1 : PolyB sz5 (fun p => p.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p2 : PolyB sz5 (fun p => p.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p3 : PolyB sz5 (fun p => p.2.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p4 : PolyB sz5 (fun p => p.2.2.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega
theorem sz5_p5 : PolyB sz5 (fun p => p.2.2.2.2) := PolyB.of_le_size fun _ => by dsimp only [sz5]; omega

/-- The size of four parameters. -/
abbrev sz4 : SizeFun (ℕ × ℕ × ℕ × ℕ) :=
  fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2

theorem sz4_p1 : PolyB sz4 (fun p => p.1) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega
theorem sz4_p2 : PolyB sz4 (fun p => p.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega
theorem sz4_p3 : PolyB sz4 (fun p => p.2.2.1) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega
theorem sz4_p4 : PolyB sz4 (fun p => p.2.2.2) := PolyB.of_le_size fun _ => by dsimp only [sz4]; omega

/-- **Closed form of the instruction bound of a resumption of the branch loop**: the builder's time
plus a polynomial in the ground set, the tree size of the object, the key length and the final
list (for a fixed membership code `C`). -/
theorem resumeTimeOf_closed (C : MembershipCode O) :
    ∃ A e, ∀ b M n κ L G, resumeTimeOf C b M n κ L G ≤ b + A * (M + n + κ + L + G + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB sz5
      (fun p => resumeTimeOf C 0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    have := sz5_p1; have := sz5_p2; have := sz5_p3; have := sz5_p4; have := sz5_p5
    unfold resumeTimeOf
    fun_prop
  refine ⟨A, e, fun b M n κ L G => ?_⟩
  rw [resumeTimeOf_eq_add]
  exact Nat.add_le_add_left (h (M, n, κ, L, G)) b

/-- **Closed form of the cells of a resumption of the branch loop**: the builder's cells plus a
polynomial in the ground set, the tree size of the object and the final list. -/
theorem resumeAllocOf_closed (C : MembershipCode O) :
    ∃ A e, ∀ b M n L G, resumeAllocOf C b M n L G ≤ b + A * (M + n + L + G + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB sz4
      (fun p => resumeAllocOf C 0 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have := sz4_p1; have := sz4_p2; have := sz4_p3; have := sz4_p4
    unfold resumeAllocOf
    fun_prop
  refine ⟨A, e, fun b M n L G => ?_⟩
  rw [resumeAllocOf_eq_add]
  exact Nat.add_le_add_left (h (M, n, L, G)) b

/-- **Closed form of the instruction bound of the first transition of the branch loop.** -/
theorem branchStart_time_closed : ∃ A e, ∀ M, BranchStartW.time M ≤ A * (M + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun M : ℕ => M) (fun M => MergeNilW.time M + 60) :=
    (ToolClosed.mergeNil_time_polyB ToolClosed.id_polyB).add (PolyB.const 60)
  exact ⟨A, e, h⟩

/-- **Closed form of the cells of the first transition of the branch loop.** -/
theorem branchStart_alloc_closed : ∃ A e, ∀ M, BranchStartW.alloc M ≤ A * (M + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun M : ℕ => M) (fun M => M + 21) :=
    ToolClosed.id_polyB.add (PolyB.const 21)
  exact ⟨A, e, h⟩

/-! ### The parameters at a suspended state of the loop -/

section Susp

variable (O)

/-- The suspended state of the loop waiting for the answer to branch `j`
(`mem_suspensions_branch`). -/
abbrev suspSt (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) (j : ℕ) : BranchSt :=
  ⟨r, bs, j, ((bs.take j).map (branchAns f r)).reverse⟩

/-- The answers before the final selection are the answer to branch `j` and those before it. -/
theorem accOf_suspSt (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) {j : ℕ}
    (hj : j < bs.length) :
    BranchResumeW.accOf (suspSt f r bs j) (f (withD r bs[j])) =
      branchAns f r bs[j] :: ((bs.take j).map (branchAns f r)).reverse :=
  rfl

/-- Every answer before the final selection is the answer to a branch. -/
theorem mem_accOf_suspSt {f : Req → Ans} {r : Req} {bs : List (LCoset r.deg)} {j : ℕ}
    (hj : j < bs.length) {x : LCoset r.deg}
    (hx : x ∈ BranchResumeW.accOf (suspSt f r bs j) (f (withD r bs[j]))) :
    ∃ c ∈ bs, x = branchAns f r c := by
  rw [accOf_suspSt f r bs hj, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨bs[j], List.getElem_mem hj, rfl⟩
  · rw [List.mem_reverse] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact ⟨c, List.mem_of_mem_take hc, rfl⟩

/-- The answers before the final selection: `j + 1 ≤ |bs|` of them. -/
theorem length_accOf_suspSt {f : Req → Ans} {r : Req} {bs : List (LCoset r.deg)} {j : ℕ}
    (hj : j < bs.length) :
    (BranchResumeW.accOf (suspSt f r bs j) (f (withD r bs[j]))).length ≤ bs.length := by
  rw [accOf_suspSt f r bs hj, List.length_cons, List.length_reverse, List.length_map,
    List.length_take]
  omega

/-- **The final list has at most `|bs|` entries.** -/
theorem finalList_length_le {f : Req → Ans} {r : Req} {bs : List (LCoset r.deg)} {j : ℕ}
    (hj : j < bs.length) :
    (BranchResumeW.finalList O (suspSt f r bs j) (f (withD r bs[j]))).length ≤ bs.length := by
  unfold BranchResumeW.finalList
  rw [List.length_reverse]
  exact (ShortestVectorLIP.WordRAM.SW19W.length_minSel_le _).trans (length_accOf_suspSt hj)

/-- **The generators of the final list**: if every answer to a branch has at most `g` generators,
the sum of the generator counts plus one is at most `|bs| (g + 1)`. -/
theorem finalList_gens_le {f : Req → Ans} {r : Req} {bs : List (LCoset r.deg)} {j : ℕ}
    (hj : j < bs.length) {g : ℕ} (hg : ∀ c ∈ bs, (branchAns f r c).2.length ≤ g) :
    ((BranchResumeW.finalList O (suspSt f r bs j) (f (withD r bs[j]))).map
        fun c => c.2.length + 1).sum ≤ bs.length * (g + 1) := by
  have hmem : ∀ x ∈ (BranchResumeW.finalList O (suspSt f r bs j) (f (withD r bs[j]))).map
      (fun c => c.2.length + 1), x ≤ g + 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    unfold BranchResumeW.finalList at hy
    rw [List.mem_reverse] at hy
    obtain ⟨c, hc, rfl⟩ := mem_accOf_suspSt hj (mem_of_mem_minSel hy)
    exact Nat.succ_le_succ (hg c hc)
  have h := List.sum_le_length_nsmul _ (g + 1) hmem
  rw [List.length_map, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (finalList_length_le O hj))

/-- **The key of an answer**: at most `(M³ + M + 3) · objSize (reqObj r)` entries, `M` the ground
set (`length_cform_le`). -/
theorem key_length_le (r : Req) (Λ : LCoset r.deg) :
    (brKey O r Λ).length ≤ (r.deg * r.deg * r.deg + r.deg + 3) * Keys.objSize (reqObj r) :=
  length_cform_le O (reqObj r) Λ

end Susp

/-- **The instruction bound of a resumption at a suspended state of the loop**: the builder's time
plus a polynomial in the ground set `M`, a bound `n` on the tree size of the object, the number of
branches and a bound `g` on the generators of the answers to the branches. -/
theorem resume_time_le (C : MembershipCode O) (B : ObjBuilder i) :
    ∃ A e, ∀ (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) (j : ℕ) (hj : j < bs.length)
      (n g : ℕ), Keys.objSize (reqObj r) ≤ n → (∀ c ∈ bs, (branchAns f r c).2.length ≤ g) →
      BranchResumeW.time C B (suspSt f r bs j) (f (withD r bs[j])) ≤
        B.time r + A * (r.deg + n + (r.deg * r.deg * r.deg + r.deg + 3) * n + bs.length +
          bs.length * (g + 1) + 1) ^ e := by
  obtain ⟨A, e, h⟩ := resumeTimeOf_closed C
  refine ⟨A, e, fun f r bs j hj n g hn hg => ?_⟩
  rw [time_eq]
  refine (h _ _ _ _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left ?_ e)) _)
  have h1 := finalList_length_le O (f := f) hj
  have h2 := finalList_gens_le O hj hg
  have h3 : (brKey O r (BranchResumeW.ansOf (suspSt f r bs j) (f (withD r bs[j])))).length ≤
      (r.deg * r.deg * r.deg + r.deg + 3) * n :=
    (key_length_le O r _).trans (Nat.mul_le_mul_left _ hn)
  dsimp only [suspSt] at h1 h2 h3 hn ⊢
  omega

/-- **The cells of a resumption at a suspended state of the loop**: the builder's cells plus a
polynomial in the ground set `M`, a bound `n` on the tree size of the object, the number of
branches and a bound `g` on the generators of the answers to the branches. -/
theorem resume_alloc_le (C : MembershipCode O) (B : ObjBuilder i) :
    ∃ A e, ∀ (f : Req → Ans) (r : Req) (bs : List (LCoset r.deg)) (j : ℕ) (hj : j < bs.length)
      (n g : ℕ), Keys.objSize (reqObj r) ≤ n → (∀ c ∈ bs, (branchAns f r c).2.length ≤ g) →
      BranchResumeW.alloc C B (suspSt f r bs j) (f (withD r bs[j])) ≤
        B.alloc r + A * (r.deg + n + bs.length + bs.length * (g + 1) + 1) ^ e := by
  obtain ⟨A, e, h⟩ := resumeAllocOf_closed C
  refine ⟨A, e, fun f r bs j hj n g hn hg => ?_⟩
  rw [alloc_eq]
  refine (h _ _ _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left ?_ e)) _)
  have h1 := finalList_length_le O (f := f) hj
  have h2 := finalList_gens_le O hj hg
  dsimp only [suspSt] at h1 h2 hn ⊢
  omega

end BranchCost

end ShortestVectorLIP.WordRAM.SW19W
