import ShortestVectorLIP.WordRAM.KL90.RepW6

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the search for a subgroup of index `t`

Word-RAM (Level W) refinement of the natural-action search `pickIdx O s t (searchCands O T s)` of
`Algorithm/KL90/RepSearch.lean`, for `s = |⟨T⟩|` (`PermGroup.order O T`): the comparison of `s`
with `80 p³`, then one search loop over the candidates, the pairs of elements of `⟨T⟩` (brute
force, `s ≤ 80 p³`) or the joins of two three-point stabilizers (Kantor's search), each tested by
`s / |⟨H⟩| = t` (`IdxTestW`). No result of the paper is proved here.

## Level F

* `searchCands_of_le`, `searchCands_of_not_le`, `length_searchCands_of_not_le`: the two branches;
* `searchIdxP`, `pickIdx_eq_find?_range`: the search through the indices of the candidates;
* `length_getD_searchCands_le`: a candidate has at most `2 p² + 2` generators.

## Program

* `SearchW C` (`32 + KB C` registers, `KB C = 48 + AltDegW.K C`; own registers below `32`, the
  bignum routines, `ElementsW`, `BruteCandW`, `KantorCandW` and `IdxTestW` in one bank at `32`):
  `80 p³` as a word and as a block (`NatOfWord`), the comparison with `s` (`NatCmp`); brute force:
  the elements (`ElementsW`, cap `80 p³`) and the bound `|E|²`; Kantor: `p², p³, p⁴` and the bound
  `p⁵`; then the loop over `k` below the bound: unless found, candidate `k` (`BruteCandW` or
  `KantorCandW`) and the index test (`IdxTestW`), recording the candidate on success. The frontier
  is never reset; after success the body is skipped.
  **`fnd = 1` iff `pickIdx O s t (searchCands O T s)` is `some H`, and then `res` points to `H`.**
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section SearchLevelF

variable (O : MembershipOracle) {p : ℕ}

/-- The brute-force branch of the candidates. -/
theorem searchCands_of_le (T : List (Equiv.Perm (Fin p))) {s : ℕ} (h : s ≤ 80 * p ^ 3) :
    searchCands O T s = bruteCands T (80 * p ^ 3) := by
  unfold searchCands
  rw [ite_eq_left h]

/-- The branch of Kantor's search. -/
theorem searchCands_of_not_le (T : List (Equiv.Perm (Fin p))) {s : ℕ} (h : ¬s ≤ 80 * p ^ 3)
    (hp : 0 < p) : searchCands O T s = kantorCands O T ⟨0, hp⟩ := by
  unfold searchCands
  rw [ite_eq_right h, dite_eq_left hp]

/-- The number of candidates of Kantor's branch: `p⁵` (also for `p = 0`). -/
theorem length_searchCands_of_not_le (T : List (Equiv.Perm (Fin p))) {s : ℕ}
    (h : ¬s ≤ 80 * p ^ 3) : (searchCands O T s).length = p * (p * (p * (p * p))) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · unfold searchCands
    rw [ite_eq_right h, dite_eq_right (lt_irrefl 0)]
    rfl
  · rw [searchCands_of_not_le O T h hp, length_kantorCands]

/-- The test of the search at the index `k`. -/
def searchIdxP (s t : ℕ) (cands : List (List (Equiv.Perm (Fin p)))) (k : ℕ) : Bool :=
  s / PermGroup.order O (cands.getD k []) == t

/-- **The search through the indices of the candidates.** -/
theorem pickIdx_eq_find?_range (s t : ℕ) (cands : List (List (Equiv.Perm (Fin p)))) :
    pickIdx O s t cands =
      ((List.range cands.length).find? (searchIdxP O s t cands)).map (fun k => cands.getD k []) :=
  find?_eq_range [] _ cands

/-- A candidate has at most `2 p² + 2` generators. -/
theorem length_getD_searchCands_le (T : List (Equiv.Perm (Fin p))) (s k : ℕ)
    (hk : k < (searchCands O T s).length) :
    ((searchCands O T s).getD k []).length ≤ p * p + p * p + 2 := by
  by_cases h : s ≤ 80 * p ^ 3
  · rw [searchCands_of_le O T h] at hk ⊢
    rw [length_bruteCands] at hk
    rw [getD_bruteCands T _ k hk]
    simp only [List.length_cons, List.length_nil]
    omega
  · have hl := length_searchCands_of_not_le O T h
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp; rw [hl] at hk; simp at hk
      · exact hp
    rw [searchCands_of_not_le O T h hp] at hk ⊢
    rw [length_kantorCands] at hk
    obtain ⟨βs₁, βs₂, -, -, hget⟩ := getD_kantorCands O T ⟨0, hp⟩ k hk
    rw [hget, List.length_append]
    have h₁ := RemRadF.length_perms_pstabChain_le O T βs₁
    have h₂ := RemRadF.length_perms_pstabChain_le O T βs₂
    omega

end SearchLevelF

/-! ### `SearchW` -/

namespace SearchW

variable {O : MembershipOracle}

/-- The index test is monotone in the number of generators. -/
theorem idx_time_mono (C : MembershipCode O) (N : ℕ) {h h' : ℕ} (hh : h ≤ h') :
    IdxTestW.time C N h ≤ IdxTestW.time C N h' := by
  unfold IdxTestW.time OrderW.time
  have := OrderW.prune_time_mono C N hh
  omega

/-- The cells of the index test are monotone in the number of generators. -/
theorem idx_alloc_mono (C : MembershipCode O) (N : ℕ) {h h' : ℕ} (hh : h ≤ h') :
    IdxTestW.alloc C N h ≤ IdxTestW.alloc C N h' := by
  unfold IdxTestW.alloc OrderW.alloc
  have := OrderW.prune_alloc_mono C N hh
  omega

/-- The size of the shared bank: the layout of the index test. -/
abbrev KB (C : MembershipCode O) : ℕ := 48 + AltDegW.K C

/-- The shared bank: register `j` is register `32 + j`. -/
def xb (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem xb_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) : (xb C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [xb] at this; exact Fin.ext (by omega)

theorem xb_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) (i : Fin (32 + KB C))
    (hi : i.val < 32) : xb C hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [xb] at this; omega

theorem le10 (C : MembershipCode O) : 10 ≤ KB C := by unfold KB; omega

theorem le12 (C : MembershipCode O) : 12 ≤ KB C := by unfold KB; omega

theorem leE (C : MembershipCode O) : 16 + ElementsW.bk ≤ KB C := by
  have h : ActOrbitW.bk elemActCode permEqCode = 17 := rfl
  unfold KB AltDegW.K ElementsW.bk ElementsW.ob
  omega

theorem leK (C : MembershipCode O) : 16 + CtSubW.bk C ≤ KB C := by
  unfold KB AltDegW.K CtSubW.bk
  omega

/-- `NatOfWord` in the bank. -/
abbrev wb (C : MembershipCode O) : Fin 10 → Fin (32 + KB C) := xb C (le10 C)
/-- `NatCmp` and `BruteCandW` in the bank. -/
abbrev cb (C : MembershipCode O) : Fin 12 → Fin (32 + KB C) := xb C (le12 C)
/-- `ElementsW` in the bank. -/
abbrev eb (C : MembershipCode O) : Fin (16 + ElementsW.bk) → Fin (32 + KB C) := xb C (leE C)
/-- `KantorCandW` in the bank. -/
abbrev kb (C : MembershipCode O) : Fin (16 + CtSubW.bk C) → Fin (32 + KB C) := xb C (leK C)
/-- `IdxTestW` in the bank. -/
abbrev ib (C : MembershipCode O) : Fin (48 + AltDegW.K C) → Fin (32 + KB C) := xb C le_rfl

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `T` (`PermListAt`; preserved). -/
abbrev pT : Fin (32 + KB C) := ⟨0, by omega⟩
/-- Input: the degree `p` (preserved). -/
abbrev nn : Fin (32 + KB C) := ⟨1, by omega⟩
/-- Input: the address of the block of `s` (preserved). -/
abbrev pS : Fin (32 + KB C) := ⟨2, by omega⟩
/-- Input: the index `t` (preserved). -/
abbrev tt : Fin (32 + KB C) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + KB C) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + KB C) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + KB C) := ⟨6, by omega⟩
/-- Output: `1` if a candidate was found. -/
abbrev fnd : Fin (32 + KB C) := ⟨7, by omega⟩
/-- Output: the address of the candidate found. -/
abbrev res : Fin (32 + KB C) := ⟨8, by omega⟩
/-- The loop index. -/
abbrev kk : Fin (32 + KB C) := ⟨9, by omega⟩
/-- The number of candidates. -/
abbrev lim : Fin (32 + KB C) := ⟨10, by omega⟩
/-- The branch: `0` for the brute force, `1` for Kantor's search. -/
abbrev md : Fin (32 + KB C) := ⟨11, by omega⟩
/-- The address of the elements (brute force). -/
abbrev pE : Fin (32 + KB C) := ⟨12, by omega⟩
/-- The number of elements (brute force). -/
abbrev ln : Fin (32 + KB C) := ⟨13, by omega⟩
/-- `p⁴` (Kantor). -/
abbrev pw4 : Fin (32 + KB C) := ⟨14, by omega⟩
/-- `p³` (Kantor). -/
abbrev pw3 : Fin (32 + KB C) := ⟨15, by omega⟩
/-- `p²` (Kantor). -/
abbrev pw2 : Fin (32 + KB C) := ⟨16, by omega⟩
/-- The address of the current candidate. -/
abbrev u : Fin (32 + KB C) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev sc : Fin (32 + KB C) := ⟨18, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + KB C) := ⟨19, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + KB C) := ⟨20, by omega⟩
/-- `80 p³`. -/
abbrev c80 : Fin (32 + KB C) := ⟨21, by omega⟩
/-- The address of the block of `80 p³`. -/
abbrev v : Fin (32 + KB C) := ⟨22, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + KB C) := ⟨23, by omega⟩

/-- Bank register `NatOfWord.vv`. -/
abbrev wV : Fin (32 + KB C) := ⟨32, by unfold KB; omega⟩
/-- Bank register `NatOfWord.beta`. -/
abbrev wB : Fin (32 + KB C) := ⟨33, by unfold KB; omega⟩
/-- Bank register `NatOfWord.frontier`. -/
abbrev wF : Fin (32 + KB C) := ⟨34, by unfold KB; omega⟩
/-- Bank register `NatOfWord.res`. -/
abbrev wR : Fin (32 + KB C) := ⟨35, by unfold KB; omega⟩
/-- Bank register `NatCmp.pa`. -/
abbrev cA : Fin (32 + KB C) := ⟨32, by unfold KB; omega⟩
/-- Bank register `NatCmp.pb`. -/
abbrev cB : Fin (32 + KB C) := ⟨33, by unfold KB; omega⟩
/-- Bank register `NatCmp.ord`. -/
abbrev cO : Fin (32 + KB C) := ⟨36, by unfold KB; omega⟩
/-- Bank register `ElementsW.pS`. -/
abbrev eS : Fin (32 + KB C) := ⟨32, by unfold KB; omega⟩
/-- Bank register `ElementsW.nn`. -/
abbrev eN : Fin (32 + KB C) := ⟨34, by unfold KB; omega⟩
/-- Bank register `ElementsW.kf`. -/
abbrev eK : Fin (32 + KB C) := ⟨35, by unfold KB; omega⟩
/-- Bank register `ElementsW.beta`. -/
abbrev eB : Fin (32 + KB C) := ⟨36, by unfold KB; omega⟩
/-- Bank register `ElementsW.half`. -/
abbrev eH : Fin (32 + KB C) := ⟨37, by unfold KB; omega⟩
/-- Bank register `ElementsW.frontier`. -/
abbrev eF : Fin (32 + KB C) := ⟨38, by unfold KB; omega⟩
/-- Bank register `ElementsW.res`. -/
abbrev eR : Fin (32 + KB C) := ⟨39, by unfold KB; omega⟩
/-- Bank register `BruteCandW.pE`. -/
abbrev bE : Fin (32 + KB C) := ⟨32, by unfold KB; omega⟩
/-- Bank register `BruteCandW.le`. -/
abbrev bL : Fin (32 + KB C) := ⟨33, by unfold KB; omega⟩
/-- Bank register `BruteCandW.kk`. -/
abbrev bK : Fin (32 + KB C) := ⟨34, by unfold KB; omega⟩
/-- Bank register `BruteCandW.frontier`. -/
abbrev bF : Fin (32 + KB C) := ⟨35, by unfold KB; omega⟩
/-- Bank register `BruteCandW.res`. -/
abbrev bR : Fin (32 + KB C) := ⟨36, by unfold KB; omega⟩
/-- Bank register `KantorCandW.pT`. -/
abbrev zT : Fin (32 + KB C) := ⟨32, by unfold KB; omega⟩
/-- Bank register `KantorCandW.nn`. -/
abbrev zN : Fin (32 + KB C) := ⟨33, by unfold KB; omega⟩
/-- Bank register `KantorCandW.beta`. -/
abbrev zB : Fin (32 + KB C) := ⟨34, by unfold KB; omega⟩
/-- Bank register `KantorCandW.half`. -/
abbrev zH : Fin (32 + KB C) := ⟨35, by unfold KB; omega⟩
/-- Bank register `KantorCandW.frontier`. -/
abbrev zF : Fin (32 + KB C) := ⟨36, by unfold KB; omega⟩
/-- Bank register `KantorCandW.res`. -/
abbrev zR : Fin (32 + KB C) := ⟨37, by unfold KB; omega⟩
/-- Bank register `KantorCandW.kk`. -/
abbrev zK : Fin (32 + KB C) := ⟨38, by unfold KB; omega⟩
/-- Bank register `KantorCandW.pw4`. -/
abbrev z4 : Fin (32 + KB C) := ⟨39, by unfold KB; omega⟩
/-- Bank register `KantorCandW.pw3`. -/
abbrev z3 : Fin (32 + KB C) := ⟨40, by unfold KB; omega⟩
/-- Bank register `KantorCandW.pw2`. -/
abbrev z2 : Fin (32 + KB C) := ⟨41, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.pX`. -/
abbrev iX : Fin (32 + KB C) := ⟨32, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.nn`. -/
abbrev iN : Fin (32 + KB C) := ⟨34, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.beta`. -/
abbrev iB : Fin (32 + KB C) := ⟨35, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.half`. -/
abbrev iH : Fin (32 + KB C) := ⟨36, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.frontier`. -/
abbrev iF : Fin (32 + KB C) := ⟨37, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.tdeg`. -/
abbrev iT : Fin (32 + KB C) := ⟨39, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.pA`. -/
abbrev iA : Fin (32 + KB C) := ⟨40, by unfold KB; omega⟩
/-- Bank register `IsAltTestW.ord`. -/
abbrev iO : Fin (32 + KB C) := ⟨46, by unfold KB; omega⟩

end Regs

/-- `NatOfWord` in its bank. -/
def wordCode (C : MembershipCode O) : Code .standard (32 + KB C) := NatOfWord.program.rename (wb C)

/-- `NatCmp` in its bank. -/
def cmpCode (C : MembershipCode O) : Code .standard (32 + KB C) := NatCmp.program.rename (cb C)

/-- `ElementsW` in its bank. -/
def elemCode (C : MembershipCode O) : Code .standard (32 + KB C) :=
  ElementsW.program.rename (eb C)

/-- `BruteCandW` in its bank. -/
def bruteCode (C : MembershipCode O) : Code .standard (32 + KB C) :=
  BruteCandW.program.rename (cb C)

/-- `KantorCandW` in its bank. -/
def kantorCode (C : MembershipCode O) : Code .standard (32 + KB C) :=
  (KantorCandW.program C).rename (kb C)

/-- `IdxTestW` in its bank. -/
def idxCode (C : MembershipCode O) : Code .standard (32 + KB C) :=
  (IdxTestW.program C).rename (ib C)

/-- The constants, `80 p³` as a word and as a block, and its comparison with `s` (in `sc`). -/
def setup (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  one ← #1; zero ← #0; two ← #2; fnd ← #0; res ← #0; kk ← #0;
  c80 ← nn * nn; c80 ← c80 * nn; sc ← #80; c80 ← c80 * sc;
  wV ← c80; wB ← beta; wF ← frontier; ⟪wordCode C⟫; v ← wR; frontier ← wF;
  cA ← pS; cB ← v; ⟪cmpCode C⟫; sc ← cO ]

/-- The brute force: the elements (cap `80 p³`) and the number `|E|²` of candidates. -/
def bruteSetup (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  md ← #0; eS ← pT; eN ← nn; eK ← c80; eB ← beta; eH ← half; eF ← frontier; ⟪elemCode C⟫;
  pE ← eR; frontier ← eF; ln ← *pE; lim ← ln * ln ]

/-- Kantor's search: `p², p³, p⁴` and the number `p⁵` of candidates. -/
def kantorSetup (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  md ← #1; pw2 ← nn * nn; pw3 ← nn * pw2; pw4 ← nn * pw3; lim ← nn * pw4 ]

/-- Candidate `kk` (address in `u`). -/
def candCode (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  if md = zero then [
    bE ← pE; bL ← ln; bK ← kk; bF ← frontier; ⟪bruteCode C⟫; u ← bR; frontier ← bF ]
  else [
    zT ← pT; zN ← nn; zB ← beta; zH ← half; zF ← frontier; zK ← kk; z4 ← pw4; z3 ← pw3;
    z2 ← pw2; ⟪kantorCode C⟫; u ← zR; frontier ← zF ] ]

/-- The index test of the candidate at `u`; on success `fnd ← 1` and `res ← u`. -/
def testCode (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  iX ← u; iN ← nn; iB ← beta; iH ← half; iF ← frontier; iA ← pS; iT ← tt; ⟪idxCode C⟫;
  frontier ← iF; sc ← iO;
  if sc = one then [ fnd ← one; res ← u ] else [ sc ← sc ] ]

/-- One candidate, unless found. -/
def body (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  if fnd = zero then [ ⟪candCode C⟫; ⟪testCode C⟫ ] else [ sc ← sc ];
  kk ← kk + one ]

/-- All candidates. -/
def loop (C : MembershipCode O) : Code .standard (32 + KB C) := .loop (.lt kk lim) (body C)

/-- **The search for a subgroup of index `t`.** -/
def program (C : MembershipCode O) : Code .standard (32 + KB C) := ram[
  ⟪setup C⟫; if sc < two then [ ⟪bruteSetup C⟫ ] else [ ⟪kantorSetup C⟫ ]; ⟪loop C⟫ ]

/-! #### Costs -/

/-- The words computed (all products below one word). -/
def wordsB (p : ℕ) : ℕ :=
  80 + p * p + p * p * p + p * p * p * 80 + p * (p * p) + p * (p * (p * p)) +
    p * (p * (p * (p * p)))

/-- The instruction bound of the setup. -/
def setupT (p : ℕ) : ℕ := NatOfWord.time 3 + NatCmp.time (p * p + 1) 3 + 40

/-- The cells of one candidate. -/
def candA (C : MembershipCode O) (p a : ℕ) : ℕ := 3 + KantorCandW.alloc C p a

/-- The instruction bound of one candidate. -/
def candT (C : MembershipCode O) (p a : ℕ) : ℕ := KantorCandW.time C p a + 40

/-- The instruction bound of one index test. -/
def testT (C : MembershipCode O) (p : ℕ) : ℕ := IdxTestW.time C p (p * p + p * p + 2) + 30

/-- The cells of one iteration. -/
def iterA (C : MembershipCode O) (p a : ℕ) : ℕ :=
  candA C p a + IdxTestW.alloc C p (p * p + p * p + 2)

/-- The instruction bound of one iteration. -/
def iterT (C : MembershipCode O) (p a : ℕ) : ℕ := candT C p a + testT C p + 10

/-- A bound on the number of candidates, for degree `p` and `a` generators. -/
def limB (p a : ℕ) : ℕ :=
  ElementsW.lenB a (p * p * p * 80) * ElementsW.lenB a (p * p * p * 80) +
    p * (p * (p * (p * p)))

/-- **The instruction bound** for degree `p` and `a` generators. -/
def time (C : MembershipCode O) (p a : ℕ) : ℕ :=
  setupT p + ElementsW.time p a (p * p * p * 80) + limB p a * (iterT C p a + 2) + 30

/-- **The cells used** for degree `p` and `a` generators. -/
def alloc (C : MembershipCode O) (p a : ℕ) : ℕ :=
  wordsB p + NatOfWord.alloc 3 + ElementsW.alloc p a (p * p * p * 80) + limB p a * iterA C p a

/-! #### The setup -/

set_option maxHeartbeats 4000000 in
/-- **The setup**: `sc` holds the comparison of `s` with `80 p³`. -/
theorem setup_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C))
    {p f s : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = p) (hbeta : x.regs beta = radix w)
    (hs : Holds w x.mem (x.regs pS) s) (hse : blockEnd w (x.regs pS) s ≤ f)
    (hsd : digitLen w s ≤ p * p + 1) (hfit : Fits w (f + wordsB p + NatOfWord.alloc 3)) :
    ∃ y, ExecWithin w (setup C) x y (setupT p) ∧
      y.regs sc = (if s < p * p * p * 80 then 0 else if s = p * p * p * 80 then 1 else 2) ∧
      y.regs c80 = p * p * p * 80 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧
      y.regs fnd = 0 ∧ y.regs kk = 0 ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + NatOfWord.alloc 3 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 6 → y.regs q = x.regs q := by
  have hWA : NatOfWord.alloc 3 = 4 := rfl
  have f1 : Fits w 1 := fits_one (by omega)
  have f0 : Fits w 0 := fits_zero w
  have f2 : Fits w 2 := hfit.of_le (by omega)
  have f80 : Fits w 80 := hfit.of_le (by unfold wordsB; omega)
  have fpp : Fits w (p * p) := hfit.of_le (by unfold wordsB; omega)
  have fppp : Fits w (p * p * p) := hfit.of_le (by unfold wordsB; omega)
  have fc : Fits w (p * p * p * 80) := hfit.of_le (by unfold wordsB; omega)
  have hl3 := digitLen_le_three hw fc
  unfold setup
  wram_exec [hn, hf, hbeta]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hv₁ : y₁.regs (wb C NatOfWord.vv) = p * p * p * 80 := by
    show y₁.regs wV = _; subst hy₁; wram_simp
  wram_call (NatOfWord.exec hw (y₁.comap (wb C)) (f := f)
      (by show y₁.regs wB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs wF = f; subst hy₁; wram_simp [hf])
      (by show Fits w (y₁.regs (wb C NatOfWord.vv)); rw [hv₁]; exact fc)
      (by show Fits w (f + NatOfWord.alloc (digitLen w (y₁.regs (wb C NatOfWord.vv))))
          rw [hv₁]; exact hfit.of_le (by unfold NatOfWord.alloc at *; omega)))
    renamed (xb_injective C _) with y₂ ⟨⟨hres₂, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  rw [hv₁] at hhold₂ hend₂ hhi₂
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => xb_ne C _ j q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs wF = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs wR = f := hres₂
  have hend₂' : blockEnd w f (p * p * p * 80) ≤ F₂ := by rw [← hF₂]; exact hend₂
  have hhi₂' : F₂ ≤ f + NatOfWord.alloc (digitLen w (p * p * p * 80)) := by
    rw [← hF₂]; exact hhi₂
  have hlo₂ : f ≤ F₂ := by unfold blockEnd at hend₂'; omega
  have y₂pS : y₂.regs pS = x.regs pS := by rw [k₂ pS (by simp)]; subst hy₁; wram_simp
  wram_exec [hres₂', hF₂, y₂pS]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NatCmp.exec hw (y₃.comap (cb C)) (A := s) (B := p * p * p * 80)
      (by show Holds w y₃.mem (y₃.regs cA) s; rw [em₃]; subst hy₃; wram_simp
          exact hs.of_eqOn fun c _ hc => by rw [hmem₂ c (by omega), em₁])
      (by show Holds w y₃.mem (y₃.regs cB) _; rw [em₃]; subst hy₃; wram_simp; exact hhold₂)
      (by show Fits w (blockEnd w (y₃.regs cA) s); subst hy₃; wram_simp
          exact hfit.of_le (by omega))
      (by show Fits w (blockEnd w (y₃.regs cB) _); subst hy₃; wram_simp
          exact hfit.of_le (by unfold NatOfWord.alloc at hhi₂'; omega)))
    renamed (xb_injective C _) with y₄ ⟨⟨hord₄, hmem₄, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => xb_ne C _ j q hq
  have hord₄' : y₄.regs cO = (if s < p * p * p * 80 then 0 else if s = p * p * p * 80 then 1
      else 2) := hord₄
  have hWT : NatOfWord.time (digitLen w (p * p * p * 80)) ≤ NatOfWord.time 3 := by
    unfold NatOfWord.time; omega
  have hCT : NatCmp.time (digitLen w s) (digitLen w (p * p * p * 80)) ≤
      NatCmp.time (p * p + 1) 3 := by unfold NatCmp.time; omega
  have back : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 →
      q.val ≠ 9 → q.val ≠ 18 → q.val ≠ 19 → q.val ≠ 20 → q.val ≠ 21 → q.val ≠ 22 →
      q.val ≠ 23 → y₄.regs q = x.regs q := by
    intro q hq h6 h7 h8 h9 h18 h19 h20 h21 h22 h23
    have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
    have e2 : q ≠ fnd := Fin.ne_of_val_ne h7
    have e3 : q ≠ res := Fin.ne_of_val_ne h8
    have e4 : q ≠ kk := Fin.ne_of_val_ne h9
    have e5 : q ≠ sc := Fin.ne_of_val_ne h18
    have e6 : q ≠ one := Fin.ne_of_val_ne h19
    have e7 : q ≠ zero := Fin.ne_of_val_ne h20
    have e8 : q ≠ c80 := Fin.ne_of_val_ne h21
    have e9 : q ≠ v := Fin.ne_of_val_ne h22
    have e10 : q ≠ two := Fin.ne_of_val_ne h23
    have b0 : q ≠ wV := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ wB := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ wF := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ cO := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    rw [k₄ q hq]; subst hy₃; wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp
  have hWT' : NatOfWord.time (digitLen w (y₁.regs (wb C NatOfWord.vv))) ≤ NatOfWord.time 3 := by
    rw [hv₁]; exact hWT
  have hsT : setupT p = NatOfWord.time 3 + NatCmp.time (p * p + 1) 3 + 40 := rfl
  wram_exec [hord₄']
  refine ⟨by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [k₄ c80 (by simp)]; subst hy₃; wram_simp
    rw [k₂ c80 (by simp)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₄ one (by simp)]; subst hy₃; wram_simp
    rw [k₂ one (by simp)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₄ zero (by simp)]; subst hy₃; wram_simp
    rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₄ two (by simp)]; subst hy₃; wram_simp
    rw [k₂ two (by simp)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₄ fnd (by simp)]; subst hy₃; wram_simp
    rw [k₂ fnd (by simp)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₄ kk (by simp)]; subst hy₃; wram_simp
    rw [k₂ kk (by simp)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₄ frontier (by simp)]; subst hy₃; wram_simp; exact hlo₂
  · wram_simp
    rw [k₄ frontier (by simp)]; subst hy₃; wram_simp
    unfold NatOfWord.alloc at hhi₂' ⊢; omega
  · intro a ha
    wram_simp
    rw [hmem₄, em₃, hmem₂ a ha, em₁]
  · intro q hq
    wram_simp
    exact back q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-! #### The two branches -/

set_option maxHeartbeats 4000000 in
/-- **The brute-force setup**: the elements `elemsCap T (80 p³)` at `pE`, their number in `ln`,
and `|E|²` in `lim`. -/
theorem bruteSetup_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C))
    {p F : ℕ} {T : List (Equiv.Perm (Fin p))} (hF : x.regs frontier = F) (hn : x.regs nn = p)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T F) (hc : x.regs c80 = p * p * p * 80)
    (hfit : Fits w (F + ElementsW.alloc p T.length (p * p * p * 80) + limB p T.length)) :
    ∃ y, ExecWithin w (bruteSetup C) x y (ElementsW.time p T.length (p * p * p * 80) + 20) ∧
      y.regs md = 0 ∧
      PermListAt w y.mem (y.regs pE) (elemsCap T (p * p * p * 80)) (y.regs frontier) ∧
      y.regs ln = (elemsCap T (p * p * p * 80)).length ∧
      y.regs lim = (elemsCap T (p * p * p * 80)).length * (elemsCap T (p * p * p * 80)).length ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + ElementsW.alloc p T.length (p * p * p * 80) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 10 → q.val ≠ 11 → q.val ≠ 12 →
        q.val ≠ 13 → y.regs q = x.regs q := by
  set E := elemsCap T (p * p * p * 80) with hEdef
  have hE := length_elemsCap_le T (p * p * p * 80)
  rw [← hEdef] at hE
  have hlB : E.length * E.length ≤ limB p T.length := by
    unfold limB ElementsW.lenB
    have := Nat.mul_le_mul hE hE
    omega
  have f0 : Fits w 0 := fits_zero w
  unfold bruteSetup
  wram_exec [hn, hc, hF, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (ElementsW.exec hw (y₁.comap (eb C)) (N := p) (f := F) (K := p * p * p * 80) (S := T)
      (by show y₁.regs eF = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs eN = p; subst hy₁; wram_simp [hn])
      (by show y₁.regs eK = p * p * p * 80; subst hy₁; wram_simp [hc])
      (by show y₁.regs eB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs eH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs eS) T F; subst hy₁; wram_simp; exact hT)
      (hfit.of_le (by omega)))
    renamed (xb_injective C _) with y₂ ⟨⟨hE₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => xb_ne C _ j q hq
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs eR = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs eF = v := ⟨_, rfl⟩
  have hE₂' : PermListAt w y₂.mem R E F₂ := by rw [← hR, ← hF₂]; exact hE₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + ElementsW.alloc p T.length (p * p * p * 80) := by rw [← hF₂]; exact hhi₂
  have hlen : y₂.mem R = E.length := hE₂'.2.1
  have fl : Fits w (E.length * E.length) := hfit.of_le (by omega)
  wram_exec [hR, hF₂, hlen]
  refine ⟨by wram_simp; rw [k₂ md (by simp)]; subst hy₁; wram_simp,
    by wram_simp; exact hE₂', by wram_simp, by wram_simp,
    by wram_simp; exact hlo₂', by wram_simp; exact hhi₂',
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun q hq h6 h10 h11 h12 h13 => ?_⟩
  have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
  have e2 : q ≠ lim := Fin.ne_of_val_ne h10
  have e3 : q ≠ md := Fin.ne_of_val_ne h11
  have e4 : q ≠ pE := Fin.ne_of_val_ne h12
  have e5 : q ≠ ln := Fin.ne_of_val_ne h13
  have b0 : q ≠ eS := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
  have b1 : q ≠ eN := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
  have b2 : q ≠ eK := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
  have b3 : q ≠ eB := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
  have b4 : q ≠ eH := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
  have b5 : q ≠ eF := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
  wram_simp
  rw [k₂ q hq]; subst hy₁; wram_simp

/-- **Kantor's setup**: `p², p³, p⁴` and `lim = p⁵`. -/
theorem kantorSetup_exec (C : MembershipCode O) {w : ℕ} (x : Data (32 + KB C)) {p : ℕ}
    (hn : x.regs nn = p) (hfit : Fits w (wordsB p)) :
    ∃ y, ExecWithin w (kantorSetup C) x y 10 ∧ y.regs md = 1 ∧ y.regs pw2 = p * p ∧
      y.regs pw3 = p * (p * p) ∧ y.regs pw4 = p * (p * (p * p)) ∧
      y.regs lim = p * (p * (p * (p * p))) ∧ y.mem = x.mem ∧
      ∀ q : Fin (32 + KB C), q.val ≠ 10 → q.val ≠ 11 → q.val ≠ 14 → q.val ≠ 15 → q.val ≠ 16 →
        y.regs q = x.regs q := by
  have f1 : Fits w 1 := hfit.of_le (by unfold wordsB; omega)
  have f2 : Fits w (p * p) := hfit.of_le (by unfold wordsB; omega)
  have f3 : Fits w (p * (p * p)) := hfit.of_le (by unfold wordsB; omega)
  have f4 : Fits w (p * (p * (p * p))) := hfit.of_le (by unfold wordsB; omega)
  have f5 : Fits w (p * (p * (p * (p * p)))) := hfit.of_le (by unfold wordsB; omega)
  unfold kantorSetup
  wram_exec [hn]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun q h10 h11 h14 h15 h16 => ?_⟩
  have e1 : q ≠ lim := Fin.ne_of_val_ne h10
  have e2 : q ≠ md := Fin.ne_of_val_ne h11
  have e3 : q ≠ pw4 := Fin.ne_of_val_ne h14
  have e4 : q ≠ pw3 := Fin.ne_of_val_ne h15
  have e5 : q ≠ pw2 := Fin.ne_of_val_ne h16
  wram_simp

/-! #### One candidate -/

set_option maxHeartbeats 8000000 in
/-- **Candidate `k`** (brute force for `md = 0`, Kantor's search for `md = 1`) at the address in
`u`. -/
theorem cand_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + KB C))
    {p F k s : ℕ} {T : List (Equiv.Perm (Fin p))}
    (hF : y.regs frontier = F) (hk : y.regs kk = k) (hn : y.regs nn = p)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hz : y.regs zero = 0)
    (hT : PermListAt w y.mem (y.regs pT) T F) (hmd : y.regs md = 0 ∨ y.regs md = 1)
    (hB : y.regs md = 0 → PermListAt w y.mem (y.regs pE) (elementsList T (80 * p ^ 3)) F ∧
      y.regs ln = (elementsList T (80 * p ^ 3)).length ∧
      searchCands O T s = bruteCands T (80 * p ^ 3))
    (hK : y.regs md = 1 → y.regs pw4 = p * (p * (p * p)) ∧ y.regs pw3 = p * (p * p) ∧
      y.regs pw2 = p * p ∧ ¬s ≤ 80 * p ^ 3)
    (hklt : k < (searchCands O T s).length) (hkw : Fits w k)
    (hfit : Fits w (F + candA C p T.length)) :
    ∃ z, ExecWithin w (candCode C) y z (candT C p T.length) ∧
      PermListAt w z.mem (z.regs u) ((searchCands O T s).getD k []) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + candA C p T.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 17 → z.regs q = y.regs q := by
  have hcA : candA C p T.length = 3 + KantorCandW.alloc C p T.length := rfl
  have hKT : 100 ≤ KantorCandW.time C p T.length := by unfold KantorCandW.time; omega
  rcases hmd with h0 | h1
  · -- the brute force
    obtain ⟨hE, hle, hsc⟩ := hB h0
    set E := elementsList T (80 * p ^ 3) with hEdef
    have hkE : k < E.length * E.length := by rw [hsc, length_bruteCands] at hklt; exact hklt
    have hget := getD_bruteCands T (80 * p ^ 3) k hkE
    unfold candCode
    wram_exec [h0, hz, hF, hk, hle]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (BruteCandW.exec (y₁.comap (cb C)) (N := p) (f := F) (k := k) (E := E)
        (by show y₁.regs bF = F; subst hy₁; wram_simp [hF])
        (by show PermListAt w y₁.mem (y₁.regs bE) E F; subst hy₁; wram_simp; exact hE)
        (by show y₁.regs bL = E.length; subst hy₁; wram_simp [hle])
        (by show y₁.regs bK = k; subst hy₁; wram_simp [hk])
        hkE (hfit.of_le (by omega)))
      renamed (xb_injective C _) with y₂ ⟨⟨hres₂, hL₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
    have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun j => xb_ne C _ j q hq
    have hres₂' : y₂.regs bR = F := hres₂
    have hfr₂' : y₂.regs bF = F + 3 := hfr₂
    have hL₂' : PermListAt w y₂.mem F ((searchCands O T s).getD k []) (F + 3) := by
      rw [hsc, hget, ← hfr₂']; exact hL₂
    have hcT : candT C p T.length = KantorCandW.time C p T.length + 40 := rfl
    wram_exec [hres₂', hfr₂']
    refine ⟨by wram_simp; exact hL₂', by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq h6 h17 => ?_⟩
    have n1 : q ≠ u := Fin.ne_of_val_ne h17
    have n2 : q ≠ frontier := Fin.ne_of_val_ne h6
    have b0 : q ≠ bE := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ bL := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ bK := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ bF := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp
  · -- Kantor's search
    obtain ⟨h4, h3, h2, hnle⟩ := hK h1
    have hlen := length_searchCands_of_not_le O T hnle
    have hkN : k < p * (p * (p * (p * p))) := hlen ▸ hklt
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp; simp at hkN
      · exact hp
    have hsc := searchCands_of_not_le O T hnle hp
    unfold candCode
    wram_exec [h1, hz, hF, hk, hn, hbeta, hhalf, h4, h3, h2]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (KantorCandW.exec C hw (y₁.comap (kb C)) (N := p) (f := F) (k := k) (T := T) hp
        (by show y₁.regs zF = F; subst hy₁; wram_simp [hF])
        (by show y₁.regs zN = p; subst hy₁; wram_simp [hn])
        (by show y₁.regs zB = radix w; subst hy₁; wram_simp [hbeta])
        (by show y₁.regs zH = w / 2; subst hy₁; wram_simp [hhalf])
        (by show PermListAt w y₁.mem (y₁.regs zT) T F; subst hy₁; wram_simp; exact hT)
        (by show y₁.regs zK = k; subst hy₁; wram_simp [hk])
        (by show y₁.regs z4 = p * (p * (p * p)); subst hy₁; wram_simp [h4])
        (by show y₁.regs z3 = p * (p * p); subst hy₁; wram_simp [h3])
        (by show y₁.regs z2 = p * p; subst hy₁; wram_simp [h2])
        hkN hkw (hfit.of_le (by omega)))
      renamed (xb_injective C _) with y₂
        ⟨⟨hL₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, -⟩, hout₂⟩
    have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun j => xb_ne C _ j q hq
    obtain ⟨R, hR⟩ : ∃ v, y₂.regs zR = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs zF = v := ⟨_, rfl⟩
    have hL₂' : PermListAt w y₂.mem R ((searchCands O T s).getD k []) F₂ := by
      rw [hsc, ← hR, ← hF₂]; exact hL₂
    have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F + KantorCandW.alloc C p T.length := by rw [← hF₂]; exact hhi₂
    have hcT : candT C p T.length = KantorCandW.time C p T.length + 40 := rfl
    wram_exec [hR, hF₂]
    refine ⟨by wram_simp; exact hL₂', by wram_simp; exact hlo₂',
      by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq h6 h17 => ?_⟩
    have n1 : q ≠ u := Fin.ne_of_val_ne h17
    have n2 : q ≠ frontier := Fin.ne_of_val_ne h6
    have b0 : q ≠ zT := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ zN := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ zB := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ zH := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ zF := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b5 : q ≠ zK := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have b6 : q ≠ z4 := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    have b7 : q ≠ z3 := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    have b8 : q ≠ z2 := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
    wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

/-! #### The index test of one candidate -/

set_option maxHeartbeats 8000000 in
/-- **The index test of the candidate at `u`**: on `s / |⟨H⟩| = t`, `fnd ← 1` and `res ← u`. -/
theorem test_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + KB C))
    {p F s t : ℕ} {H : List (Equiv.Perm (Fin p))}
    (hF : y.regs frontier = F) (hn : y.regs nn = p) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (h1 : y.regs one = 1)
    (hH : PermListAt w y.mem (y.regs u) H F) (hs : Holds w y.mem (y.regs pS) s)
    (hse : blockEnd w (y.regs pS) s ≤ F) (hsl : Nat.log 2 s ≤ p * p) (ht : y.regs tt = t)
    (htw : Fits w t) (hHl : H.length ≤ p * p + p * p + 2)
    (hfit : Fits w (F + IdxTestW.alloc C p (p * p + p * p + 2))) :
    ∃ z, ExecWithin w (testCode C) y z (testT C p) ∧
      (s / PermGroup.order O H = t → z.regs fnd = 1 ∧ z.regs res = y.regs u) ∧
      (s / PermGroup.order O H ≠ t → z.regs fnd = y.regs fnd ∧ z.regs res = y.regs res) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + IdxTestW.alloc C p (p * p + p * p + 2) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 → q.val ≠ 18 →
        z.regs q = y.regs q := by
  have hIA := idx_alloc_mono C p hHl
  have hIT := idx_time_mono C p hHl
  unfold testCode
  wram_exec [hF, hn, hbeta, hhalf, ht]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have y₁pS : y₁.regs iA = y.regs pS := by subst hy₁; wram_simp
  wram_call (IdxTestW.exec C hw (y₁.comap (ib C)) (N := p) (f := F) (s := s) (t := t) (H := H)
      (by show y₁.regs iF = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs iN = p; subst hy₁; wram_simp [hn])
      (by show y₁.regs iB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs iH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs iX) H F; subst hy₁; wram_simp; exact hH)
      (by show Holds w y₁.mem (y₁.regs iA) s; rw [y₁pS, em₁]; exact hs)
      (by show blockEnd w (y₁.regs iA) s ≤ F; rw [y₁pS]; exact hse)
      hsl
      (by show y₁.regs iT = t; subst hy₁; wram_simp [ht])
      htw (hfit.of_le (by omega)))
    renamed (xb_injective C _) with y₂ ⟨⟨hord₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => xb_ne C _ j q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs iF = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + IdxTestW.alloc C p H.length := by rw [← hF₂]; exact hhi₂
  have own₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y.regs q := by
    intro q hq
    rw [k₂ q hq]
    have b0 : q ≠ iX := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ iN := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b2 : q ≠ iB := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b3 : q ≠ iH := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b4 : q ≠ iF := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have b5 : q ≠ iA := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    have b6 : q ≠ iT := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [own₂ one (by simp), h1]
  have hord₂' : y₂.regs iO = (if s / PermGroup.order O H < t then 0
      else if s / PermGroup.order O H = t then 1 else 2) := hord₂
  have hm : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have htT : testT C p = IdxTestW.time C p (p * p + p * p + 2) + 30 := rfl
  by_cases heq : s / PermGroup.order O H = t
  · have ho : y₂.regs iO = 1 := by
      rw [hord₂', ite_eq_right (by omega), ite_eq_left heq]
    wram_exec [hF₂, ho, y₂one]
    refine ⟨fun _ => ⟨by wram_simp, ?_⟩, fun h => absurd heq h,
      by wram_simp; exact hlo₂', by wram_simp; omega, fun a ha => by wram_simp; exact hm a ha,
      fun q hq h6 h7 h8 h18 => ?_⟩
    · wram_simp; exact own₂ u (by simp)
    · have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
      have e2 : q ≠ fnd := Fin.ne_of_val_ne h7
      have e3 : q ≠ res := Fin.ne_of_val_ne h8
      have e4 : q ≠ sc := Fin.ne_of_val_ne h18
      wram_simp
      exact own₂ q hq
  · have ho : y₂.regs iO = 0 ∨ y₂.regs iO = 2 := by
      rw [hord₂']
      by_cases hlt : s / PermGroup.order O H < t
      · left; rw [ite_eq_left hlt]
      · right; rw [ite_eq_right hlt, ite_eq_right heq]
    rcases ho with ho | ho
    · wram_exec [hF₂, ho, y₂one]
      refine ⟨fun h => absurd h heq,
        fun _ => ⟨by wram_simp; exact own₂ fnd (by simp), by wram_simp; exact own₂ res (by simp)⟩,
        by wram_simp; exact hlo₂', by wram_simp; omega, fun a ha => by wram_simp; exact hm a ha,
        fun q hq h6 h7 h8 h18 => ?_⟩
      have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
      have e4 : q ≠ sc := Fin.ne_of_val_ne h18
      wram_simp
      exact own₂ q hq
    · wram_exec [hF₂, ho, y₂one]
      refine ⟨fun h => absurd h heq,
        fun _ => ⟨by wram_simp; exact own₂ fnd (by simp), by wram_simp; exact own₂ res (by simp)⟩,
        by wram_simp; exact hlo₂', by wram_simp; omega, fun a ha => by wram_simp; exact hm a ha,
        fun q hq h6 h7 h8 h18 => ?_⟩
      have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
      have e4 : q ≠ sc := Fin.ne_of_val_ne h18
      wram_simp
      exact own₂ q hq

/-! #### The loop -/

/-- The facts of the loop, on the state `x` after the setup (its frontier `F₀`). -/
structure Ctx (C : MembershipCode O) (w : ℕ) (x : Data (32 + KB C)) {p : ℕ}
    (T : List (Equiv.Perm (Fin p))) (s t F₀ : ℕ) : Prop where
  nn_eq : x.regs nn = p
  beta_eq : x.regs beta = radix w
  half_eq : x.regs half = w / 2
  one_eq : x.regs one = 1
  zero_eq : x.regs zero = 0
  pT_at : PermListAt w x.mem (x.regs pT) T F₀
  pS_at : Holds w x.mem (x.regs pS) s
  pS_end : blockEnd w (x.regs pS) s ≤ F₀
  log_le : Nat.log 2 s ≤ p * p
  tt_eq : x.regs tt = t
  t_fits : Fits w t
  md_cases : x.regs md = 0 ∨ x.regs md = 1
  brute : x.regs md = 0 → PermListAt w x.mem (x.regs pE) (elementsList T (80 * p ^ 3)) F₀ ∧
    x.regs ln = (elementsList T (80 * p ^ 3)).length ∧
    searchCands O T s = bruteCands T (80 * p ^ 3)
  kantor : x.regs md = 1 → x.regs pw4 = p * (p * (p * p)) ∧ x.regs pw3 = p * (p * p) ∧
    x.regs pw2 = p * p ∧ ¬s ≤ 80 * p ^ 3
  lim_eq : x.regs lim = (searchCands O T s).length

/-- The invariant of the loop after `k` candidates. -/
structure Inv (C : MembershipCode O) (w : ℕ) (x : Data (32 + KB C)) {p : ℕ}
    (T : List (Equiv.Perm (Fin p))) (s t F₀ A k : ℕ) (y : Data (32 + KB C)) : Prop where
  keep : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 → q.val ≠ 9 →
    q.val ≠ 17 → q.val ≠ 18 → y.regs q = x.regs q
  fr_lo : F₀ ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ F₀ + k * A
  mem_lt : ∀ a < F₀, y.mem a = x.mem a
  found : ∀ j, (List.range k).find? (searchIdxP O s t (searchCands O T s)) = some j →
    y.regs fnd = 1 ∧
      PermListAt w y.mem (y.regs res) ((searchCands O T s).getD j []) (y.regs frontier)
  none : (List.range k).find? (searchIdxP O s t (searchCands O T s)) = none → y.regs fnd = 0

set_option maxHeartbeats 8000000 in
/-- **One candidate of the loop.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (32 + KB C)}
    {p s t F₀ : ℕ} {T : List (Equiv.Perm (Fin p))} (hx : Ctx C w x T s t F₀)
    (hfit : Fits w (F₀ + (searchCands O T s).length * iterA C p T.length))
    (y : Data (32 + KB C)) (hy : Inv C w x T s t F₀ (iterA C p T.length) (y.regs kk) y)
    (hlt : y.regs kk < (searchCands O T s).length) :
    ∃ z, ExecWithin w (body C) y z (iterT C p T.length) ∧
      Inv C w x T s t F₀ (iterA C p T.length) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, hflo, hfhi, hmem, hfound, hnone⟩ := hy
  set A := iterA C p T.length with hA
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hflo hfhi hfound
  have hA3 : 3 ≤ A := by rw [hA]; unfold iterA candA; omega
  have hkA : (k + 1) * A ≤ (searchCands O T s).length * A := Nat.mul_le_mul_right A hlt
  have hkA' : (k + 1) * A = k * A + A := Nat.succ_mul k A
  have hlA : (searchCands O T s).length ≤ (searchCands O T s).length * A :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hsucc := rep_find?_range_succ (searchIdxP O s t (searchCands O T s)) k
  have y1 : y.regs one = 1 := (hkeep one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)).trans hx.one_eq
  have y0 : y.regs zero = 0 := (hkeep zero (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)).trans hx.zero_eq
  have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hTT : iterT C p T.length = candT C p T.length + testT C p + 10 := rfl
  cases hfind : (List.range k).find? (searchIdxP O s t (searchCands O T s)) with
  | some j =>
    obtain ⟨hfnd, hH⟩ := hfound j hfind
    rw [hfind] at hsucc
    unfold body
    wram_exec [hfnd, y0, hk, y1]
    refine ⟨⟨fun q hq h6 h7 h8 h9 h17 h18 => ?_, by wram_simp [hF]; omega,
      by wram_simp [hF]; omega, fun a ha => by wram_simp; exact hmem a ha, fun j' hj' => ?_,
      fun hn => ?_⟩, by wram_simp⟩
    · have n1 : q ≠ sc := Fin.ne_of_val_ne h18
      have n2 : q ≠ kk := Fin.ne_of_val_ne h9
      wram_simp
      exact hkeep q hq h6 h7 h8 h9 h17 h18
    · rw [hsucc] at hj'
      cases hj'
      wram_simp [hfnd, hF]
      exact hH
    · rw [hsucc] at hn
      cases hn
  | none =>
    have hfnd := hnone hfind
    rw [hfind, Option.none_or] at hsucc
    have kp : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 →
        q.val ≠ 9 → q.val ≠ 17 → q.val ≠ 18 → y.regs q = x.regs q := hkeep
    have ynn : y.regs nn = p := (kp nn (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hx.nn_eq
    have ybeta : y.regs beta = radix w := (kp beta (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hx.beta_eq
    have yhalf : y.regs half = w / 2 := (kp half (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hx.half_eq
    have ypT : y.regs pT = x.regs pT := kp pT (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have ypS : y.regs pS = x.regs pS := kp pS (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have ytt : y.regs tt = t := (kp tt (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hx.tt_eq
    have ymd : y.regs md = x.regs md := kp md (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have ypE : y.regs pE = x.regs pE := kp pE (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have yln : y.regs ln = x.regs ln := kp ln (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have y4 : y.regs pw4 = x.regs pw4 := kp pw4 (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have y3 : y.regs pw3 = x.regs pw3 := kp pw3 (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have y2 : y.regs pw2 = x.regs pw2 := kp pw2 (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have hTy : PermListAt w y.mem (y.regs pT) T F := by
      rw [ypT]; exact (hx.pT_at.mono_mem hmem).mono hflo
    have hkw : Fits w k := hfit.of_le (by omega)
    obtain ⟨z₁, hz₁, hL₁, hlo₁, hhi₁, hmem₁, hkeep₁⟩ := cand_exec C hw y (k := k) (s := s)
      (T := T) hF hk ynn ybeta yhalf y0 hTy (by rw [ymd]; exact hx.md_cases)
      (fun h => by
        rw [ymd] at h
        obtain ⟨hE, hl, hsc⟩ := hx.brute h
        exact ⟨by rw [ypE]; exact (hE.mono_mem hmem).mono hflo, by rw [yln]; exact hl, hsc⟩)
      (fun h => by
        rw [ymd] at h
        obtain ⟨h4, h3, h2, hnle⟩ := hx.kantor h
        exact ⟨by rw [y4]; exact h4, by rw [y3]; exact h3, by rw [y2]; exact h2, hnle⟩)
      hlt hkw (hfit.of_le (by unfold iterA at hA; omega))
    obtain ⟨F₁, hF₁⟩ : ∃ v, z₁.regs frontier = v := ⟨_, rfl⟩
    rw [hF₁] at hL₁ hlo₁ hhi₁
    have hlen := length_getD_searchCands_le O T s k hlt
    have kz₁ : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 17 →
        z₁.regs q = y.regs q := hkeep₁
    have hsz₁ : Holds w z₁.mem (z₁.regs pS) s := by
      rw [kz₁ pS (by simp) (by simp) (by simp), ypS]
      exact hx.pS_at.of_eqOn fun c _ hc => by
        have := hx.pS_end
        rw [hmem₁ c (by omega), hmem c (by omega)]
    obtain ⟨z₂, hz₂, hyes, hno, hlo₂, hhi₂, hmem₂, hkeep₂⟩ := test_exec C hw z₁
      (s := s) (t := t) (H := (searchCands O T s).getD k []) hF₁
      (by rw [kz₁ nn (by simp) (by simp) (by simp), ynn])
      (by rw [kz₁ beta (by simp) (by simp) (by simp), ybeta])
      (by rw [kz₁ half (by simp) (by simp) (by simp), yhalf])
      (by rw [kz₁ one (by simp) (by simp) (by simp), y1]) hL₁ hsz₁
      (by rw [kz₁ pS (by simp) (by simp) (by simp), ypS]; have := hx.pS_end; omega)
      hx.log_le (by rw [kz₁ tt (by simp) (by simp) (by simp), ytt]) hx.t_fits hlen
      (hfit.of_le (by unfold iterA candA at hA; unfold candA at hhi₁; omega))
    obtain ⟨F₂, hF₂⟩ : ∃ v, z₂.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂] at hlo₂ hhi₂
    have kz₂ : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 →
        q.val ≠ 18 → z₂.regs q = z₁.regs q := hkeep₂
    have z₂kk : z₂.regs kk = k := by
      rw [kz₂ kk (by simp) (by simp) (by simp) (by simp) (by simp),
        kz₁ kk (by simp) (by simp) (by simp), hk]
    have z₂one : z₂.regs one = 1 := by
      rw [kz₂ one (by simp) (by simp) (by simp) (by simp) (by simp),
        kz₁ one (by simp) (by simp) (by simp), y1]
    have hm₂ : ∀ a < F₀, z₂.mem a = x.mem a := fun a ha => by
      rw [hmem₂ a (by omega), hmem₁ a (by omega), hmem a ha]
    have hfr : F₂ ≤ F₀ + (k + 1) * A := by
      unfold iterA candA at hA; unfold candA at hhi₁; omega
    have hkeepF : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 →
        q.val ≠ 9 → q.val ≠ 17 → q.val ≠ 18 → z₂.regs q = x.regs q := by
      intro q hq h6 h7 h8 h9 h17 h18
      rw [kz₂ q hq h6 h7 h8 h18, kz₁ q hq h6 h17]
      exact kp q hq h6 h7 h8 h9 h17 h18
    unfold body
    wram_exec [hfnd, y0]
    refine WP.of_execWithin hz₁ ?_
    refine WP.of_execWithin hz₂ ?_
    wram_exec [z₂kk, z₂one]
    by_cases hP : searchIdxP O s t (searchCands O T s) k = true
    · have hdiv : s / PermGroup.order O ((searchCands O T s).getD k []) = t := by
        simpa [searchIdxP] using hP
      obtain ⟨hf1, hres⟩ := hyes hdiv
      rw [hP] at hsucc
      simp only [↓reduceIte] at hsucc
      refine ⟨⟨fun q hq h6 h7 h8 h9 h17 h18 => ?_, by wram_simp [hF₂]; omega,
        by wram_simp [hF₂]; exact hfr, fun a ha => by wram_simp; exact hm₂ a ha,
        fun j' hj' => ?_, fun hn => ?_⟩, by wram_simp⟩
      · have n2 : q ≠ kk := Fin.ne_of_val_ne h9
        wram_simp
        exact hkeepF q hq h6 h7 h8 h9 h17 h18
      · rw [hsucc] at hj'
        cases hj'
        refine ⟨by wram_simp [hf1], ?_⟩
        wram_simp [hF₂, hres]
        exact (hL₁.mono_mem fun a ha => hmem₂ a ha).mono hlo₂
      · rw [hsucc] at hn
        cases hn
    · have hdiv : s / PermGroup.order O ((searchCands O T s).getD k []) ≠ t := by
        intro h; apply hP; rw [searchIdxP, h]; simp
      obtain ⟨hf0, -⟩ := hno hdiv
      have hP' : searchIdxP O s t (searchCands O T s) k = false := by simpa using hP
      rw [hP'] at hsucc
      simp only [Bool.false_eq_true, ↓reduceIte] at hsucc
      refine ⟨⟨fun q hq h6 h7 h8 h9 h17 h18 => ?_, by wram_simp [hF₂]; omega,
        by wram_simp [hF₂]; exact hfr, fun a ha => by wram_simp; exact hm₂ a ha,
        fun j' hj' => ?_, fun _ => ?_⟩, by wram_simp⟩
      · have n2 : q ≠ kk := Fin.ne_of_val_ne h9
        wram_simp
        exact hkeepF q hq h6 h7 h8 h9 h17 h18
      · rw [hsucc] at hj'
        cases hj'
      · wram_simp
        rw [hf0, kz₁ fnd (by simp) (by simp) (by simp), hfnd]

set_option maxHeartbeats 4000000 in
/-- **The loop over the candidates**: `fnd` and `res` record `pickIdx O s t (searchCands O T s)`. -/
theorem loop_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C))
    {p s t F₀ : ℕ} {T : List (Equiv.Perm (Fin p))} (hx : Ctx C w x T s t F₀)
    (hF : x.regs frontier = F₀) (hfnd : x.regs fnd = 0) (hkk : x.regs kk = 0)
    (hfit : Fits w (F₀ + (searchCands O T s).length * iterA C p T.length)) :
    ∃ z, ExecWithin w (loop C) x z
        ((searchCands O T s).length * (iterT C p T.length + 2) + 2) ∧
      z.regs fnd = (if (pickIdx O s t (searchCands O T s)).isSome then 1 else 0) ∧
      (∀ H, pickIdx O s t (searchCands O T s) = some H →
        PermListAt w z.mem (z.regs res) H (z.regs frontier)) ∧
      F₀ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₀ + (searchCands O T s).length * iterA C p T.length ∧
      (∀ a < F₀, z.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 7 → q.val ≠ 8 → q.val ≠ 9 →
        q.val ≠ 17 → q.val ≠ 18 → z.regs q = x.regs q := by
  have hI₀ : Inv C w x T s t F₀ (iterA C p T.length) (x.regs kk) x := by
    rw [hkk]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, by omega, by omega, fun _ _ => rfl, fun j hj => ?_,
      fun _ => hfnd⟩
    simp at hj
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := kk) (limit := lim) (body := body C)
    (w := w) (Inv C w x T s t F₀ (iterA C p T.length))
    (fun y hy => (hy.keep lim (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hx.lim_eq)
    (body_step C hw hx hfit) (by omega) hI₀
  rw [hkk, Nat.sub_zero] at hz
  have hpick := pickIdx_eq_find?_range O s t (searchCands O T s)
  refine ⟨z, hz, ?_, fun H hH => ?_, hIz.fr_lo, hIz.fr_hi, hIz.mem_lt, hIz.keep⟩
  · rcases hf : (List.range (searchCands O T s).length).find?
        (searchIdxP O s t (searchCands O T s)) with _ | j
    · rw [hpick, hf]
      simpa using hIz.none hf
    · rw [hpick, hf]
      simpa using (hIz.found j hf).1
  · rw [hpick] at hH
    rcases hf : (List.range (searchCands O T s).length).find?
        (searchIdxP O s t (searchCands O T s)) with _ | j
    · rw [hf, Option.map_eq_some_iff] at hH
      obtain ⟨a, ha, -⟩ := hH
      cases ha
    · rw [hf, Option.map_eq_some_iff] at hH
      obtain ⟨a, ha, rfl⟩ := hH
      cases ha
      exact (hIz.found j hf).2

/-! #### The search -/

set_option maxHeartbeats 8000000 in
/-- **The search for a subgroup of index `t` on the word RAM.** For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, generators `T` of degree `p` at `pT` (`PermListAt`) and the block of
`s = |⟨T⟩|` at `pS`, below the frontier `f`, `p` in `nn`, `t` (fitting a word) in `tt`, and
`f + alloc C p |T|` fitting a word, the program sets `fnd` to `1` iff
`pickIdx O s t (searchCands O T s)` is some `H`, and then leaves the address of `H` in `res`,
within `time C p |T|` instructions. The frontier ends in `[f, f + alloc C p |T|]`; memory below `f`
and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {p f t : ℕ}
    {T : List (Equiv.Perm (Fin p))} (hf : x.regs frontier = f) (hn : x.regs nn = p)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T f)
    (hs : Holds w x.mem (x.regs pS) (PermGroup.order O T))
    (hse : blockEnd w (x.regs pS) (PermGroup.order O T) ≤ f) (ht : x.regs tt = t)
    (htw : Fits w t) (hfit : Fits w (f + alloc C p T.length)) :
    ∃ y, ExecWithin w (program C) x y (time C p T.length) ∧
      y.regs fnd = (if (pickIdx O (PermGroup.order O T) t
        (searchCands O T (PermGroup.order O T))).isSome then 1 else 0) ∧
      (∀ H, pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T)) = some H →
        PermListAt w y.mem (y.regs res) H (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C p T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + KB C), q.val < 6 → y.regs q = x.regs q := by
  set s := PermGroup.order O T with hsdef
  have hsd : digitLen w s ≤ p * p + 1 := digitLen_permOrder_le hw O T
  have hsl : Nat.log 2 s ≤ p * p := log_permOrder_le O T
  have hal : alloc C p T.length = wordsB p + NatOfWord.alloc 3 +
      ElementsW.alloc p T.length (p * p * p * 80) + limB p T.length * iterA C p T.length := rfl
  have htm : time C p T.length = setupT p + ElementsW.time p T.length (p * p * p * 80) +
      limB p T.length * (iterT C p T.length + 2) + 30 := rfl
  have hc80 : p * p * p * 80 = 80 * p ^ 3 := by ring
  obtain ⟨y₁, h₁, hsc₁, hc₁, h1₁, h0₁, h2₁, hfnd₁, hkk₁, hlo₁, hhi₁, hmem₁, hkeep₁⟩ :=
    setup_exec C hw x hf hn hbeta hs hse hsd (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hlo₁ hhi₁
  have y₁nn : y₁.regs nn = p := (hkeep₁ nn (by simp)).trans hn
  have y₁beta : y₁.regs beta = radix w := (hkeep₁ beta (by simp)).trans hbeta
  have y₁half : y₁.regs half = w / 2 := (hkeep₁ half (by simp)).trans hhalf
  have y₁pT : y₁.regs pT = x.regs pT := hkeep₁ pT (by simp)
  have y₁pS : y₁.regs pS = x.regs pS := hkeep₁ pS (by simp)
  have y₁tt : y₁.regs tt = t := (hkeep₁ tt (by simp)).trans ht
  have hT₁ : PermListAt w y₁.mem (y₁.regs pT) T F₁ := by
    rw [y₁pT]; exact (hT.mono_mem hmem₁).mono hlo₁
  have hs₁ : Holds w y₁.mem (y₁.regs pS) s := by
    rw [y₁pS]; exact hs.of_eqOn fun c _ hc => by rw [hmem₁ c (by omega)]
  have hITm : 1 ≤ iterA C p T.length := by unfold iterA candA; omega
  obtain ⟨o, ho⟩ : ∃ o, y₁.regs sc = o := ⟨_, rfl⟩
  have ho2 : o < 2 ↔ s ≤ p * p * p * 80 := by
    rw [← ho, hsc₁]
    split_ifs <;> omega
  unfold program
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin h₁ (WP.seq ?_))
  by_cases hle : s ≤ p * p * p * 80
  · -- the brute force
    have ho' : o < 2 := ho2.2 hle
    have hle' : s ≤ 80 * p ^ 3 := hc80 ▸ hle
    have hEq : elemsCap T (p * p * p * 80) = elementsList T (80 * p ^ 3) := by
      rw [elemsCap_eq O T hle, hc80]
    obtain ⟨y₂, h₂, hmd₂, hE₂, hln₂, hlim₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      bruteSetup_exec C hw y₁ hF₁ y₁nn y₁beta y₁half hT₁ hc₁
        (hfit.of_le (by rw [hal]; have := Nat.le_mul_of_pos_right (limB p T.length) hITm; omega))
    rw [hEq] at hE₂ hln₂ hlim₂
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂] at hE₂ hlo₂ hhi₂
    have kp₂ : ∀ q : Fin (32 + KB C), q.val < 32 → q.val ≠ 6 → q.val ≠ 10 → q.val ≠ 11 →
        q.val ≠ 12 → q.val ≠ 13 → y₂.regs q = y₁.regs q := hkeep₂
    have hsc := searchCands_of_le O T hle'
    have hlen : (searchCands O T s).length =
        (elementsList T (80 * p ^ 3)).length * (elementsList T (80 * p ^ 3)).length := by
      rw [hsc, length_bruteCands]
    have hElen := length_elemsCap_le T (p * p * p * 80)
    rw [hEq] at hElen
    have hlimB : (searchCands O T s).length ≤ limB p T.length := by
      rw [hlen]; unfold limB ElementsW.lenB
      have := Nat.mul_le_mul hElen hElen
      omega
    have hLA := Nat.mul_le_mul_right (iterA C p T.length) hlimB
    have hLT := Nat.mul_le_mul_right (iterT C p T.length + 2) hlimB
    have hctx : Ctx C w y₂ T s t F₂ :=
      { nn_eq := by rw [kp₂ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁nn]
        beta_eq := by
          rw [kp₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁beta]
        half_eq := by
          rw [kp₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁half]
        one_eq := by rw [kp₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h1₁]
        zero_eq := by
          rw [kp₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h0₁]
        pT_at := by
          rw [kp₂ pT (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact (hT₁.mono_mem hmem₂).mono hlo₂
        pS_at := by
          rw [kp₂ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact hs₁.of_eqOn fun c _ hc => by
            rw [y₁pS] at hc; rw [hmem₂ c (by omega)]
        pS_end := by
          rw [kp₂ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁pS]; omega
        log_le := hsl
        tt_eq := by rw [kp₂ tt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁tt]
        t_fits := htw
        md_cases := Or.inl hmd₂
        brute := fun _ => ⟨hE₂, hln₂, hsc⟩
        kantor := fun h => by rw [hmd₂] at h; exact absurd h (by omega)
        lim_eq := by rw [hlim₂, hlen] }
    obtain ⟨y₃, h₃, hfnd₃, hres₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ := loop_exec C hw y₂ hctx hF₂
      (by rw [kp₂ fnd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hfnd₁])
      (by rw [kp₂ kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hkk₁])
      (hfit.of_le (by rw [hal]; omega))
    refine WP.branch_lt ho h2₁ (fun _ => WP.of_execWithin h₂ (WP.of_execWithin h₃ ?_))
      (fun hc => absurd ho' hc)
    refine ⟨by rw [htm]; omega, hfnd₃, hres₃, by omega,
      by rw [hal]; omega, fun a ha => by rw [hmem₃ a (by omega), hmem₂ a (by omega), hmem₁ a ha],
      fun q hq => ?_⟩
    rw [hkeep₃ q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      kp₂ q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hkeep₁ q hq]
  · -- Kantor's search
    have ho' : ¬o < 2 := fun h => hle (ho2.1 h)
    have hle' : ¬s ≤ 80 * p ^ 3 := hc80 ▸ hle
    obtain ⟨y₂, h₂, hmd₂, hp2, hp3, hp4, hlim₂, hmem₂, hkeep₂⟩ :=
      kantorSetup_exec C y₁ y₁nn (hfit.of_le (by rw [hal]; omega))
    have kp₂ : ∀ q : Fin (32 + KB C), q.val ≠ 10 → q.val ≠ 11 → q.val ≠ 14 → q.val ≠ 15 →
        q.val ≠ 16 → y₂.regs q = y₁.regs q := hkeep₂
    have hF₂ : y₂.regs frontier = F₁ := by
      rw [kp₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₁]
    have hlen := length_searchCands_of_not_le O T hle'
    have hlimB : (searchCands O T s).length ≤ limB p T.length := by
      rw [hlen]; unfold limB; omega
    have hLA := Nat.mul_le_mul_right (iterA C p T.length) hlimB
    have hLT := Nat.mul_le_mul_right (iterT C p T.length + 2) hlimB
    have hctx : Ctx C w y₂ T s t F₁ :=
      { nn_eq := by rw [kp₂ nn (by simp) (by simp) (by simp) (by simp) (by simp), y₁nn]
        beta_eq := by rw [kp₂ beta (by simp) (by simp) (by simp) (by simp) (by simp), y₁beta]
        half_eq := by rw [kp₂ half (by simp) (by simp) (by simp) (by simp) (by simp), y₁half]
        one_eq := by rw [kp₂ one (by simp) (by simp) (by simp) (by simp) (by simp), h1₁]
        zero_eq := by rw [kp₂ zero (by simp) (by simp) (by simp) (by simp) (by simp), h0₁]
        pT_at := by
          rw [kp₂ pT (by simp) (by simp) (by simp) (by simp) (by simp), hmem₂]; exact hT₁
        pS_at := by
          rw [kp₂ pS (by simp) (by simp) (by simp) (by simp) (by simp), hmem₂]; exact hs₁
        pS_end := by
          rw [kp₂ pS (by simp) (by simp) (by simp) (by simp) (by simp), y₁pS]; omega
        log_le := hsl
        tt_eq := by rw [kp₂ tt (by simp) (by simp) (by simp) (by simp) (by simp), y₁tt]
        t_fits := htw
        md_cases := Or.inr hmd₂
        brute := fun h => by rw [hmd₂] at h; exact absurd h (by omega)
        kantor := fun _ => ⟨hp4, hp3, hp2, hle'⟩
        lim_eq := by rw [hlim₂, hlen] }
    obtain ⟨y₃, h₃, hfnd₃, hres₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ := loop_exec C hw y₂ hctx hF₂
      (by rw [kp₂ fnd (by simp) (by simp) (by simp) (by simp) (by simp), hfnd₁])
      (by rw [kp₂ kk (by simp) (by simp) (by simp) (by simp) (by simp), hkk₁])
      (hfit.of_le (by rw [hal]; omega))
    refine WP.branch_lt ho h2₁ (fun hc => absurd hc ho')
      (fun _ => WP.of_execWithin h₂ (WP.of_execWithin h₃ ?_))
    refine ⟨by rw [htm]; omega, hfnd₃, hres₃, by omega,
      by rw [hal]; omega, fun a ha => by rw [hmem₃ a (by omega), hmem₂, hmem₁ a ha],
      fun q hq => ?_⟩
    rw [hkeep₃ q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      kp₂ q (by omega) (by omega) (by omega) (by omega) (by omega), hkeep₁ q hq]

/-- **The search on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (32 + KB C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {p f t : ℕ}
    {T : List (Equiv.Perm (Fin p))} (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = p)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hs : Holds w x.mem (x.regs (gr pS)) (PermGroup.order O T))
    (hse : blockEnd w (x.regs (gr pS)) (PermGroup.order O T) ≤ f) (ht : x.regs (gr tt) = t)
    (htw : Fits w t) (hfit : Fits w (f + alloc C p T.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C p T.length) ∧
      y.regs (gr fnd) = (if (pickIdx O (PermGroup.order O T) t
        (searchCands O T (PermGroup.order O T))).isSome then 1 else 0) ∧
      (∀ H, pickIdx O (PermGroup.order O T) t (searchCands O T (PermGroup.order O T)) = some H →
        PermListAt w y.mem (y.regs (gr res)) H (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C p T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (32 + KB C), q.val < 6 → y.regs (gr q) = x.regs (gr q)) ∧
      ∀ j, (∀ i, gr i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hn hbeta hhalf hT hs hse ht htw hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SearchW

end ShortestVectorLIP.WordRAM.KL90W
