import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval2

/-!
# Removing the solvable radical on the word RAM, part 3: the stabilizer test and the search

Continuation of `WordRAM/Groups/RadicalRemoval.lean` and `RadicalRemoval2.lean` (Lemma 9).

* `StabTestW` (`96 + (C.r + 16)` registers, those of `OrderW`): the generators `chainPerms O S βs`
  of the pointwise stabilizer chain through a word array of points (`PruneW`, then for each point
  `OrderW.front` (Schreier generators, their permutations) and `OrderW.middle` (pruning)), and
  their number in `res`. By `stabTest_eq_chainPerms`, `stabTest O Rg pts` holds exactly when this
  number is `0` for `S = Rg.map (combPerm Rg)`.
  `time C N s np = PruneW.time C N s + np (stepTime C N + 2) + 20`, with `stepTime C N` one level
  at the worst sizes (`N²` generators, `N³` Schreier generators).
* `SearchW` (`40 + (96 + (C.r + 16))` registers; `StabTestW` in the bank `40, …`): the search
  `radicalPoint? O Rg` of Lemma 9. The candidates are the indices `t < (3^d)³ (2^d)³` of
  `searchSpace d` (`searchSpace_eq` via `getElem_searchSpace`); for each, the six points
  `zPoints (searchAt d t)` are decoded into a word array and `StabTestW` runs on
  `Rg.map (combPerm Rg)` (degree `3^d + (3^d + 2^d)`), stopping at the first index whose chain is
  empty. The memory above the six points is reused for every test, so
  `alloc C d s = 6 + (3^d)³ (2^d)³ + deg d + StabTestW.alloc C (deg d) s 6` (the count is included
  only so that the index fits a word) and
  `time C d s = (3^d)³ (2^d)³ (StabTestW.time C (deg d) s 6 + 62) + 5 d + 40`.

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`, in the namespace
`RadicalRemovalW`. The membership code is called only inside `PruneW` (through `OrderW.middle`),
which uses only its flag; every array is
allocated at the frontier after the calls that precede it, so the hazard of reserved cells does not
arise. No numbered lemma of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RadicalRemovalW

/-! ### `StabTestW`: the generator lists of a pointwise stabilizer chain -/

namespace StabTestW

open Algorithm Algorithm.PermGroup

variable {O : MembershipOracle}

section Regs

variable {C : MembershipCode O}

/-- Input: the generators (`PermListAt`; preserved). -/
abbrev pS : Fin (96 + OrderW.bk C) := OrderW.pS
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (96 + OrderW.bk C) := OrderW.nn
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (96 + OrderW.bk C) := OrderW.beta
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (96 + OrderW.bk C) := OrderW.half
/-- The frontier. -/
abbrev frontier : Fin (96 + OrderW.bk C) := OrderW.frontier
/-- Output: the number of generators after the chain. -/
abbrev res : Fin (96 + OrderW.bk C) := OrderW.res
/-- The address of the current generators. -/
abbrev pP : Fin (96 + OrderW.bk C) := OrderW.pP
/-- The current point. -/
abbrev kk : Fin (96 + OrderW.bk C) := OrderW.kk
/-- Scratch. -/
abbrev tmp : Fin (96 + OrderW.bk C) := OrderW.tmp
/-- Constant one. -/
abbrev one : Fin (96 + OrderW.bk C) := OrderW.one
/-- Constant zero. -/
abbrev zero : Fin (96 + OrderW.bk C) := OrderW.zero
/-- The index of the current point. -/
abbrev ii : Fin (96 + OrderW.bk C) := ⟨17, by omega⟩
/-- Input: the address of the points (a word array; preserved). -/
abbrev pts : Fin (96 + OrderW.bk C) := ⟨18, by omega⟩
/-- Input: the number of points (preserved). -/
abbrev np : Fin (96 + OrderW.bk C) := ⟨19, by omega⟩

end Regs

/-- One point: its Schreier generators (`OrderW.front`) and their pruned permutations
(`OrderW.middle`). -/
def body (C : MembershipCode O) : Code .standard (96 + OrderW.bk C) := ram[
  tmp ← pts + ii; kk ← *tmp; ⟪OrderW.front⟫; ⟪OrderW.middle C⟫; ii ← ii + one ]

/-- All points. -/
def loop (C : MembershipCode O) : Code .standard (96 + OrderW.bk C) := .loop (.lt ii np) (body C)

/-- **The chain through the points**: prune the generators, then one level per point; `res` gets
the number of generators left. -/
def program (C : MembershipCode O) : Code .standard (96 + OrderW.bk C) := ram[
  one ← #1; zero ← #0;
  OrderW.qPl ← pS; OrderW.qBeta ← beta; OrderW.qHalf ← half; OrderW.qFr ← frontier;
  ⟪OrderW.pruneCode C⟫; pP ← OrderW.qRes; frontier ← OrderW.qFr;
  ii ← #0; ⟪loop C⟫; tmp ← *pP; res ← tmp ]

/-- The instruction bound of one level, for degree `N`. -/
def stepTime (C : MembershipCode O) (N : ℕ) : ℕ :=
  SchreierW.time N (N * N) + PermProgToListW.time (N * (N * N)) +
    PruneW.time C N (N * (N * N)) + 40

/-- The cells allocated by one level, for degree `N`. -/
def stepAlloc (C : MembershipCode O) (N : ℕ) : ℕ :=
  SchreierW.alloc N (N * N) + (1 + N * (N * N)) + PruneW.alloc C N (N * (N * N))

/-- The instruction bound, for degree `N`, `s` generators and `np` points. -/
def time (C : MembershipCode O) (N s np : ℕ) : ℕ :=
  PruneW.time C N s + np * (stepTime C N + 2) + 20

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (N s np : ℕ) : ℕ :=
  PruneW.alloc C N s + np * stepAlloc C N

/-- The generators after the first `j` points. -/
def chainAt (O : MembershipOracle) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (βs : List (Fin N))
    (j : ℕ) : List (Equiv.Perm (Fin N)) :=
  (βs.take j).foldl (fun ps β => prune O ((schreier ps β).map Prod.fst)) (prune O S)

/-- One more point. -/
theorem chainAt_succ (O : MembershipOracle) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) {j : ℕ} (hj : j < βs.length) :
    chainAt O S βs (j + 1) = prune O ((schreier (chainAt O S βs j) βs[j]).map Prod.fst) := by
  unfold chainAt
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

/-- All points. -/
theorem chainAt_length (O : MembershipOracle) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) : chainAt O S βs βs.length = RadicalF.chainPerms O S βs := by
  unfold chainAt RadicalF.chainPerms
  rw [List.take_length]

/-- The current generators are pruned, hence at most `N²`. -/
theorem chainAt_length_le (O : MembershipOracle) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) (j : ℕ) : (chainAt O S βs j).length ≤ N * N := by
  rcases j with _ | j
  · simp only [chainAt, List.take_zero, List.foldl_nil]
    exact length_prune_le_sq O S
  · rcases Nat.lt_or_ge j βs.length with hj | hj
    · rw [chainAt_succ O S βs hj]
      exact length_prune_le_sq O _
    · have e : chainAt O S βs (j + 1) = chainAt O S βs βs.length := by
        unfold chainAt
        rw [List.take_of_length_le (by omega), List.take_length]
      rw [e]
      rcases hl : βs.length with _ | l
      · simp only [chainAt, List.take_zero, List.foldl_nil]
        exact length_prune_le_sq O S
      · rw [chainAt_succ O S βs (by omega)]
        exact length_prune_le_sq O _

/-- **The invariant of the levels** before the point with index `j`. -/
structure LoopInv (C : MembershipCode O) (w : ℕ) (x : Data (96 + OrderW.bk C)) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (βs : List (Fin N)) (f A P : ℕ) (j : ℕ)
    (y : Data (96 + OrderW.bk C)) : Prop where
  pS_eq : y.regs pS = x.regs pS
  nn_eq : y.regs nn = N
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  pts_eq : y.regs pts = P
  np_eq : y.regs np = βs.length
  ii_eq : y.regs ii = j
  j_le : j ≤ βs.length
  mem_lt : ∀ c < f, y.mem c = x.mem c
  cur : PermListAt w y.mem (y.regs pP) (chainAt O S βs j) (y.regs frontier)
  lo : f ≤ y.regs frontier
  hi : y.regs frontier + (βs.length - j) * stepAlloc C N ≤ f + A

set_option maxHeartbeats 1000000 in
/-- **One level** at the point with index `j < |βs|`. -/
theorem body_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (96 + OrderW.bk C)}
    {N f A P : ℕ} {S : List (Equiv.Perm (Fin N))} {βs : List (Fin N)}
    (hpts : ∀ j (hj : j < βs.length), x.mem (P + j) = (βs[j] : ℕ)) (hPf : P + βs.length ≤ f)
    (hfit : Fits w (f + A)) {j : ℕ} {y : Data (96 + OrderW.bk C)}
    (hy : LoopInv C w x S βs f A P j y) (hj : j < βs.length) :
    ∃ z, ExecWithin w (body C) y z (stepTime C N) ∧ LoopInv C w x S βs f A P (j + 1) z := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have e : βs.length - j = βs.length - (j + 1) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul] at hhi
  set ps := chainAt O S βs j with hps_def
  set β := βs[j] with hβ
  have hs : ps.length ≤ N * N := chainAt_length_le O S βs j
  have hsch : (schreier ps β).length ≤ N * ps.length := by
    rw [length_schreier]
    exact Nat.mul_le_mul_right _ (length_orbitTransversal_le ps _)
  have hNs : N * ps.length ≤ N * (N * N) := Nat.mul_le_mul_left N hs
  have hSA := OrderW.schreier_alloc_mono N hs
  have hPA := OrderW.prune_alloc_mono C N (show (schreier ps β).length ≤ N * (N * N) by omega)
  have hST := OrderW.schreier_time_mono N hs
  have hPT := OrderW.prune_time_mono C N (show (schreier ps β).length ≤ N * (N * N) by omega)
  have hIA : stepAlloc C N = SchreierW.alloc N (N * N) + (1 + N * (N * N)) +
      PruneW.alloc C N (N * (N * N)) := rfl
  have hPA0 : 2 + 2 * (schreier ps β).length ≤ PruneW.alloc C N (schreier ps β).length := by
    unfold PruneW.alloc; omega
  have hCT : PermProgToListW.time (N * ps.length) ≤ PermProgToListW.time (N * (N * N)) := by
    unfold PermProgToListW.time; omega
  have hpj : y.mem (P + j) = (β : ℕ) := by rw [hy.mem_lt _ (by omega), hpts j hj]
  have f₁ : Fits w (P + j) := hfit.of_le (by omega)
  -- the point
  unfold body
  wram_exec [hy.pts_eq, hy.ii_eq, hpj]
  refine WP.name fun y₁ hy₁ => ?_
  have hcur : PermListAt w y₁.mem (y₁.regs pP) ps F := by
    subst hy₁; wram_simp; rw [← hF]; exact hy.cur
  obtain ⟨z₁, hz₁, hp₁⟩ := OrderW.front_exec y₁ (N := N) (ps := ps) (β := β)
    (by subst hy₁; wram_simp [hF]) (by subst hy₁; wram_simp [hy.nn_eq])
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hy.zero_eq])
    (by subst hy₁; wram_simp [hy.one_eq]) hcur (hfit.of_le (by omega))
  refine WP.of_execWithin hz₁ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F', z₁.regs OrderW.frontier = F' := ⟨_, rfl⟩
  have hfr₁ := hp₁.fr_eq
  have hlo₁ := hp₁.lo
  have hhi₁ := hp₁.hi
  rw [hF₂] at hfr₁
  have keep₁ : ∀ i : Fin (96 + OrderW.bk C), i.val < 20 → i ≠ OrderW.pQ → i ≠ OrderW.frontier →
      i ≠ OrderW.lq → i ≠ OrderW.ls → i ≠ OrderW.olen → i ≠ OrderW.pC → z₁.regs i = y₁.regs i :=
    hp₁.keep
  have z₁beta : z₁.regs OrderW.beta = radix w := by
    rw [keep₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₁; wram_simp [hy.beta_eq]
  have z₁half : z₁.regs OrderW.half = w / 2 := by
    rw [keep₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₁; wram_simp [hy.half_eq]
  have hconv : PermListAt w z₁.mem (z₁.regs OrderW.pC) ((schreier ps β).map Prod.fst) F₂ := by
    rw [← hF₂]; exact hp₁.conv
  obtain ⟨z₂, hz₂, hp₂⟩ := OrderW.middle_exec C hw z₁ (N := N) hF₂ z₁beta z₁half hconv
    (hfit.of_le (by rw [List.length_map]; omega))
  refine WP.seq (WP.of_execWithin hz₂ ?_)
  obtain ⟨F₃, hF₃⟩ : ∃ F', z₂.regs OrderW.frontier = F' := ⟨_, rfl⟩
  have hfr₂ := hp₂.fr_eq
  rw [hF₃, List.length_map] at hfr₂
  have k₂ : ∀ i : Fin (96 + OrderW.bk C), i.val < 20 → i ≠ OrderW.pP → i ≠ OrderW.frontier →
      i ≠ OrderW.pQ → i ≠ OrderW.lq → i ≠ OrderW.ls → i ≠ OrderW.olen → i ≠ OrderW.pC →
      z₂.regs i = y₁.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    (hp₂.keep i hi h₁ h₂).trans (keep₁ i hi h₃ h₂ h₄ h₅ h₆ h₇)
  have z₂ii : z₂.regs ii = j := by
    rw [k₂ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₁; wram_simp [hy.ii_eq]
  have z₂one : z₂.regs one = 1 := by
    rw [k₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₁; wram_simp [hy.one_eq]
  have m₂ : ∀ c < F, z₂.mem c = y.mem c := fun c hc => by
    rw [hp₂.mem_eq c (by omega), hp₁.mem_eq c hc]
    subst hy₁; rfl
  have f₂ : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [z₂ii, z₂one]
  have hkeep : ∀ i : Fin (96 + OrderW.bk C), i.val < 20 → i ≠ OrderW.pP → i ≠ OrderW.frontier →
      i ≠ OrderW.pQ → i ≠ OrderW.lq → i ≠ OrderW.ls → i ≠ OrderW.olen → i ≠ OrderW.pC →
      i ≠ tmp → i ≠ kk → i ≠ ii → (z₂.set ii (j + 1)).regs i = y.regs i := by
    intro i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [Data.set_regs_of_ne h₁₀, k₂ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇]
    subst hy₁
    rw [Data.set_regs_of_ne h₉, Data.set_regs_of_ne h₈]
  refine ⟨by unfold stepTime; rw [List.length_map] at *; omega, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, by omega, fun c hc => ?_, ?_, ?_, ?_⟩
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.pS_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.nn_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.beta_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.half_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.one_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.zero_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.pts_eq
  · rw [hkeep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]; exact hy.np_eq
  · wram_simp
    rw [m₂ c (by omega), hy.mem_lt c hc]
  · wram_simp
    rw [chainAt_succ O S βs hj]
    have h := hp₂.cur
    rw [hp₂.pP_eq, hF₃] at h
    rw [hp₂.pP_eq, hF₃]
    exact h
  · have hz₂fr : z₂.regs frontier = F₂ + 2 + 2 * (schreier ps β).length := hF₃.trans hfr₂
    wram_simp; omega
  · have hz₂fr : z₂.regs frontier = F₂ + 2 + 2 * (schreier ps β).length := hF₃.trans hfr₂
    wram_simp; omega

set_option maxHeartbeats 1000000 in
/-- **The generators of a pointwise stabilizer chain** (refines `chainPerms`, hence `stabTest`).
With generators `S` of degree `N` at `pS` (`PermListAt`) and points `βs` at `pts` (a word array of
`|βs|` words, `|βs|` in `np`), all below the frontier `f`, `N` in `nn`, `radix w` in `beta`,
`w / 2` in `half`, `w ≥ 2` and `f + alloc C N |S| |βs|` fitting a word, `program` computes the
generator lists of the chain through `βs` (`PruneW`, then `OrderW.front` and `OrderW.middle` per
point: `prune O S`, then `prune O ((schreier ps β).map Prod.fst)`), leaves the last one
`chainPerms O S βs` at the address in `pP` (`PermListAt`) and its length in `res`, within
`time C N |S| |βs|` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (96 + OrderW.bk C))
    {N f P : ℕ} {S : List (Equiv.Perm (Fin N))} {βs : List (Fin N)}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hpts : x.regs pts = P) (hnp : x.regs np = βs.length)
    (hS : PermListAt w x.mem (x.regs pS) S f)
    (hP : ∀ j (hj : j < βs.length), x.mem (P + j) = (βs[j] : ℕ)) (hPf : P + βs.length ≤ f)
    (hfit : Fits w (f + alloc C N S.length βs.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length βs.length) ∧
      y.regs res = (RadicalF.chainPerms O S βs).length ∧
      PermListAt w y.mem (y.regs pP) (RadicalF.chainPerms O S βs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N S.length βs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pS = x.regs pS ∧ y.regs nn = N ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pts = P ∧
      y.regs np = βs.length := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  rw [hP0] at hS
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := OrderW.qroles C
  have hal : alloc C N S.length βs.length = PruneW.alloc C N S.length + βs.length * stepAlloc C N :=
    rfl
  have hPA0 : 2 + 2 * S.length ≤ PruneW.alloc C N S.length := by unfold PruneW.alloc; omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hP0, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PruneW.exec C hw (x₁.comap (OrderW.pbank C)) (N := N) (ps := S) (f := f)
      (by show x₁.regs OrderW.qFr = f; subst hx₁; wram_simp)
      (by show x₁.regs OrderW.qBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs OrderW.qHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs OrderW.qPl) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      (hfit.of_le (by omega)))
    renamed (OrderW.pbank_injective C) with u₁ ⟨⟨hres₁, hout₁, -, -, hfr₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (96 + OrderW.bk C), i.val < 96 → u₁.regs i = x₁.regs i :=
    fun i hi => hframe₁ i fun j => OrderW.pbank_ne C j i hi
  have hout₁' : PermListAt w u₁.mem f (prune O S) (f + 2 + 2 * S.length) := by
    rw [← hfr₁]; exact hout₁
  wram_exec [hres₁, hfr₁]
  refine WP.name fun x₂ hx₂ => ?_
  have hI₀ : LoopInv C w x S βs f (alloc C N S.length βs.length) P 0 x₂ := by
    subst hx₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, Nat.zero_le _, fun c hc => ?_, ?_,
      by wram_simp; omega, by wram_simp; omega⟩
    · wram_simp; rw [k₁ pS (by simp)]; subst hx₁; wram_simp [hP0]
    · wram_simp; rw [k₁ nn (by simp)]; subst hx₁; wram_simp [hn]
    · wram_simp; rw [k₁ beta (by simp)]; subst hx₁; wram_simp [hbeta]
    · wram_simp; rw [k₁ half (by simp)]; subst hx₁; wram_simp [hhalf]
    · wram_simp; rw [k₁ one (by simp)]; subst hx₁; wram_simp
    · wram_simp; rw [k₁ zero (by simp)]; subst hx₁; wram_simp
    · wram_simp; rw [k₁ pts (by simp)]; subst hx₁; wram_simp [hpts]
    · wram_simp; rw [k₁ np (by simp)]; subst hx₁; wram_simp [hnp]
    · wram_simp; rw [hmem₁ c hc, em₁]
    · wram_simp
      simp only [chainAt, List.take_zero, List.foldl_nil]
      exact hout₁'
  obtain ⟨x₃, hx₃, hI₃, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := np)
    (body := body C) (N := βs.length) (T := stepTime C N)
    (fun j y => LoopInv C w x S βs f (alloc C N S.length βs.length) P j y)
    (fun y hy => hy.np_eq)
    (fun y hy hlt => by
      obtain ⟨z, hz, hz'⟩ := body_exec C hw hP hPf hfit hy hlt
      exact ⟨z, hz, hz', hz'.ii_eq⟩)
    (by rw [hI₀.ii_eq]; exact Nat.zero_le _) (by rw [hI₀.ii_eq]; exact hI₀)
  rw [hI₀.ii_eq, Nat.sub_zero] at hx₃
  refine WP.of_execWithin hx₃ ?_
  have hcur := hI₃.cur
  rw [chainAt_length] at hcur
  have hlen : x₃.mem (x₃.regs pP) = (RadicalF.chainPerms O S βs).length := hcur.2.1
  have hhi := hI₃.hi
  rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hhi
  wram_exec [hlen]
  refine ⟨by unfold time; omega, by wram_simp, by wram_simp; exact hcur, by wram_simp; exact hI₃.lo,
    by wram_simp; exact hhi, fun c hc => by wram_simp; exact hI₃.mem_lt c hc,
    by wram_simp [hI₃.pS_eq], by wram_simp [hI₃.nn_eq], by wram_simp [hI₃.beta_eq],
    by wram_simp [hI₃.half_eq], by wram_simp [hI₃.pts_eq], by wram_simp [hI₃.np_eq]⟩

/-- `StabTestW.exec` on renamed registers. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (96 + OrderW.bk C) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f P : ℕ} {S : List (Equiv.Perm (Fin N))}
    {βs : List (Fin N)} (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hpts : x.regs (g pts) = P) (hnp : x.regs (g np) = βs.length)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f)
    (hP : ∀ j (hj : j < βs.length), x.mem (P + j) = (βs[j] : ℕ)) (hPf : P + βs.length ≤ f)
    (hfit : Fits w (f + alloc C N S.length βs.length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N S.length βs.length) ∧
      y.regs (g res) = (RadicalF.chainPerms O S βs).length ∧
      PermListAt w y.mem (y.regs (g pP)) (RadicalF.chainPerms O S βs) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc C N S.length βs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pS) = x.regs (g pS) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pts) = P ∧
      y.regs (g np) = βs.length ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hn hbeta hhalf hpts hnp hS hP hPf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end StabTestW

/-! ### `SearchW`: the search of Lemma 9 -/

namespace SearchW

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle}

/-- The bank of `StabTestW`: its register `j` is register `40 + j`. -/
abbrev sbank (C : MembershipCode O) (j : Fin (96 + OrderW.bk C)) :
    Fin (40 + (96 + OrderW.bk C)) :=
  ⟨40 + j.val, by omega⟩

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)

theorem sbank_ne (C : MembershipCode O) (j : Fin (96 + OrderW.bk C))
    {q : Fin (40 + (96 + OrderW.bk C))} (hq : q.val < 40) : sbank C j ≠ q := fun h => by
  have := congrArg Fin.val h
  simp only at this
  omega

section Regs

variable {C : MembershipCode O}

/-- Input: the address of the combined images of the radical generators (`PermListAt`;
preserved). -/
abbrev pL : Fin (40 + (96 + OrderW.bk C)) := ⟨0, by omega⟩
/-- Input: the dimension `d` (preserved). -/
abbrev nd : Fin (40 + (96 + OrderW.bk C)) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (40 + (96 + OrderW.bk C)) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (40 + (96 + OrderW.bk C)) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (40 + (96 + OrderW.bk C)) := ⟨4, by omega⟩
/-- Output: `1` if a point passes the test and `0` otherwise. -/
abbrev found : Fin (40 + (96 + OrderW.bk C)) := ⟨5, by omega⟩
/-- Output: the index of the first passing point. -/
abbrev zidx : Fin (40 + (96 + OrderW.bk C)) := ⟨6, by omega⟩
/-- The index of the current point. -/
abbrev idx : Fin (40 + (96 + OrderW.bk C)) := ⟨7, by omega⟩
/-- The number of points, `(3^d)³ (2^d)³`. -/
abbrev lim : Fin (40 + (96 + OrderW.bk C)) := ⟨8, by omega⟩
/-- `3^d`. -/
abbrev n3 : Fin (40 + (96 + OrderW.bk C)) := ⟨9, by omega⟩
/-- `2^d`. -/
abbrev n2 : Fin (40 + (96 + OrderW.bk C)) := ⟨10, by omega⟩
/-- The degree `3^d + 3^d + 2^d`. -/
abbrev nn : Fin (40 + (96 + OrderW.bk C)) := ⟨11, by omega⟩
/-- `(2^d)³`. -/
abbrev m2 : Fin (40 + (96 + OrderW.bk C)) := ⟨12, by omega⟩
/-- `3^d · 3^d`. -/
abbrev s3 : Fin (40 + (96 + OrderW.bk C)) := ⟨13, by omega⟩
/-- `2^d · 2^d`. -/
abbrev s2 : Fin (40 + (96 + OrderW.bk C)) := ⟨14, by omega⟩
/-- The first part of the index. -/
abbrev u : Fin (40 + (96 + OrderW.bk C)) := ⟨15, by omega⟩
/-- The second part of the index. -/
abbrev v : Fin (40 + (96 + OrderW.bk C)) := ⟨16, by omega⟩
/-- Scratch. -/
abbrev t : Fin (40 + (96 + OrderW.bk C)) := ⟨17, by omega⟩
/-- Address scratch. -/
abbrev a : Fin (40 + (96 + OrderW.bk C)) := ⟨18, by omega⟩
/-- The address of the six points (the initial frontier). -/
abbrev pts : Fin (40 + (96 + OrderW.bk C)) := ⟨19, by omega⟩
/-- Constant six. -/
abbrev six : Fin (40 + (96 + OrderW.bk C)) := ⟨20, by omega⟩
/-- Constant one. -/
abbrev one : Fin (40 + (96 + OrderW.bk C)) := ⟨21, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (40 + (96 + OrderW.bk C)) := ⟨22, by omega⟩
/-- Constant two. -/
abbrev two : Fin (40 + (96 + OrderW.bk C)) := ⟨23, by omega⟩
/-- Constant three. -/
abbrev three : Fin (40 + (96 + OrderW.bk C)) := ⟨24, by omega⟩
/-- Loop index of the powers. -/
abbrev i : Fin (40 + (96 + OrderW.bk C)) := ⟨25, by omega⟩
/-- The frontier of the tests, six cells after the points. -/
abbrev F6 : Fin (40 + (96 + OrderW.bk C)) := ⟨26, by omega⟩
/-- Bank register `StabTestW.pS`. -/
abbrev sPS : Fin (40 + (96 + OrderW.bk C)) := ⟨40, by omega⟩
/-- Bank register `StabTestW.nn`. -/
abbrev sNn : Fin (40 + (96 + OrderW.bk C)) := ⟨41, by omega⟩
/-- Bank register `StabTestW.beta`. -/
abbrev sBeta : Fin (40 + (96 + OrderW.bk C)) := ⟨42, by omega⟩
/-- Bank register `StabTestW.half`. -/
abbrev sHalf : Fin (40 + (96 + OrderW.bk C)) := ⟨43, by omega⟩
/-- Bank register `StabTestW.frontier`. -/
abbrev sFr : Fin (40 + (96 + OrderW.bk C)) := ⟨44, by omega⟩
/-- Bank register `StabTestW.res`. -/
abbrev sRes : Fin (40 + (96 + OrderW.bk C)) := ⟨45, by omega⟩
/-- Bank register `StabTestW.pts`. -/
abbrev sPts : Fin (40 + (96 + OrderW.bk C)) := ⟨58, by omega⟩
/-- Bank register `StabTestW.np`. -/
abbrev sNp : Fin (40 + (96 + OrderW.bk C)) := ⟨59, by omega⟩

end Regs

/-- `StabTestW` in its bank. -/
def stabCode (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) :=
  (StabTestW.program C).rename (sbank C)

/-- `n3 ← 3 n3`, `n2 ← 2 n2`. -/
def powBody (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) := ram[
  n3 ← n3 * three; n2 ← n2 * two; i ← i + one ]

/-- `3^d` and `2^d`. -/
def powLoop (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) :=
  .loop (.lt i nd) (powBody C)

/-- The setup: constants, powers, the number of points, the six cells for the points. -/
def setup (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; six ← #6; n3 ← #1; n2 ← #1; i ← #0;
  ⟪powLoop C⟫; nn ← n3 + n3; nn ← nn + n2; s3 ← n3 * n3; s2 ← n2 * n2; m2 ← s2 * n2;
  lim ← s3 * n3; lim ← lim * m2; pts ← frontier; F6 ← pts + six; found ← #0; zidx ← #0;
  idx ← #0 ]

/-- The six points of the index `idx` (`zPoints (searchAt d idx)`), written at `pts`. -/
def decode (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) := ram[
  u ← idx / m2; v ← idx % m2;
  t ← u / s3; t ← t + n3; *pts ← t;
  t ← u / n3; t ← t % n3; t ← t + n3; a ← pts + one; *a ← t;
  t ← u % n3; t ← t + n3; a ← a + one; *a ← t;
  t ← v / s2; t ← t + n3; t ← t + n3; a ← a + one; *a ← t;
  t ← v / n2; t ← t % n2; t ← t + n3; t ← t + n3; a ← a + one; *a ← t;
  t ← v % n2; t ← t + n3; t ← t + n3; a ← a + one; *a ← t ]

/-- The stabilizer test of the six points (`StabTestW`). -/
def call (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) := ram[
  sPS ← pL; sNn ← nn; sBeta ← beta; sHalf ← half; sFr ← F6; sPts ← pts; sNp ← six;
  ⟪stabCode C⟫ ]

/-- One candidate: stop at the first passing one. -/
def body (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) := ram[
  ⟪decode C⟫; ⟪call C⟫;
  if sRes = zero then [ found ← one; zidx ← idx; idx ← lim ] else [ idx ← idx + one ] ]

/-- All candidates. -/
def loop (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) :=
  .loop (.lt idx lim) (body C)

/-- **The search** (refines `radicalPoint?`). -/
def program (C : MembershipCode O) : Code .standard (40 + (96 + OrderW.bk C)) := ram[
  ⟪setup C⟫; ⟪loop C⟫; frontier ← F6 ]

/-- The degree of the combined action. -/
def deg (D : ℕ) : ℕ := 3 ^ D + (3 ^ D + 2 ^ D)

/-- The number of candidates. -/
def count (D : ℕ) : ℕ := (3 ^ D) ^ 3 * (2 ^ D) ^ 3

/-- The instruction bound of one candidate. -/
def bodyTime (C : MembershipCode O) (D s : ℕ) : ℕ := StabTestW.time C (deg D) s 6 + 60

/-- The instruction bound, for dimension `D` and `s` radical generators. -/
def time (C : MembershipCode O) (D s : ℕ) : ℕ := count D * (bodyTime C D s + 2) + 5 * D + 40

/-- The cells allocated (the six points and the scratch of one test; the number of candidates is
included so that every counter fits). -/
def alloc (C : MembershipCode O) (D s : ℕ) : ℕ :=
  6 + count D + deg D + StabTestW.alloc C (deg D) s 6

/-- The test at the index `j`. -/
def test (O : MembershipOracle) {D : ℕ} (Rg : List (GL (Fin D) ℤ)) (j : ℕ) (hj : j < count D) :
    Bool :=
  stabTest O Rg (zPoints (RadicalF.searchAt D j hj))

/-- The registers fixed by the setup. -/
structure SFixed (C : MembershipCode O) (x : Data (40 + (96 + OrderW.bk C))) (D f : ℕ)
    (y : Data (40 + (96 + OrderW.bk C))) : Prop where
  pL_eq : y.regs pL = x.regs pL
  nd_eq : y.regs nd = D
  beta_eq : y.regs beta = x.regs beta
  half_eq : y.regs half = x.regs half
  fr_eq : y.regs frontier = f
  lim_eq : y.regs lim = (3 ^ D) ^ 3 * (2 ^ D) ^ 3
  n3_eq : y.regs n3 = 3 ^ D
  n2_eq : y.regs n2 = 2 ^ D
  nn_eq : y.regs nn = 3 ^ D + (3 ^ D + 2 ^ D)
  m2_eq : y.regs m2 = (2 ^ D) ^ 3
  s3_eq : y.regs s3 = 3 ^ D * 3 ^ D
  s2_eq : y.regs s2 = 2 ^ D * 2 ^ D
  pts_eq : y.regs pts = f
  F6_eq : y.regs F6 = f + 6
  six_eq : y.regs six = 6
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0

/-- `SFixed` survives a call in the bank. -/
theorem SFixed.bank {C : MembershipCode O} {x y y' : Data (40 + (96 + OrderW.bk C))} {D f : ℕ}
    (h : SFixed C x D f y) (h' : ∀ q : Fin (40 + (96 + OrderW.bk C)), q.val < 40 →
      y'.regs q = y.regs q) : SFixed C x D f y' :=
  ⟨(h' _ (by simp)).trans h.pL_eq, (h' _ (by simp)).trans h.nd_eq, (h' _ (by simp)).trans h.beta_eq,
    (h' _ (by simp)).trans h.half_eq, (h' _ (by simp)).trans h.fr_eq,
    (h' _ (by simp)).trans h.lim_eq, (h' _ (by simp)).trans h.n3_eq,
    (h' _ (by simp)).trans h.n2_eq, (h' _ (by simp)).trans h.nn_eq,
    (h' _ (by simp)).trans h.m2_eq, (h' _ (by simp)).trans h.s3_eq,
    (h' _ (by simp)).trans h.s2_eq, (h' _ (by simp)).trans h.pts_eq,
    (h' _ (by simp)).trans h.F6_eq, (h' _ (by simp)).trans h.six_eq,
    (h' _ (by simp)).trans h.one_eq, (h' _ (by simp)).trans h.zero_eq⟩

/-- The registers that the loop writes. -/
def Scratch {C : MembershipCode O} (r : Fin (40 + (96 + OrderW.bk C))) : Prop :=
  40 ≤ r.val ∨ r = found ∨ r = zidx ∨ r = idx ∨ r = u ∨ r = v ∨ r = t ∨ r = a

instance {C : MembershipCode O} (r : Fin (40 + (96 + OrderW.bk C))) : Decidable (Scratch r) := by
  unfold Scratch; infer_instance

/-- `SFixed` survives writing a scratch register. -/
theorem SFixed.set {C : MembershipCode O} {x y : Data (40 + (96 + OrderW.bk C))} {D f : ℕ}
    (h : SFixed C x D f y) {r : Fin (40 + (96 + OrderW.bk C))} {val : ℕ}
    (hr : Scratch r := by simp [Scratch]) : SFixed C x D f (y.set r val) := by
  have e : ∀ q : Fin (40 + (96 + OrderW.bk C)), q.val < 40 → q ≠ found → q ≠ zidx →
      q ≠ idx → q ≠ u → q ≠ v → q ≠ t → q ≠ a → (y.set r val).regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇
    refine Data.set_regs_of_ne (fun hqr => ?_) val
    subst hqr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · omega
    · exact h₁ hr
    · exact h₂ hr
    · exact h₃ hr
    · exact h₄ hr
    · exact h₅ hr
    · exact h₆ hr
    · exact h₇ hr
  exact ⟨(e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.pL_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.nd_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.beta_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.half_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.fr_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.lim_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.n3_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.n2_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.nn_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.m2_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.s3_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.s2_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.pts_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.F6_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.six_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.one_eq,
    (e _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.zero_eq⟩

/-- `SFixed` survives a memory write. -/
theorem SFixed.write {C : MembershipCode O} {x y : Data (40 + (96 + OrderW.bk C))} {D f : ℕ}
    (h : SFixed C x D f y) {c val : ℕ} : SFixed C x D f (y.write c val) :=
  ⟨h.pL_eq, h.nd_eq, h.beta_eq, h.half_eq, h.fr_eq, h.lim_eq, h.n3_eq, h.n2_eq, h.nn_eq, h.m2_eq,
    h.s3_eq, h.s2_eq, h.pts_eq, h.F6_eq, h.six_eq, h.one_eq, h.zero_eq⟩

set_option maxHeartbeats 1000000 in
/-- **The setup.** -/
theorem setup_exec (C : MembershipCode O) {w : ℕ} (x : Data (40 + (96 + OrderW.bk C)))
    {D f s : ℕ} (hf : x.regs frontier = f) (hnd : x.regs nd = D)
    (hfit : Fits w (f + alloc C D s)) :
    ∃ y, ExecWithin w (setup C) x y (5 * D + 25) ∧ SFixed C x D f y ∧ y.regs found = 0 ∧
      y.regs idx = 0 ∧ y.mem = x.mem := by
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hcnt : (3 ^ D) ^ 3 * (2 ^ D) ^ 3 ≤ alloc C D s := by unfold alloc count deg; omega
  have hdeg : 3 ^ D + (3 ^ D + 2 ^ D) ≤ alloc C D s := by unfold alloc count deg; omega
  have e3 : 3 ^ D ≤ (3 ^ D) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : 2 ^ D ≤ (2 ^ D) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e3' : 1 ≤ (3 ^ D) ^ 3 := Nat.one_le_pow _ _ h3
  have e2' : 1 ≤ (2 ^ D) ^ 3 := Nat.one_le_pow _ _ h2
  have ec : (3 ^ D) ^ 3 ≤ (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := Nat.le_mul_of_pos_right _ e2'
  have ec' : (2 ^ D) ^ 3 ≤ (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := Nat.le_mul_of_pos_left _ e3'
  have hD : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₀ : Fits w 6 := hfit.of_le (by unfold alloc count deg; omega)
  have f₁ : Fits w (f + 6) := hfit.of_le (by unfold alloc count deg; omega)
  have fs3 : Fits w (3 ^ D * 3 ^ D) := hfit.of_le (by
    have : 3 ^ D * 3 ^ D ≤ (3 ^ D) ^ 3 := by nlinarith
    omega)
  have fs2 : Fits w (2 ^ D * 2 ^ D) := hfit.of_le (by
    have : 2 ^ D * 2 ^ D ≤ (2 ^ D) ^ 3 := by nlinarith
    omega)
  have fm2 : Fits w (2 ^ D * 2 ^ D * 2 ^ D) := hfit.of_le (by
    have : 2 ^ D * 2 ^ D * 2 ^ D = (2 ^ D) ^ 3 := by ring
    omega)
  have fl1 : Fits w (3 ^ D * 3 ^ D * 3 ^ D) := hfit.of_le (by
    have : 3 ^ D * 3 ^ D * 3 ^ D = (3 ^ D) ^ 3 := by ring
    omega)
  have fl2 : Fits w (3 ^ D * 3 ^ D * 3 ^ D * (2 ^ D * 2 ^ D * 2 ^ D)) := hfit.of_le (by
    have : 3 ^ D * 3 ^ D * 3 ^ D * (2 ^ D * 2 ^ D * 2 ^ D) = (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := by ring
    omega)
  have fd1 : Fits w (3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fd2 : Fits w (3 ^ D + 3 ^ D + 2 ^ D) := hfit.of_le (by omega)
  unfold setup
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have b₁ : y₁.regs nd = D := by subst hy₁; wram_simp [hnd]
  have b₂ : y₁.regs three = 3 := by subst hy₁; wram_simp
  have b₃ : y₁.regs two = 2 := by subst hy₁; wram_simp
  have b₄ : y₁.regs one = 1 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, gm, gr⟩, -⟩ := ExecWithin.loop_count (w := w) (index := i)
    (limit := nd) (body := powBody C) (N := D) (T := 3)
    (fun c y => y.regs n3 = 3 ^ c ∧ y.regs n2 = 2 ^ c ∧ y.mem = x.mem ∧
      ∀ r, r ≠ n3 → r ≠ n2 → r ≠ i → y.regs r = y₁.regs r)
    (fun y hy => (hy.2.2.2 nd (by simp) (by simp) (by simp)).trans b₁)
    (fun y hy hlt => by
      obtain ⟨e₁, e₂, e₇, er⟩ := hy
      have e₃ : y.regs nd = D := (er nd (by simp) (by simp) (by simp)).trans b₁
      have e₄ : y.regs three = 3 := (er three (by simp) (by simp) (by simp)).trans b₂
      have e₅ : y.regs two = 2 := (er two (by simp) (by simp) (by simp)).trans b₃
      have e₆ : y.regs one = 1 := (er one (by simp) (by simp) (by simp)).trans b₄
      obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
      rw [hc] at e₁ e₂ hlt ⊢
      have hp3 : 3 ^ c * 3 ≤ 3 ^ D := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp2 : 2 ^ c * 2 ≤ 2 ^ D := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have fa : Fits w (3 ^ c * 3) := hfit.of_le (by omega)
      have fb : Fits w (2 ^ c * 2) := hfit.of_le (by omega)
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold powBody
      wram_exec [e₁, e₄, e₂, e₅, hc, e₆]
      refine ⟨⟨by wram_simp; rw [pow_succ], by wram_simp; rw [pow_succ], by wram_simp [e₇],
        fun r h₁ h₂ h₃ => ?_⟩, by wram_simp⟩
      rw [Data.set_regs_of_ne h₃, Data.set_regs_of_ne h₂, Data.set_regs_of_ne h₁]
      exact er r h₁ h₂ h₃)
    (by rw [hy₁i]; exact Nat.zero_le _)
    (by
      rw [hy₁i]
      refine ⟨by subst hy₁; wram_simp; simp, by subst hy₁; wram_simp; simp,
        by subst hy₁; wram_simp, fun r _ _ _ => rfl⟩)
  have q : ∀ r, r ≠ n3 → r ≠ n2 → r ≠ i → y₂.regs r = y₁.regs r := gr
  have a₁ : y₂.regs one = 1 := (q one (by simp) (by simp) (by simp)).trans b₄
  have a₂ : y₂.regs six = 6 := (q six (by simp) (by simp) (by simp)).trans (by subst hy₁; wram_simp)
  have a₃ : y₂.regs frontier = f :=
    (q frontier (by simp) (by simp) (by simp)).trans (by subst hy₁; wram_simp [hf])
  have a₄ : y₂.regs pL = x.regs pL :=
    (q pL (by simp) (by simp) (by simp)).trans (by subst hy₁; wram_simp)
  have a₅ : y₂.regs nd = D := (q nd (by simp) (by simp) (by simp)).trans b₁
  have a₆ : y₂.regs beta = x.regs beta :=
    (q beta (by simp) (by simp) (by simp)).trans (by subst hy₁; wram_simp)
  have a₇ : y₂.regs half = x.regs half :=
    (q half (by simp) (by simp) (by simp)).trans (by subst hy₁; wram_simp)
  have a₈ : y₂.regs zero = 0 := (q zero (by simp) (by simp) (by simp)).trans (by subst hy₁; wram_simp)
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [g₁, g₂, a₁, a₂, a₃]
  refine ⟨?_, by wram_simp, by wram_simp, by wram_simp [gm]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [a₄]
  · wram_simp [a₅]
  · wram_simp [a₆]
  · wram_simp [a₇]
  · wram_simp [a₃]
  · wram_simp; ring
  · wram_simp [g₁]
  · wram_simp [g₂]
  · wram_simp; omega
  · wram_simp; ring
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp [a₂]
  · wram_simp [a₁]
  · wram_simp [a₈]

set_option maxHeartbeats 1000000 in
/-- **The six points** of the index `j` are written at `pts` (`zPoints_searchAt_val`). -/
theorem decode_exec (C : MembershipCode O) {w : ℕ} {x : Data (40 + (96 + OrderW.bk C))}
    (y : Data (40 + (96 + OrderW.bk C))) {D f s j : ℕ} (hF : SFixed C x D f y)
    (hj : y.regs idx = j) (hjc : j < (3 ^ D) ^ 3 * (2 ^ D) ^ 3)
    (hfit : Fits w (f + alloc C D s)) :
    ∃ z, ExecWithin w (decode C) y z 34 ∧ SFixed C x D f z ∧ z.regs idx = j ∧
      z.regs found = y.regs found ∧ z.regs zidx = y.regs zidx ∧
      (∀ e, (e < f ∨ f + 6 ≤ e) → z.mem e = y.mem e) ∧
      ∀ k (hk : k < 6), z.mem (f + k) =
        (((zPoints (RadicalF.searchAt D j hjc))[k]'(by simp [zPoints]; omega) :
          Fin (3 ^ D + (3 ^ D + 2 ^ D))) : ℕ) := by
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hal : alloc C D s = 6 + (3 ^ D) ^ 3 * (2 ^ D) ^ 3 + (3 ^ D + (3 ^ D + 2 ^ D)) +
      StabTestW.alloc C (3 ^ D + (3 ^ D + 2 ^ D)) s 6 := rfl
  set U := j / (2 ^ D) ^ 3 with hU
  set V := j % (2 ^ D) ^ 3 with hV
  have hUj : U ≤ j := Nat.div_le_self _ _
  have hVlt : V < (2 ^ D) ^ 3 := Nat.mod_lt _ (by positivity)
  have hVj : V ≤ j := Nat.mod_le _ _
  have e₁ : U / (3 ^ D * 3 ^ D) ≤ U := Nat.div_le_self _ _
  have e₂ : U / 3 ^ D % 3 ^ D < 3 ^ D := Nat.mod_lt _ h3
  have e₃ : U % 3 ^ D < 3 ^ D := Nat.mod_lt _ h3
  have e₄ : V / (2 ^ D * 2 ^ D) ≤ V := Nat.div_le_self _ _
  have e₅ : V / 2 ^ D % 2 ^ D < 2 ^ D := Nat.mod_lt _ h2
  have e₆ : V % 2 ^ D < 2 ^ D := Nat.mod_lt _ h2
  have e₇ : U / 3 ^ D ≤ U := Nat.div_le_self _ _
  have e₈ : V / 2 ^ D ≤ V := Nat.div_le_self _ _
  have fa : Fits w U := hfit.of_le (by omega)
  have fb : Fits w V := hfit.of_le (by omega)
  have fc : Fits w (U / (3 ^ D * 3 ^ D) + 3 ^ D) := hfit.of_le (by omega)
  have fd : Fits w (U / 3 ^ D) := hfit.of_le (by omega)
  have fe : Fits w (U / 3 ^ D % 3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have ff : Fits w (U % 3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fg : Fits w (V / (2 ^ D * 2 ^ D) + 3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fh : Fits w (V / 2 ^ D) := hfit.of_le (by omega)
  have fi : Fits w (V / 2 ^ D % 2 ^ D + 3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fj : Fits w (V % 2 ^ D + 3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fk : Fits w (f + 5) := hfit.of_le (by omega)
  have fl : Fits w (U / (3 ^ D * 3 ^ D)) := hfit.of_le (by omega)
  have fm : Fits w (U / 3 ^ D % 3 ^ D) := hfit.of_le (by omega)
  have fn : Fits w (U % 3 ^ D) := hfit.of_le (by omega)
  have fo : Fits w (V / (2 ^ D * 2 ^ D)) := hfit.of_le (by omega)
  have fp : Fits w (V / (2 ^ D * 2 ^ D) + 3 ^ D) := hfit.of_le (by omega)
  have fq : Fits w (V / 2 ^ D % 2 ^ D) := hfit.of_le (by omega)
  have fr : Fits w (V / 2 ^ D % 2 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fs : Fits w (V % 2 ^ D) := hfit.of_le (by omega)
  have ft : Fits w (V % 2 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have fu : Fits w (f + 1) := hfit.of_le (by omega)
  have fv : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have fw : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have fx : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have fy : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold decode
  wram_exec [hj, hF.m2_eq, hF.s3_eq, hF.n3_eq, hF.pts_eq, hF.one_eq, hF.s2_eq, hF.n2_eq]
  have hv := RadicalF.zPoints_searchAt_val (d := D) j hjc
  refine ⟨?_, by wram_simp [hj], by wram_simp, by wram_simp, fun e he => ?_, fun k hk => ?_⟩
  · repeat' (first | refine SFixed.set ?_ | refine SFixed.write ?_)
    exact hF
  · have h₀ : e ≠ f := by omega
    have h₁ : e ≠ f + 1 := by omega
    have h₂ : e ≠ f + 1 + 1 := by omega
    have h₃ : e ≠ f + 1 + 1 + 1 := by omega
    have h₄ : e ≠ f + 1 + 1 + 1 + 1 := by omega
    have h₅ : e ≠ f + 1 + 1 + 1 + 1 + 1 := by omega
    wram_simp
  · have key : ((zPoints (RadicalF.searchAt D j hjc))[k]'(by simp [zPoints]; omega) : ℕ) =
        ((zPoints (RadicalF.searchAt D j hjc)).map fun p => (p : ℕ))[k]'(by simp [zPoints]; omega) :=
      (List.getElem_map _).symm
    rw [key]
    simp only [hv]
    interval_cases k
    · simp only [List.getElem_cons_zero]
      wram_simp
      omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      wram_simp
      omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      wram_simp
      omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      wram_simp
      omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      wram_simp
      omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      wram_simp
      omega

/-- **The invariant of the search**: the fixed registers, memory below `f` unchanged, and either no
point passed so far (`found = 0`) or the first passing point is `zidx` and the search has
stopped (`found = 1`, `idx = count`). -/
structure LInv (C : MembershipCode O) (x : Data (40 + (96 + OrderW.bk C))) {D : ℕ}
    (Rg : List (GL (Fin D) ℤ)) (f : ℕ) (y : Data (40 + (96 + OrderW.bk C))) : Prop where
  fixed : SFixed C x D f y
  idx_le : y.regs idx ≤ (3 ^ D) ^ 3 * (2 ^ D) ^ 3
  mem_lt : ∀ c < f, y.mem c = x.mem c
  state : (y.regs found = 0 ∧ ∀ j < y.regs idx, ∀ hj : j < count D, test O Rg j hj = false) ∨
    (y.regs found = 1 ∧ y.regs idx = count D ∧ ∃ hz : y.regs zidx < count D,
      test O Rg (y.regs zidx) hz = true ∧ ∀ j < y.regs zidx, ∀ hj : j < count D,
        test O Rg j hj = false)

/-- The invariant after a passing candidate `j`. -/
theorem LInv.of_pass {C : MembershipCode O} {x y : Data (40 + (96 + OrderW.bk C))} {D f : ℕ}
    {Rg : List (GL (Fin D) ℤ)} (hF : SFixed C x D f y) (hm : ∀ c < f, y.mem c = x.mem c) {j : ℕ}
    (hjc : j < count D) (hfd : y.regs found = 1) (hidx : y.regs idx = count D)
    (hz : y.regs zidx = j) (ht : test O Rg j hjc = true)
    (hprev : ∀ j' < j, ∀ hj' : j' < count D, test O Rg j' hj' = false) : LInv C x Rg f y := by
  have key : ∀ k (hk : k < count D), k = j → test O Rg k hk = true := fun k hk e => by
    subst e; exact ht
  exact ⟨hF, by rw [hidx]; exact le_rfl, hm, Or.inr ⟨hfd, hidx, ⟨by rw [hz]; exact hjc,
    key _ _ hz, fun j' hj' hj'c => hprev j' (by rw [hz] at hj'; exact hj') hj'c⟩⟩⟩

/-- The invariant after a failing candidate `j`. -/
theorem LInv.of_fail {C : MembershipCode O} {x y : Data (40 + (96 + OrderW.bk C))} {D f : ℕ}
    {Rg : List (GL (Fin D) ℤ)} (hF : SFixed C x D f y) (hm : ∀ c < f, y.mem c = x.mem c) {j : ℕ}
    (hjc : j < count D) (hfd : y.regs found = 0) (hidx : y.regs idx = j + 1)
    (hall : ∀ j' < j + 1, ∀ hj' : j' < count D, test O Rg j' hj' = false) : LInv C x Rg f y :=
  ⟨hF, by rw [hidx]; exact hjc, hm, Or.inl ⟨hfd, by rw [hidx]; exact hall⟩⟩

set_option maxHeartbeats 2000000 in
/-- **One candidate**: decode, test (`StabTestW`), and stop if it passes. -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (40 + (96 + OrderW.bk C))}
    {D f : ℕ} {Rg : List (GL (Fin D) ℤ)}
    (hL : PermListAt w x.mem (x.regs pL) (Rg.map (combPerm Rg)) f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hfit : Fits w (f + alloc C D Rg.length)) (y : Data (40 + (96 + OrderW.bk C)))
    (hy : LInv C x Rg f y) (hc : y.regs idx < y.regs lim) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C D Rg.length) ∧ LInv C x Rg f z ∧
      (3 ^ D) ^ 3 * (2 ^ D) ^ 3 - z.regs idx < (3 ^ D) ^ 3 * (2 ^ D) ^ 3 - y.regs idx := by
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hcnt : count D = (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := rfl
  have hF := hy.fixed
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  have hjc : j < (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := by rw [← hj, ← hF.lim_eq]; exact hc
  have hal : alloc C D Rg.length = 6 + (3 ^ D) ^ 3 * (2 ^ D) ^ 3 + (3 ^ D + (3 ^ D + 2 ^ D)) +
      StabTestW.alloc C (3 ^ D + (3 ^ D + 2 ^ D)) Rg.length 6 := rfl
  have hst : y.regs found = 0 ∧ ∀ j' < j, ∀ hj' : j' < count D, test O Rg j' hj' = false := by
    rcases hy.state with h | h
    · rw [← hj]; exact h
    · exfalso; have := h.2.1; omega
  obtain ⟨y₁, hy₁, hF₁, hidx₁, hfound₁, hzidx₁, hm₁, hpts₁⟩ := decode_exec C y hF hj hjc hfit
  unfold body
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  set βs := zPoints (RadicalF.searchAt D j hjc) with hβs
  have hβl : βs.length = 6 := by simp [hβs, zPoints]
  have hLy : PermListAt w y₁.mem (x.regs pL) (Rg.map (combPerm Rg)) (f + 6) := by
    exact (hL.mono_mem fun c hc => by rw [hm₁ c (Or.inl hc), hy.mem_lt c hc]).mono (by omega)
  unfold call
  wram_exec [hF₁.pL_eq, hF₁.nn_eq, hF₁.beta_eq, hF₁.half_eq, hF₁.F6_eq, hF₁.pts_eq, hF₁.six_eq,
    hbeta, hhalf]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have c₁ : (y₂.comap (sbank C)).regs StabTestW.frontier = f + 6 := by
    show y₂.regs sFr = f + 6; subst hy₂; wram_simp
  have c₂ : (y₂.comap (sbank C)).regs StabTestW.nn = 3 ^ D + (3 ^ D + 2 ^ D) := by
    show y₂.regs sNn = 3 ^ D + (3 ^ D + 2 ^ D); subst hy₂; wram_simp
  have c₃ : (y₂.comap (sbank C)).regs StabTestW.beta = radix w := by
    show y₂.regs sBeta = radix w; subst hy₂; wram_simp
  have c₄ : (y₂.comap (sbank C)).regs StabTestW.half = w / 2 := by
    show y₂.regs sHalf = w / 2; subst hy₂; wram_simp
  have c₅ : (y₂.comap (sbank C)).regs StabTestW.pts = f := by
    show y₂.regs sPts = f; subst hy₂; wram_simp
  have c₆ : (y₂.comap (sbank C)).regs StabTestW.np = βs.length := by
    show y₂.regs sNp = βs.length; rw [hβl]; subst hy₂; wram_simp
  have c₇ : PermListAt w (y₂.comap (sbank C)).mem ((y₂.comap (sbank C)).regs StabTestW.pS)
      (Rg.map (combPerm Rg)) (f + 6) := by
    show PermListAt w y₂.mem (y₂.regs sPS) _ (f + 6)
    have e : y₂.regs sPS = x.regs pL := by subst hy₂; wram_simp
    rw [em₂, e]
    exact hLy
  have c₈ : ∀ k (hk : k < βs.length), (y₂.comap (sbank C)).mem (f + k) = (βs[k] : ℕ) := by
    intro k hk
    show y₂.mem (f + k) = _
    rw [em₂]
    exact hpts₁ k (by omega)
  wram_call (StabTestW.exec C hw (y₂.comap (sbank C)) (N := 3 ^ D + (3 ^ D + 2 ^ D))
      (f := f + 6) (P := f) (S := Rg.map (combPerm Rg)) (βs := βs) c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
      (by omega) (hfit.of_le (by rw [hβl, List.length_map]; omega)))
    renamed (sbank_injective C) with y₃ ⟨⟨hres₃, -, -, -, hm₃, -, -, -, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ q : Fin (40 + (96 + OrderW.bk C)), q.val < 40 → y₃.regs q = y₂.regs q :=
    fun q hq => hframe₃ q fun k => sbank_ne C k hq
  have hres₃' : y₃.regs sRes = (RadicalF.chainPerms O (Rg.map (combPerm Rg)) βs).length := hres₃
  have hF₂ : SFixed C x D f y₂ := by
    subst hy₂
    repeat' refine SFixed.set ?_
    exact hF₁
  have hF₃ := hF₂.bank k₃
  have y₃idx : y₃.regs idx = j := by rw [k₃ idx (by simp)]; subst hy₂; wram_simp [hidx₁]
  have hm₃' : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hm₃ c (by omega), em₂, hm₁ c (Or.inl hc), hy.mem_lt c hc]
  have htest : test O Rg j hjc =
      (RadicalF.chainPerms O (Rg.map (combPerm Rg)) βs).isEmpty :=
    RadicalF.stabTest_eq_chainPerms O Rg βs
  have hbt : StabTestW.time C (3 ^ D + (3 ^ D + 2 ^ D)) (Rg.map (combPerm Rg)).length βs.length =
      StabTestW.time C (deg D) Rg.length 6 := by rw [List.length_map, hβl]; rfl
  by_cases hpass : (RadicalF.chainPerms O (Rg.map (combPerm Rg)) βs).length = 0
  · have ht : test O Rg j hjc = true := by
      rw [htest, List.isEmpty_iff, ← List.length_eq_zero_iff]; exact hpass
    have hr0 : y₃.regs sRes = 0 := by rw [hres₃', hpass]
    wram_exec [hr0, hF₃.zero_eq, hF₃.one_eq, y₃idx, hF₃.lim_eq]
    refine ⟨by unfold bodyTime; omega, LInv.of_pass (j := j) ?_ (fun c hc => by wram_simp; exact hm₃' c hc)
      hjc (by wram_simp) (by wram_simp; rfl) (by wram_simp) ht hst.2, by wram_simp; omega⟩
    repeat' refine SFixed.set ?_
    exact hF₃
  · have ht : test O Rg j hjc = false := by
      rw [htest]
      cases hc' : (RadicalF.chainPerms O (Rg.map (combPerm Rg)) βs) with
      | nil => rw [hc'] at hpass; exact absurd rfl hpass
      | cons a l => rfl
    have hr0 : y₃.regs sRes ≠ 0 := by rw [hres₃']; exact hpass
    have fj : Fits w (j + 1) := hfit.of_le (by omega)
    obtain ⟨R, hR⟩ : ∃ R, y₃.regs sRes = R := ⟨_, rfl⟩
    have hR0 : R ≠ 0 := by rw [← hR]; exact hr0
    have y₃found : y₃.regs found = 0 := by
      rw [k₃ found (by simp)]; subst hy₂; wram_simp [hfound₁, hst.1]
    wram_exec [hR, hF₃.zero_eq, hR0, y₃idx, hF₃.one_eq]
    refine ⟨by unfold bodyTime; omega, LInv.of_fail (j := j) ?_ (fun c hc => by wram_simp; exact hm₃' c hc)
      hjc (by wram_simp [y₃found]) (by wram_simp) (fun j' hj' hj'c => ?_), by wram_simp; omega⟩
    · repeat' refine SFixed.set ?_
      exact hF₃
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact hst.2 j' h hj'c
      · exact ht

set_option maxHeartbeats 1000000 in
/-- **The search of Lemma 9** (refines `radicalPoint?` exactly). With the combined images
`Rg.map (combPerm Rg)` of the radical generators at `pL` (`PermListAt`, degree
`3^d + (3^d + 2^d)`) below the frontier `f`, `d` in `nd`, `radix w` in `beta`, `w / 2` in `half`,
`w ≥ 2`, and `f + alloc C d |Rg|` fitting a word, `program` runs the stabilizer test
(`StabTestW` on the six points `zPoints (searchAt d t)`) on the candidates `t = 0, 1, …` of the
search space (`searchSpace_eq`, at most `(3^d)³ (2^d)³` of them) until one passes, reusing the
memory above `f + 6` for every test. On exit, `found = 1` and `radicalPoint? O Rg =
some (searchAt d zidx)`, or `found = 0` and `radicalPoint? O Rg = none`. It runs within
`time C d |Rg|` instructions; the frontier ends at `f + 6`; memory below `f` and the input registers
are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + (96 + OrderW.bk C)))
    {D f : ℕ} {Rg : List (GL (Fin D) ℤ)} (hf : x.regs frontier = f) (hnd : x.regs nd = D)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hL : PermListAt w x.mem (x.regs pL) (Rg.map (combPerm Rg)) f)
    (hfit : Fits w (f + alloc C D Rg.length)) :
    ∃ y, ExecWithin w (program C) x y (time C D Rg.length) ∧
      ((radicalPoint? O Rg = none ∧ y.regs found = 0) ∨
        (∃ hz : y.regs zidx < count D,
          radicalPoint? O Rg = some (RadicalF.searchAt D (y.regs zidx) hz) ∧ y.regs found = 1)) ∧
      y.regs frontier = f + 6 ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs pL = x.regs pL ∧
      y.regs nd = D ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hcnt : count D = (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := rfl
  obtain ⟨y₁, hy₁, hF₁, hfound₁, hidx₁, hm₁⟩ := setup_exec C x hf hnd hfit
  have hI₁ : LInv C x Rg f y₁ := ⟨hF₁, by rw [hidx₁]; exact Nat.zero_le _,
    fun c _ => by rw [hm₁], Or.inl ⟨hfound₁, fun j hj => absurd hj (by rw [hidx₁]; omega)⟩⟩
  obtain ⟨y₂, hy₂, hI₂, hnc⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt idx lim)
    (body := body C) (T := bodyTime C D Rg.length) (LInv C x Rg f)
    (fun y => (3 ^ D) ^ 3 * (2 ^ D) ^ 3 - y.regs idx)
    (fun y hy hc => body_step C hw hL hbeta hhalf hfit y hy hc) hI₁
  rw [hidx₁, Nat.sub_zero] at hy₂
  have hidx₂ : y₂.regs idx = (3 ^ D) ^ 3 * (2 ^ D) ^ 3 := by
    have h1 := hI₂.idx_le
    have h2 : ¬ y₂.regs idx < y₂.regs lim := hnc
    rw [hI₂.fixed.lim_eq] at h2
    exact le_antisymm h1 (Nat.not_lt.mp h2)
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  wram_exec [hI₂.fixed.F6_eq]
  refine ⟨by unfold time; rw [hcnt]; omega, ?_, by wram_simp,
    fun c hc => by wram_simp; exact hI₂.mem_lt c hc,
    by wram_simp [hI₂.fixed.pL_eq], by wram_simp [hI₂.fixed.nd_eq],
    by wram_simp [hI₂.fixed.beta_eq, hbeta], by wram_simp [hI₂.fixed.half_eq, hhalf]⟩
  rcases hI₂.state with ⟨hfd, hall⟩ | ⟨hfd, -, hz, hpass, hprev⟩
  · left
    refine ⟨RadicalF.radicalPoint?_eq_none_iff O Rg fun j hj => hall j (by omega) hj, ?_⟩
    wram_simp [hfd]
  · right
    refine ⟨by wram_simp; exact hz, ?_, by wram_simp [hfd]⟩
    simp only [Data.set_regs_of_ne (show zidx ≠ frontier by simp)]
    exact RadicalF.radicalPoint?_eq_some_iff O Rg hz hpass fun j hj => hprev j hj (by omega)

end SearchW

end RadicalRemovalW

end SingleExponentialLIP.WordRAM
