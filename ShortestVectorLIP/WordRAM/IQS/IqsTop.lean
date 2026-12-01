import ShortestVectorLIP.WordRAM.IQS.FinalStep

/-!
# [IQS18] on the word RAM: the shrunk-subspace oracle

The oracle `Algorithm.iqsShrunkSubspaceOracle` maps a family `A` of `p` integer `m × n` matrices to the orthogonal
projector `iqsShrunkRun (iqsRoundUpOpt MaxMinorFinder.bareiss) A` onto the smallest shrunk subspace: it runs the main
loop of [IQS18] Thm. 1.5 on `squarePad A`; on an output `⟨d + 1, X⟩` it runs the last rank increment, slices its
certificate list and returns the projector onto the span of the slices (`iqsProjOfCert`); otherwise it returns `0`.
This module assembles the word-RAM program. It proves no numbered lemma of the paper.

## The program

`IqsTopW.program S I P` (768 registers; the roles in the top 16 registers), for codes `S : MainLoopSpec` of the main
loop, `I : IncRankSpec` of the rank increment and `P : ProjOutSpec` of the projector:

* `head S`: `squarePad A` (`PadFamW.squareProgram`, bank `0, …, 28`) and the main loop (`S`, bank `0, …, 703`);
* `choose I`: on the tag of the optional state, the slices of the last step (`FinalStepW`, bank `0, …, 447`) on
  `some ⟨d + 1, X⟩`, and an empty list (`emptyList`) on `none` and `some ⟨0, X⟩`; the projector onto the span of the
  empty list is `0` (`iqsProjMatrix_basis_nil`);
* `tail P`: the projector (`P`, bank `0, …, 175`).

`ProjOutSpec` is the contract of the projector, which the program `ProjOutW` (`ProjOut*.lean`) implements.

## Costs

`IqsTopW.time S I P s` and `IqsTopW.alloc S I P s`, for `s = intMatFamilySize A`: the padded family, the main loop
(`S.time s`), the last step (`FinalStepW.time I s`, `FinalStepW.alloc I s`) and the projector at `n ≤ s`,
`|L| ≤ s (s + 1)` and `β = iqsRoundBits s`. Their closed form and the contract are in `IqsTopCost.lean`.

## Main results

* `IqsTopW.emptyList_exec`, `IqsTopW.choose_exec`, `IqsTopW.head_exec`, `IqsTopW.tail_exec`;
* `IqsTopW.exec`: the program writes `Algorithm.iqsShrunkSubspaceOracle.run A` (`MatAt`) within `time S I P s`
  instructions.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The contract of the projector -/

/-- `ProjOut` input: the list `L` (`FVecListAt`). -/
abbrev poPl : Fin 176 := 160
/-- `ProjOut`: the radix. -/
abbrev poBeta : Fin 176 := 161
/-- `ProjOut`: `w / 2`. -/
abbrev poHalf : Fin 176 := 162
/-- `ProjOut`: the frontier. -/
abbrev poFr : Fin 176 := 163
/-- `ProjOut` output: the projector (`MatAt`). -/
abbrev poRes : Fin 176 := 164

/-- **The contract of the projector** onto the span of a list `L` of vectors of length `n` (plan CV5): a program of `176`
registers that writes `iqsProjMatrix (iqsBasisMatrix MaxMinorFinder.bareiss L)` (`MatAt`), for entries of `L`, of its
basis list, of the identity and of the unit vectors of at most `β` bits, within `time n |L| β` instructions and
`alloc n |L| β` cells, with closed forms. -/
structure ProjOutSpec where
  /-- The program. -/
  program : Code .standard 176
  /-- The instruction bound, in `n`, `|L|` and `β`. -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- The cells allocated. -/
  alloc : ℕ → ℕ → ℕ → ℕ
  /-- `time` is monotone. -/
  time_mono : ∀ {n n' l l' β β' : ℕ}, n ≤ n' → l ≤ l' → β ≤ β' → time n l β ≤ time n' l' β'
  /-- `alloc` is monotone. -/
  alloc_mono : ∀ {n n' l l' β β' : ℕ}, n ≤ n' → l ≤ l' → β ≤ β' → alloc n l β ≤ alloc n' l' β'
  /-- The constant of the closed forms. -/
  C : ℕ
  /-- The exponent of `n`. -/
  eN : ℕ
  /-- The exponent of `|L|`. -/
  eL : ℕ
  /-- The exponent of `β`. -/
  eB : ℕ
  /-- The closed form of `time`. -/
  time_le : ∀ n l β : ℕ, time n l β ≤ C * (n + 1) ^ eN * (l + 1) ^ eL * (β + 1) ^ eB
  /-- The closed form of `alloc`. -/
  alloc_le : ∀ n l β : ℕ, alloc n l β ≤ C * (n + 1) ^ eN * (l + 1) ^ eL * (β + 1) ^ eB
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 176) {n : ℕ} {L : List (Fin n → ℚ)} {f β : ℕ},
    x.regs poBeta = radix w → x.regs poHalf = w / 2 → x.regs poFr = f →
    FVecListAt w x.mem (x.regs poPl) L f →
    (∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) →
    (∀ v ∈ MaxMinorFinder.bareiss.basisList L, ∀ i, ratBits (v i) ≤ β) →
    (MaxMinorFinder.bareiss.basisList L).length ≤ n →
    (∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ β) →
    (∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ β) →
    Fits w (f + alloc n L.length β) →
    ∃ y, ExecWithin w program x y (time n L.length β) ∧
      MatAt w y.mem (y.regs poRes)
        (Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L)) (y.regs poFr) ∧
      f ≤ y.regs poFr ∧ y.regs poFr ≤ f + alloc n L.length β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs poBeta = radix w ∧ y.regs poHalf = w / 2 ∧ y.regs poPl = x.regs poPl

/-- `ProjOutSpec.exec` on renamed registers. -/
theorem ProjOutSpec.exec_rename (P : ProjOutSpec) {r' w : ℕ} (g : Fin 176 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {n : ℕ} {L : List (Fin n → ℚ)} {f β : ℕ}
    (hbeta : x.regs (g poBeta) = radix w) (hhalf : x.regs (g poHalf) = w / 2) (hf : x.regs (g poFr) = f)
    (hL : FVecListAt w x.mem (x.regs (g poPl)) L f) (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β)
    (hVb : ∀ v ∈ MaxMinorFinder.bareiss.basisList L, ∀ i, ratBits (v i) ≤ β)
    (hk : (MaxMinorFinder.bareiss.basisList L).length ≤ n)
    (h1b : ∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ β)
    (heb : ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ β)
    (hfit : Fits w (f + P.alloc n L.length β)) :
    ∃ y, ExecWithin w (P.program.rename g) x y (P.time n L.length β) ∧
      MatAt w y.mem (y.regs (g poRes))
        (Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L)) (y.regs (g poFr)) ∧
      f ≤ y.regs (g poFr) ∧ y.regs (g poFr) ≤ f + P.alloc n L.length β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g poBeta) = radix w ∧ y.regs (g poHalf) = w / 2 ∧ y.regs (g poPl) = x.regs (g poPl) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (P.exec hw (x.comap g) hbeta hhalf hf hL hLb hVb hk h1b heb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-! ### The empty list -/

section Nil

/-- The maximal minor of the matrix of the empty list has size `0`. -/
theorem size_find_colMatrix_nil (n : ℕ) :
    (MaxMinorFinder.bareiss.find (MaxMinorFinder.colMatrix ([] : List (Fin n → ℚ)))).size = 0 := by
  by_contra h
  exact Fin.elim0 ((MaxMinorFinder.bareiss.find (MaxMinorFinder.colMatrix ([] : List (Fin n → ℚ)))).cols
    ⟨0, Nat.pos_of_ne_zero h⟩)

/-- The basis list of the empty list is empty. -/
theorem basisList_nil (n : ℕ) : MaxMinorFinder.bareiss.basisList ([] : List (Fin n → ℚ)) = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [MaxMinorFinder.basisList, List.length_ofFn]
  exact size_find_colMatrix_nil n

/-- **The projector onto the span of the empty list is `0`.** -/
theorem iqsProjMatrix_basis_nil (n : ℕ) :
    Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss ([] : List (Fin n → ℚ))) = 0 := by
  have : IsEmpty (Fin (MaxMinorFinder.bareiss.find (MaxMinorFinder.colMatrix ([] : List (Fin n → ℚ)))).size) := by
    rw [size_find_colMatrix_nil n]
    infer_instance
  ext i j
  simp [Algorithm.iqsProjMatrix, Matrix.mul_apply]

/-- The bits of the rationals `0` and `1`. -/
theorem ratBits_zero_one : ratBits (0 : ℚ) = 2 ∧ ratBits (1 : ℚ) = 2 := by
  constructor <;> simp [ratBits]

/-- `2 ≤ iqsRoundBits s`. -/
theorem two_le_iqsRoundBits (s : ℕ) : 2 ≤ iqsRoundBits s := by
  unfold iqsRoundBits
  have : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  omega

/-- The entries of the identity and of the unit vectors have at most `iqsRoundBits s` bits. -/
theorem ratBits_one_single_le (s n : ℕ) :
    (∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ iqsRoundBits s) ∧
      ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ iqsRoundBits s := by
  have h2 := two_le_iqsRoundBits s
  obtain ⟨h0, h1⟩ := ratBits_zero_one
  refine ⟨fun i j => ?_, fun j i => ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq, h1]; exact h2
    · rw [Matrix.one_apply_ne h, h0]; exact h2
  · rcases eq_or_ne i j with rfl | h
    · rw [Pi.single_eq_same, h1]; exact h2
    · rw [Pi.single_eq_of_ne h, h0]; exact h2

end Nil

/-- The size hypotheses of the projector on a list `L` at `β`. -/
def ListOk (n β : ℕ) (L : List (Fin n → ℚ)) : Prop :=
  (∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) ∧ (∀ v ∈ MaxMinorFinder.bareiss.basisList L, ∀ i, ratBits (v i) ≤ β) ∧
    (MaxMinorFinder.bareiss.basisList L).length ≤ n

/-- The empty list satisfies the size hypotheses. -/
theorem listOk_nil (n β : ℕ) : ListOk n β ([] : List (Fin n → ℚ)) := by
  refine ⟨by simp, ?_, ?_⟩ <;> rw [basisList_nil] <;> simp

/-- A family of integer matrices stays valid under a larger bound. -/
theorem intMatFamilyAt_mono {w : ℕ} {mem : ℕ → ℕ} {q p m n f f' : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (h : IntMatFamilyAt w mem q A f) (hf : f ≤ f') : IntMatFamilyAt w mem q A f' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨by omega, h₂, h₃, h₄, fun g => (h₅ g).mono hf⟩

/-- The oracle on `none`. -/
theorem iqsShrunkRun_of_none {RU : RoundUpOpt ℚ} {p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (h : ncCertificate MaxMinorFinder.bareiss RU (squarePad A) = none) : Algorithm.iqsShrunkRun RU A = 0 := by
  unfold Algorithm.iqsShrunkRun
  rw [h]

/-- The oracle on `some ⟨0, X⟩`. -/
theorem iqsShrunkRun_of_zero {RU : RoundUpOpt ℚ} {p m n : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    {X : Fin p → Matrix (Fin 0) (Fin 0) ℚ}
    (h : ncCertificate MaxMinorFinder.bareiss RU (squarePad A) = some ⟨0, X⟩) : Algorithm.iqsShrunkRun RU A = 0 := by
  unfold Algorithm.iqsShrunkRun
  rw [h]

/-- The oracle on `some ⟨d + 1, X⟩`. -/
theorem iqsShrunkRun_of_succ {RU : RoundUpOpt ℚ} {p m n d : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    {X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ}
    (h : ncCertificate MaxMinorFinder.bareiss RU (squarePad A) = some ⟨d + 1, X⟩) :
    Algorithm.iqsShrunkRun RU A = Algorithm.iqsProjOfCert MaxMinorFinder.bareiss A X := by
  unfold Algorithm.iqsShrunkRun
  rw [h]

namespace IqsTopW

/-! ### Registers -/

/-- Input: the integer family `A` (`IntMatFamilyAt`). -/
abbrev pa : Fin 768 := 752
/-- The radix. -/
abbrev beta : Fin 768 := 753
/-- `w / 2`. -/
abbrev half : Fin 768 := 754
/-- The frontier. -/
abbrev frontier : Fin 768 := 755
/-- Output: the projector (`MatAt`). -/
abbrev res : Fin 768 := 756
/-- The family `squarePad A`. -/
abbrev pb : Fin 768 := 757
/-- The optional state of the main loop. -/
abbrev po : Fin 768 := 758
/-- The state. -/
abbrev pst : Fin 768 := 759
/-- The blow-up size. -/
abbrev dd : Fin 768 := 760
/-- The coefficients. -/
abbrev px : Fin 768 := 761
/-- The list of slices. -/
abbrev pl : Fin 768 := 762
/-- The tag. -/
abbrev tg : Fin 768 := 763
/-- Scratch. -/
abbrev t : Fin 768 := 764
/-- The constant `1`. -/
abbrev one : Fin 768 := 765
/-- `n`. -/
abbrev nn : Fin 768 := 766
/-- The constant `0`. -/
abbrev zz : Fin 768 := 767
/-- `PadFamW.pa`. -/
abbrev cPa : Fin 768 := 0
/-- `PadFamW.frontier`. -/
abbrev cFr : Fin 768 := 3
/-- `PadFamW.res`. -/
abbrev cRes : Fin 768 := 4
/-- `mlPb`. -/
abbrev mPb : Fin 768 := 688
/-- `mlBeta`. -/
abbrev mBeta : Fin 768 := 689
/-- `mlHalf`. -/
abbrev mHalf : Fin 768 := 690
/-- `mlFrontier`. -/
abbrev mFr : Fin 768 := 691
/-- `mlRes`. -/
abbrev mRes : Fin 768 := 692
/-- `FinalStepW.pa`. -/
abbrev fPa : Fin 768 := 432
/-- `FinalStepW.px`. -/
abbrev fPx : Fin 768 := 433
/-- `FinalStepW.dd`. -/
abbrev fDd : Fin 768 := 434
/-- `FinalStepW.beta`. -/
abbrev fBeta : Fin 768 := 435
/-- `FinalStepW.half`. -/
abbrev fHalf : Fin 768 := 436
/-- `FinalStepW.frontier`. -/
abbrev fFr : Fin 768 := 437
/-- `FinalStepW.res`. -/
abbrev fRes : Fin 768 := 438
/-- `poPl`. -/
abbrev oPl : Fin 768 := 160
/-- `poBeta`. -/
abbrev oBeta : Fin 768 := 161
/-- `poHalf`. -/
abbrev oHalf : Fin 768 := 162
/-- `poFr`. -/
abbrev oFr : Fin 768 := 163
/-- `poRes`. -/
abbrev oRes : Fin 768 := 164

/-- The bank of `PadFamW`. -/
theorem h29 : 29 ≤ 768 := by norm_num
/-- The bank of `MainLoopSpec`. -/
theorem h704 : 704 ≤ 768 := by norm_num
/-- The bank of `FinalStepW`. -/
theorem h448 : 448 ≤ 768 := by norm_num
/-- The bank of `ProjOutSpec`. -/
theorem h176 : 176 ≤ 768 := by norm_num

/-! ### The programs -/

/-- The empty list of vectors of length `n` (`n` from the header of the input) at the frontier. -/
def emptyList : Code .standard 768 := ram[
  t ← pa + one; t ← t + one; nn ← *t;
  pl ← frontier; *pl ← zz; t ← pl + one; *t ← nn; frontier ← t + one ]

/-- The list whose projector is the output: the slices of the last step on `some ⟨d + 1, X⟩`, the empty list
otherwise. -/
def choose (I : IncRankSpec) : Code .standard 768 := ram[
  tg ← *po; zz ← #0;
  if tg = zz then [ ⟪emptyList⟫ ]
  else [
    t ← po + one; pst ← *t; dd ← *pst;
    if dd = zz then [ ⟪emptyList⟫ ]
    else [
      t ← pst + one; px ← *t;
      fPa ← pa; fPx ← px; fDd ← dd; fBeta ← beta; fHalf ← half; fFr ← frontier;
      ⟪FinalStepW.program I |>.rename (natBank h448)⟫;
      pl ← fRes; frontier ← fFr ] ] ]

/-- `squarePad A` and the main loop. -/
def head (S : MainLoopSpec) : Code .standard 768 := ram[
  one ← #1;
  cPa ← pa; cFr ← frontier;
  ⟪PadFamW.squareProgram.rename (natBank h29)⟫;
  pb ← cRes; frontier ← cFr;
  mPb ← pb; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪S.program.rename (natBank h704)⟫;
  po ← mRes; frontier ← mFr ]

/-- The projector onto the span of the list. -/
def tail (P : ProjOutSpec) : Code .standard 768 := ram[
  oPl ← pl; oBeta ← beta; oHalf ← half; oFr ← frontier;
  ⟪P.program.rename (natBank h176)⟫;
  res ← oRes; frontier ← oFr ]

/-! ### The empty list -/

/-- **The empty list.** With `0` in `zz`, `1` in `one` and the input at `pa` with `n` at `P + 2`, the program writes the
empty list of vectors of length `n` (`FVecListAt`, two cells) at the frontier `F`. -/
theorem emptyList_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 768) {F P n : ℕ} (hf : x.regs frontier = F)
    (hone : x.regs one = 1) (hzz : x.regs zz = 0) (hpa : x.regs pa = P) (hn : x.mem (P + 2) = n)
    (hPF : P + 2 < F) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w emptyList x y 8 ∧
      FVecListAt w y.mem (y.regs pl) ([] : List (Fin n → ℚ)) (y.regs frontier) ∧ y.regs frontier = F + 2 ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ j : Fin 768, j ≠ t → j ≠ nn → j ≠ pl → j ≠ frontier → y.regs j = x.regs j := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold emptyList
  wram_exec [hpa, hone, hn, hf, hzz]
  exact ⟨FinalStepW.fVecListAt_nil (F := F) (by wram_simp [hf]) (by wram_simp [hf, hzz])
      (by wram_simp [hf, hn, finEnum_card_fin]) (by wram_simp [hf]; omega),
    by wram_simp [hf], fun a ha => by wram_simp, fun j b₁ b₂ b₃ b₄ => by wram_simp⟩

/-! ### The choice of the list -/

set_option maxHeartbeats 2000000 in
/-- **The choice of the list.** For the optional state `ncCertificate MaxMinorFinder.bareiss RU (squarePad A)` at `po`
(`OptStateAt`) and the integer family `A` at `pa`, the program leaves in `pl` a list `L` (`FVecListAt`) whose projector
is the output of the oracle, `iqsProjMatrix (iqsBasisMatrix MaxMinorFinder.bareiss L) = iqsShrunkRun RU A`, with the size
hypotheses of the projector at `β = iqsRoundBits s` and `|L| ≤ s (s + 1)`, `s = intMatFamilySize A`. -/
theorem choose_exec (I : IncRankSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 768) {p m n F P : ℕ} {RU : RoundUpOpt ℚ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hone : x.regs one = 1) (hpa : x.regs pa = P) (hA : IntMatFamilyAt w x.mem P A F)
    (ho : OptStateAt w x.mem (x.regs po) (ncCertificate MaxMinorFinder.bareiss RU (squarePad A)) F)
    (hfit : Fits w (F + FinalStepW.alloc I (intMatFamilySize A) + 2)) :
    ∃ y, ExecWithin w (choose I) x y (FinalStepW.time I (intMatFamilySize A) + 30) ∧
      (∃ L : List (Fin n → ℚ), FVecListAt w y.mem (y.regs pl) L (y.regs frontier) ∧
        Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L) = Algorithm.iqsShrunkRun RU A ∧
        ListOk n (iqsRoundBits (intMatFamilySize A)) L ∧
        L.length ≤ intMatFamilySize A * (intMatFamilySize A + 1)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + FinalStepW.alloc I (intMatFamilySize A) + 2 ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pa = P ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Q, hQ⟩ : ∃ q, x.regs po = q := ⟨_, rfl⟩
  rw [hQ] at ho
  have hA' := hA
  obtain ⟨hPF, -, -, hmn, -⟩ := hA'
  have h1 : Fits w 1 := fits_one (by omega)
  have hF2 : Fits w (F + 2) := hfit.of_le (by omega)
  unfold choose
  cases hnc : ncCertificate MaxMinorFinder.bareiss RU (squarePad A) with
  | none =>
    rw [hnc] at ho
    obtain ⟨hQF, h0⟩ := ho
    wram_exec [hQ, h0]
    wram_call (emptyList_exec hw _ (F := F) (P := P) (n := n) (by wram_simp [hf]) (by wram_simp [hone])
      (by wram_simp) (by wram_simp [hpa]) (by wram_simp; exact hmn) (by omega) hF2)
      with y ⟨hL, hfr, hmem, hregs⟩
    refine ⟨by omega, ⟨[], hL, by rw [iqsProjMatrix_basis_nil, iqsShrunkRun_of_none hnc], listOk_nil _ _, by simp⟩,
      by omega, by omega, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [hmem a ha]; wram_simp
    · rw [hregs pa (by decide) (by decide) (by decide) (by decide)]; wram_simp [hpa]
    · rw [hregs beta (by decide) (by decide) (by decide) (by decide)]; wram_simp [hbeta]
    · rw [hregs half (by decide) (by decide) (by decide) (by decide)]; wram_simp [hhalf]
  | some st =>
    obtain ⟨d₀, X⟩ := st
    rw [hnc] at ho
    obtain ⟨hQF, h1', hQ'F, hd₀, hX⟩ := ho
    obtain ⟨Q', hQ'⟩ : ∃ q, x.mem (Q + 1) = q := ⟨_, rfl⟩
    rw [hQ'] at hQ'F hd₀ hX
    obtain ⟨PX, hPX⟩ : ∃ q, x.mem (Q' + 1) = q := ⟨_, rfl⟩
    rw [hPX] at hX
    have hQ1 : Fits w (Q + 1) := hfit.of_le (by omega)
    have hQ'1 : Fits w (Q' + 1) := hfit.of_le (by omega)
    cases d₀ with
    | zero =>
      have hd' : x.mem Q' = 0 := hd₀
      wram_exec [hQ, h1', hone, hQ', hd']
      wram_call (emptyList_exec hw _ (F := F) (P := P) (n := n) (by wram_simp [hf]) (by wram_simp [hone])
        (by wram_simp) (by wram_simp [hpa]) (by wram_simp; exact hmn) (by omega) hF2)
        with y ⟨hL, hfr, hmem, hregs⟩
      refine ⟨by omega, ⟨[], hL, by rw [iqsProjMatrix_basis_nil, iqsShrunkRun_of_zero hnc], listOk_nil _ _,
        by simp⟩, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_⟩
      · rw [hmem a ha]; wram_simp
      · rw [hregs pa (by decide) (by decide) (by decide) (by decide)]; wram_simp [hpa]
      · rw [hregs beta (by decide) (by decide) (by decide) (by decide)]; wram_simp [hbeta]
      · rw [hregs half (by decide) (by decide) (by decide) (by decide)]; wram_simp [hhalf]
    | succ d =>
      have hd' : x.mem Q' = d + 1 := hd₀
      wram_exec [hQ, h1', hone, hQ', hd', hPX]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      wram_call (FinalStepW.exec I hw (x₁.comap (natBank (k := 448) (n := 768) h448)) (p := p) (m := m) (n := n)
        (d := d) (f := F) (RU := RU) (A := A) (X := X)
        (by show x₁.regs fBeta = radix w; subst hx₁; wram_simp [hbeta])
        (by show x₁.regs fHalf = w / 2; subst hx₁; wram_simp [hhalf])
        (by show x₁.regs fFr = F; subst hx₁; wram_simp [hf])
        (by show x₁.regs fDd = d + 1; subst hx₁; wram_simp [hQ, hQ', hd'])
        (by show IntMatFamilyAt w x₁.mem (x₁.regs fPa) A F; rw [em₁]; subst hx₁; wram_simp [hpa]; exact hA)
        (by show RatFamAt w x₁.mem (x₁.regs fPx) X F; rw [em₁]; subst hx₁; wram_simp [hQ, hQ', hPX]; exact hX)
        hnc (hfit.of_le (by omega)))
        renamed (natBank_injective _) with y₁ ⟨⟨hS₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
      obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs fRes = q := ⟨_, rfl⟩
      obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs fFr = q := ⟨_, rfl⟩
      have hS₁' : FVecListAt w y₁.mem Q₁ ((Algorithm.iqsCertGens MaxMinorFinder.bareiss A X).map
          (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1)))) F₁ := by rw [← hQ₁, ← hF₁]; exact hS₁
      have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
      have hhi₁' : F₁ ≤ F + FinalStepW.alloc I (intMatFamilySize A) := by rw [← hF₁]; exact hhi₁
      have hm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
      have g₁ : ∀ q : Fin 768, 448 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
      have k₁ : y₁.regs pa = P ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hpa, hbeta, hhalf]
      obtain ⟨k₁a, k₁β, k₁h⟩ := k₁
      have hI : MainLoopInv (squarePad A) (d + 1) X := mainLoopInv_of_ncCertificate_eq_some _ _ A hnc
      obtain ⟨-, hLb, -, hVb, hk, -, -, -⟩ := iqsFinal_slice_bits MaxMinorFinder.bareiss A hI
      have hs := add_le_intMatFamilySize A
      obtain ⟨-, hdle, -⟩ := iqsFinal_params A hI
      have hlen : ((Algorithm.iqsCertGens MaxMinorFinder.bareiss A X).map
          (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1)))).length ≤
          intMatFamilySize A * (intMatFamilySize A + 1) := by
        rw [List.length_map]
        refine (length_iqsCertGens_le MaxMinorFinder.bareiss A X).trans ?_
        calc m * (d + 1) + n * (d + 1) = (m + n) * (d + 1) := by ring
          _ ≤ intMatFamilySize A * (intMatFamilySize A + 1) := Nat.mul_le_mul (by omega) (by omega)
      have hQ₁' : y₁.regs fRes = Q₁ := hQ₁
      have hF₁' : y₁.regs fFr = F₁ := hF₁
      wram_exec [hQ₁', hF₁']
      exact ⟨⟨_, by wram_simp [hQ₁', hF₁']; exact hS₁', by rw [iqsShrunkRun_of_succ hnc]; rfl, ⟨hLb, hVb, hk⟩, hlen⟩,
        by wram_simp [hF₁']; omega, by wram_simp [hF₁']; omega, fun a ha => by wram_simp; exact hm₁ a ha,
        by wram_simp [k₁a], by wram_simp [k₁β], by wram_simp [k₁h]⟩

/-! ### The main loop -/

/-- The instruction bound of `head`. -/
def headTime (S : MainLoopSpec) (p m n s : ℕ) : ℕ := PadFamW.time p (m + n) (m + n) + 8 + S.time s + 20

/-- The cells allocated by `head`. -/
def headAlloc (S : MainLoopSpec) (p m n s : ℕ) : ℕ := PadFamW.alloc p (m + n) (m + n) + S.time s

set_option maxHeartbeats 1000000 in
/-- **The main loop on the padded family**: for the integer family `A` at `pa` (`IntMatFamilyAt`), the program writes
the optional state `ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)`
(`OptStateAt`) and leaves its address in `po`. -/
theorem head_exec (S : MainLoopSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 768) {p m n f : ℕ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hA : IntMatFamilyAt w x.mem (x.regs pa) A f)
    (hfit : Fits w (f + headAlloc S p m n (intMatFamilySize A))) :
    ∃ y, ExecWithin w (head S) x y (headTime S p m n (intMatFamilySize A)) ∧
      OptStateAt w y.mem (y.regs po)
        (ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + headAlloc S p m n (intMatFamilySize A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨P, hP⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  rw [hP] at hA ⊢
  unfold headAlloc at hfit ⊢
  unfold headTime
  have h1 : Fits w 1 := fits_one (by omega)
  unfold head
  wram_exec [hP, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PadFamW.squareExec hw (x₁.comap (natBank (k := 29) (n := 768) h29)) (P := P) (f := f) (A := A)
    (by show x₁.regs cFr = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs cPa = P; subst hx₁; wram_simp [hP])
    (by show IntMatFamilyAt w x₁.mem P A f; rw [em₁]; exact hA)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hc₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs cRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs cFr = F := ⟨_, rfl⟩
  have hc₁' : RatFamAt w y₁.mem Q₁ (squarePad A) F₁ := by rw [← hQ₁, ← hF₁]; exact hc₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PadFamW.alloc p (m + n) (m + n) := by rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 768, 29 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pa = P ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hP, hbeta, hhalf]
  obtain ⟨k₁a, k₁β, k₁h, k₁o⟩ := k₁
  wram_exec [hQ₁, hF₁, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (S.exec_rename (natBank h704) (natBank_injective _) hw x₂ (p := p) (m := m) (n := n) (F := F₁) (PB := Q₁)
    (A := A) (by subst hx₂; wram_simp [k₁β]) (by subst hx₂; wram_simp [k₁h]) (by subst hx₂; wram_simp [hF₁])
    (by subst hx₂; wram_simp [hQ₁]) (by rw [em₂]; exact hc₁') (hfit.of_le (by omega)))
    with y₂ ⟨ho₂, hlo₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs (natBank h704 mlRes) = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (natBank h704 mlFrontier) = F := ⟨_, rfl⟩
  have ho₂' : OptStateAt w y₂.mem Q₂
      (ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)) F₂ := by
    rw [← hQ₂, ← hF₂]; exact ho₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + S.time (intMatFamilySize A) := by rw [← hF₂]; exact hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 768, 704 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q fun i => natBank_ne _ hq i
  have hQ₂' : y₂.regs mRes = Q₂ := hQ₂
  have hF₂' : y₂.regs mFr = F₂ := hF₂
  have k₂ : y₂.regs pa = P ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp [k₁a, k₁β, k₁h, k₁o]
  obtain ⟨k₂a, k₂β, k₂h, k₂o⟩ := k₂
  wram_exec [hQ₂', hF₂']
  exact ⟨by wram_simp [hQ₂', hF₂']; exact ho₂', by wram_simp [hF₂']; omega, by wram_simp [hF₂']; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha], by wram_simp [k₂o], by wram_simp [k₂a],
    by wram_simp [k₂β], by wram_simp [k₂h]⟩

/-! ### The projector -/

set_option maxHeartbeats 1000000 in
/-- **The projector**: for a list `L` at `pl` (`FVecListAt`) with the size hypotheses at `β`, the program writes
`iqsProjMatrix (iqsBasisMatrix MaxMinorFinder.bareiss L)` (`MatAt`) and leaves its address in `res`. -/
theorem tail_exec (P : ProjOutSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 768) {n F β : ℕ} {L : List (Fin n → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hL : FVecListAt w x.mem (x.regs pl) L F) (hok : ListOk n β L)
    (h1e : (∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ β) ∧
      ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ β)
    (hfit : Fits w (F + P.alloc n L.length β)) :
    ∃ y, ExecWithin w (tail P) x y (P.time n L.length β + 10) ∧
      MatAt w y.mem (y.regs res) (Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L))
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + P.alloc n L.length β ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PL, hPL⟩ : ∃ q, x.regs pl = q := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  rw [hPL] at hL
  rw [hP₀]
  obtain ⟨hLb, hVb, hk⟩ := hok
  obtain ⟨h1b, heb⟩ := h1e
  unfold tail
  wram_exec [hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (P.exec_rename (natBank h176) (natBank_injective _) hw x₁ (n := n) (L := L) (f := F) (β := β)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf]) (by subst hx₁; wram_simp [hf])
    (by rw [em₁]; subst hx₁; wram_simp [hPL]; exact hL) hLb hVb hk h1b heb hfit)
    with y₁ ⟨hM₁, hlo₁, hhi₁, hmem₁, -, -, -, hout₁⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs (natBank h176 poRes) = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (natBank h176 poFr) = F := ⟨_, rfl⟩
  have hM₁' : MatAt w y₁.mem Q₁ (Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix MaxMinorFinder.bareiss L)) F₁ := by
    rw [← hQ₁, ← hF₁]; exact hM₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + P.alloc n L.length β := by rw [← hF₁]; exact hhi₁
  have g₁ : ∀ q : Fin 768, 176 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q fun i => natBank_ne _ hq i
  have hQ₁' : y₁.regs oRes = Q₁ := hQ₁
  have hF₁' : y₁.regs oFr = F₁ := hF₁
  have k₁ : y₁.regs pa = P₀ ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hP₀, hbeta, hhalf]
  obtain ⟨k₁a, k₁β, k₁h⟩ := k₁
  wram_exec [hQ₁', hF₁']
  exact ⟨by wram_simp [hQ₁', hF₁']; exact hM₁', by wram_simp [hF₁']; omega, by wram_simp [hF₁']; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], by wram_simp [k₁a], by wram_simp [k₁β], by wram_simp [k₁h]⟩

/-! ### The oracle -/

/-- **The shrunk-subspace oracle of [IQS18] on the word RAM**, for the codes `S` of the main loop, `I` of the rank
increment and `P` of the projector. -/
def program (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) : Code .standard 768 := ram[
  ⟪head S⟫; ⟪choose I⟫; ⟪tail P⟫ ]

/-- **The instruction bound** of the oracle, for an input of size `s`. -/
def time (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) (s : ℕ) : ℕ :=
  PadFamW.time s s s + S.time s + FinalStepW.time I s + P.time s (s * (s + 1)) (iqsRoundBits s) + 80

/-- **The cells allocated** by the oracle, for an input of size `s`. -/
def alloc (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) (s : ℕ) : ℕ :=
  PadFamW.alloc s s s + S.time s + FinalStepW.alloc I s + 2 + P.alloc s (s * (s + 1)) (iqsRoundBits s)

set_option maxHeartbeats 1000000 in
/-- **The oracle on the word RAM.** For a family `A` of `p` integer `m × n` matrices at `pa` (`IntMatFamilyAt`) below
the frontier `f`, of size `s = intMatFamilySize A`, the radix in `beta` and `w / 2` in `half`, the program writes the
projector `Algorithm.iqsShrunkSubspaceOracle.run A` (`MatAt`) and leaves its address in `res`, within `time S I P s`
instructions; the frontier stays in `[f, f + alloc S I P s]`. Memory below `f`, `pa`, the radix and `half` are
unchanged. -/
theorem exec (S : MainLoopSpec) (I : IncRankSpec) (P : ProjOutSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 768)
    {p m n f : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hA : IntMatFamilyAt w x.mem (x.regs pa) A f)
    (hfit : Fits w (f + alloc S I P (intMatFamilySize A))) :
    ∃ y, ExecWithin w (program S I P) x y (time S I P (intMatFamilySize A)) ∧
      MatAt w y.mem (y.regs res) (Algorithm.iqsShrunkSubspaceOracle.run A) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc S I P (intMatFamilySize A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hs := add_le_intMatFamilySize A
  obtain ⟨P₀, hP₀⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  rw [hP₀] at hA ⊢
  have hpt : PadFamW.time p (m + n) (m + n) ≤ PadFamW.time (intMatFamilySize A) (intMatFamilySize A)
      (intMatFamilySize A) := PadFamW.time_mono (by omega) (by omega) (by omega)
  have hpa : PadFamW.alloc p (m + n) (m + n) ≤ PadFamW.alloc (intMatFamilySize A) (intMatFamilySize A)
      (intMatFamilySize A) := PadFamW.alloc_mono (by omega) (by omega) (by omega)
  have h1e := ratBits_one_single_le (intMatFamilySize A) n
  unfold time
  unfold alloc at hfit ⊢
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (head_exec S hw x hbeta hhalf hf (by rw [hP₀]; exact hA) (hfit.of_le (by unfold headAlloc; omega)))
    with y₁ ⟨ho₁, hlo₁, hhi₁, hmem₁, hone₁, hpa₁, hb₁, hh₁⟩
  refine WP.seq ?_
  wram_call (choose_exec I hw y₁ hb₁ hh₁ rfl hone₁ (hpa₁.trans hP₀)
    (intMatFamilyAt_mono (hA.mono_mem fun a ha => hmem₁ a ha) hlo₁) ho₁
    (hfit.of_le (by unfold headAlloc at hhi₁; omega)))
    with y₂ ⟨⟨L, hL, hrun, hok, hlen⟩, hlo₂, hhi₂, hmem₂, hpa₂, hb₂, hh₂⟩
  have htl := P.time_mono (n := n) (n' := intMatFamilySize A) (l' := intMatFamilySize A * (intMatFamilySize A + 1))
    (β' := iqsRoundBits (intMatFamilySize A)) (by omega) hlen le_rfl
  have hal := P.alloc_mono (n := n) (n' := intMatFamilySize A) (l' := intMatFamilySize A * (intMatFamilySize A + 1))
    (β' := iqsRoundBits (intMatFamilySize A)) (by omega) hlen le_rfl
  wram_call (tail_exec P hw y₂ hb₂ hh₂ rfl hL hok h1e (hfit.of_le (by unfold headAlloc at hhi₁; omega)))
    with y₃ ⟨hM₃, hlo₃, hhi₃, hmem₃, hpa₃, hb₃, hh₃⟩
  refine ⟨by unfold headTime; omega, ?_, by omega, by unfold headAlloc at hhi₁; omega,
    fun a ha => by rw [hmem₃ a (by omega), hmem₂ a (by omega), hmem₁ a ha], by rw [hpa₃, hpa₂], hb₃, hh₃⟩
  show MatAt w y₃.mem (y₃.regs res) (Algorithm.iqsShrunkRun (iqsRoundUpOpt MaxMinorFinder.bareiss) A)
    (y₃.regs frontier)
  rw [← hrun]
  exact hM₃

end IqsTopW

end ShortestVectorLIP.WordRAM.IqsW
