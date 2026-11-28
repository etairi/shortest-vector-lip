import SingleExponentialLIP.WordRAM.Machine.AsmPhaseMerge

/-!
# Lemma 18 on the word RAM: the merge phase (part 2)

Continuation of `AsmPhaseMerge.lean` (the merge of the second-call answers in the assembly of
Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*,
§5.2: the rebase to the integral basis `S = spanBasis H X` of the points, then Lemma 17); no
numbered statement of the paper is proved here.

* **`MergeCoreW`** (`MergeCoreW.exec`): from `S` (`VecListAt`) and an array of optional cosets
  `cands` (`ArrAt (optCosetRep n n') 1`, in order), the coset
  `CosetF.merge MO ((cands.filterMap id).filterMap fun D => D.rebaseList S)` (`OptCosetAt`):
  `MapW` with the element routine `RebaseElem` (the rebased nonempty answers as a `CosetListAt`),
  then `MergeW` (Lemma 17) with its size parameters at the actual data. Also used by the leaf.
* **`mergeCodeOf MC : AsmCoW.MergeCode MO`**: the merge phase of the assembly: the chain of answers
  (most recent first) laid out in order by `DichotomyW.ChainToArray` after a header cell, then
  `MergeCoreW`. `mergeCodeOf_code`: its program is `MergeCodeW.program MC` (`rfl`), which depends
  only on the code `MC` of the membership test.

All outputs are appended above the frontier, and every record is written before the cited
membership test runs (inside `MergeW`), as the hazard rule requires.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

variable {n n' : ℕ}

/-! ### The rebase and the merge -/

namespace MergeCoreW

variable {O : MembershipOracle} {MC : MembershipCode O}

/-- The code data of the rebase has `250` registers. -/
theorem data_r : RebaseElem.data.r = 250 := rfl

/-- The bank of `MapW` with the rebase. -/
def bM (MC : MembershipCode O) : Fin (RebaseElem.data.r + 34) → Fin (MC.r + 300) :=
  Fin.castLE (by rw [data_r]; omega)

/-- The bank of `MergeW`. -/
def bG (MC : MembershipCode O) : Fin (MC.r + 271) → Fin (MC.r + 300) := Fin.castLE (by omega)

/-- Input: the basis `S` (preserved). -/
abbrev ps : Fin (MC.r + 300) := ⟨MC.r + 284, by omega⟩
/-- Input: the array of optional cosets (preserved). -/
abbrev pa : Fin (MC.r + 300) := ⟨MC.r + 285, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (MC.r + 300) := ⟨MC.r + 286, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (MC.r + 300) := ⟨MC.r + 287, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (MC.r + 300) := ⟨MC.r + 288, by omega⟩
/-- Output: the address of the merged coset. -/
abbrev res : Fin (MC.r + 300) := ⟨MC.r + 289, by omega⟩
/-- Scratch. -/
abbrev t : Fin (MC.r + 300) := ⟨MC.r + 290, by omega⟩

/-- Bank register `MapW.pa`. -/
abbrev mPa : Fin (MC.r + 300) := bM MC MapW.pa
/-- Bank register `MapW.pe`. -/
abbrev mPe : Fin (MC.r + 300) := bM MC MapW.pe
/-- Bank register `MapW.beta`. -/
abbrev mBeta : Fin (MC.r + 300) := bM MC MapW.beta
/-- Bank register `MapW.half`. -/
abbrev mHalf : Fin (MC.r + 300) := bM MC MapW.half
/-- Bank register `MapW.frontier`. -/
abbrev mFrontier : Fin (MC.r + 300) := bM MC MapW.frontier
/-- Bank register `MapW.res`. -/
abbrev mRes : Fin (MC.r + 300) := bM MC MapW.res
/-- Bank register `MergeW.pcs`. -/
abbrev gPcs : Fin (MC.r + 300) := bG MC MergeW.pcs
/-- Bank register `MergeW.beta`. -/
abbrev gBeta : Fin (MC.r + 300) := bG MC MergeW.beta
/-- Bank register `MergeW.half`. -/
abbrev gHalf : Fin (MC.r + 300) := bG MC MergeW.half
/-- Bank register `MergeW.frontier`. -/
abbrev gFrontier : Fin (MC.r + 300) := bG MC MergeW.frontier
/-- Bank register `MergeW.res`. -/
abbrev gRes : Fin (MC.r + 300) := bG MC MergeW.res

/-- The bank of `MapW` is injective. -/
theorem bM_injective (MC : MembershipCode O) : (bM MC).Injective := Fin.castLE_injective _

/-- The bank of `MergeW` is injective. -/
theorem bG_injective (MC : MembershipCode O) : (bG MC).Injective := Fin.castLE_injective _

/-- The bank of `MapW` avoids the registers from `MC.r + 284` on. -/
theorem bM_ne (MC : MembershipCode O) (i : Fin (RebaseElem.data.r + 34)) {q : Fin (MC.r + 300)}
    (hq : MC.r + 284 ≤ (q : ℕ)) : bM MC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bM, Fin.val_castLE] at h₁
  have h₂ := i.2
  have h₃ : RebaseElem.data.r = 250 := data_r
  omega

/-- The bank of `MergeW` avoids the registers from `MC.r + 271` on. -/
theorem bG_ne (MC : MembershipCode O) (i : Fin (MC.r + 271)) {q : Fin (MC.r + 300)}
    (hq : MC.r + 271 ≤ (q : ℕ)) : bG MC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bG, Fin.val_castLE] at h₁
  have := i.2
  omega

/-- **The rebase and the merge**: `MapW` with the rebase of each answer, then `MergeW`. -/
def program (MC : MembershipCode O) : Code .standard (MC.r + 300) := ram[
  mPa ← pa; mPe ← ps; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪(MapW.program RebaseElem.data 1 1).rename (bM MC)⟫;
  t ← mRes; frontier ← mFrontier;
  gPcs ← t; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪(MergeW.program MC).rename (bG MC)⟫;
  res ← gRes; frontier ← gFrontier ]

/-- The rebased nonempty answers. -/
def rebased (S : List (Vec n)) (cands : List (Option (CosetF n n'))) : List (CosetF n n') :=
  cands.filterMap fun c => c.bind fun D => D.rebaseList S

/-- The rank of the first coset (`0` for none). -/
def headRank (Ds : List (CosetF n n')) : ℕ := (Ds.head?.map CosetF.d).getD 0

/-- The total number of generators. -/
def gensCount (Ds : List (CosetF n n')) : ℕ := (Ds.map fun C => C.gens.length).sum

/-- **The instruction bound of the merge** at the actual data (also a bound on its cells). -/
def mergeTime (MC : MembershipCode O) (w : ℕ) (Ds : List (CosetF n n')) : ℕ :=
  MergeW.time MC n' (headRank Ds) (cosRepBits Ds) (gensCount Ds) Ds.length (cosGenDigits w Ds) +
    MergeW.alloc MC n' (headRank Ds) (cosRepBits Ds) (gensCount Ds) Ds.length

/-- **The instruction bound** (also a bound on the cells). -/
def time (MC : MembershipCode O) (w : ℕ) (S : List (Vec n)) (cands : List (Option (CosetF n n'))) :
    ℕ :=
  MapW.time (RebaseElem.elemCode n n') w S cands + mergeTime MC w (rebased S cands) + 30

/-- The first coset has rank `headRank`. -/
theorem d_eq_headRank {Ds : List (CosetF n n')} : ∀ C ∈ Ds.head?, C.d = headRank Ds := by
  intro C hC
  unfold headRank
  rw [Option.mem_def] at hC
  rw [hC]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The rebase and the merge on the word RAM.** For `w ≥ 2`, the code `MC` of the membership
test, `S` at `ps` (`VecListAt`) and optional cosets `cands` at `pa` (`ArrAt (optCosetRep n n') 1`),
below the frontier `f`, with `f + time MC w S cands` fitting a word, the program leaves at `res`
the coset `CosetF.merge O ((cands.filterMap id).filterMap fun D => D.rebaseList S)`
(`OptCosetAt`), within `time MC w S cands` instructions; in the shape `CitedRun` (`ps`, `pa`,
`beta`, `half` preserved). -/
theorem exec (MC : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 300))
    {S : List (Vec n)} {cands : List (Option (CosetF n n'))} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : VecListAt w x.mem (x.regs ps) S.get f)
    (hc : ArrAt (optCosetRep n n') 1 w x.mem (x.regs pa) cands f)
    (hfit : Fits w (f + time MC w S cands)) :
    CitedRun w (program MC) x frontier [ps, pa, beta, half] f (time MC w S cands) fun y =>
      OptCosetAt w y.mem (y.regs res)
        (CosetF.merge O ((cands.filterMap id).filterMap fun D => D.rebaseList S))
        (y.regs frontier) := by
  have hMinj := bM_injective MC
  have hGinj := bG_injective MC
  have o₁ : ∀ i, bM MC i ≠ ps := fun i => bM_ne MC i (by simp)
  have o₂ : ∀ i, bM MC i ≠ pa := fun i => bM_ne MC i (by simp)
  have o₃ : ∀ i, bM MC i ≠ beta := fun i => bM_ne MC i (by simp)
  have o₄ : ∀ i, bM MC i ≠ half := fun i => bM_ne MC i (by simp)
  have o₅ : ∀ i, bM MC i ≠ frontier := fun i => bM_ne MC i (by simp)
  have o₆ : ∀ i, bM MC i ≠ res := fun i => bM_ne MC i (by simp)
  have o₇ : ∀ i, bM MC i ≠ t := fun i => bM_ne MC i (by simp)
  have p₁ : ∀ i, bG MC i ≠ ps := fun i => bG_ne MC i (by simp)
  have p₂ : ∀ i, bG MC i ≠ pa := fun i => bG_ne MC i (by simp)
  have p₃ : ∀ i, bG MC i ≠ beta := fun i => bG_ne MC i (by simp)
  have p₄ : ∀ i, bG MC i ≠ half := fun i => bG_ne MC i (by simp)
  have p₅ : ∀ i, bG MC i ≠ frontier := fun i => bG_ne MC i (by simp)
  have p₆ : ∀ i, bG MC i ≠ res := fun i => bG_ne MC i (by simp)
  have p₇ : ∀ i, bG MC i ≠ t := fun i => bG_ne MC i (by simp)
  have g1 : (MergeW.pcs : Fin (MC.r + 271)) ≠ MergeW.beta := by simp [Fin.ext_iff]
  have g2 : (MergeW.pcs : Fin (MC.r + 271)) ≠ MergeW.half := by simp [Fin.ext_iff]
  have g3 : (MergeW.pcs : Fin (MC.r + 271)) ≠ MergeW.frontier := by simp [Fin.ext_iff]
  have g4 : (MergeW.beta : Fin (MC.r + 271)) ≠ MergeW.pcs := by simp [Fin.ext_iff]
  have g5 : (MergeW.beta : Fin (MC.r + 271)) ≠ MergeW.half := by simp [Fin.ext_iff]
  have g6 : (MergeW.beta : Fin (MC.r + 271)) ≠ MergeW.frontier := by simp [Fin.ext_iff]
  have g7 : (MergeW.half : Fin (MC.r + 271)) ≠ MergeW.pcs := by simp [Fin.ext_iff]
  have g8 : (MergeW.half : Fin (MC.r + 271)) ≠ MergeW.beta := by simp [Fin.ext_iff]
  have g9 : (MergeW.half : Fin (MC.r + 271)) ≠ MergeW.frontier := by simp [Fin.ext_iff]
  have g10 : (MergeW.frontier : Fin (MC.r + 271)) ≠ MergeW.pcs := by simp [Fin.ext_iff]
  have g11 : (MergeW.frontier : Fin (MC.r + 271)) ≠ MergeW.beta := by simp [Fin.ext_iff]
  have g12 : (MergeW.frontier : Fin (MC.r + 271)) ≠ MergeW.half := by simp [Fin.ext_iff]
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPS] at hS
  rw [hPA] at hc
  have htm : time MC w S cands =
      MapW.time (RebaseElem.elemCode n n') w S cands + mergeTime MC w (rebased S cands) + 30 :=
    rfl
  have hmt : mergeTime MC w (rebased S cands) =
      MergeW.time MC n' (headRank (rebased S cands)) (cosRepBits (rebased S cands))
        (gensCount (rebased S cands)) (rebased S cands).length
        (cosGenDigits w (rebased S cands)) +
      MergeW.alloc MC n' (headRank (rebased S cands)) (cosRepBits (rebased S cands))
        (gensCount (rebased S cands)) (rebased S cands).length := rfl
  unfold CitedRun program
  wram_exec [hPA, hPS, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bM MC MapW.pa) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bM MC MapW.pe) = PS := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bM MC MapW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bM MC MapW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bM MC MapW.frontier) = f := by subst hx₁; wram_simp
  have x₁ps : x₁.regs ps = PS := by subst hx₁; wram_simp [hPS]
  have x₁pa : x₁.regs pa = PA := by subst hx₁; wram_simp [hPA]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  wram_call ((MapW.exec (RebaseElem.elemCode n n') 1 1 (by omega) le_rfl (by omega) hw
    (x₁.comap (bM MC)) (e := S) (l := cands) (f := f) a₃ a₄ a₅
    (by show VecListAt w x₁.mem (x₁.regs (bM MC MapW.pe)) S.get f; rw [a₂, em₁]; exact hS)
    (by show ArrAt (optCosetRep n n') 1 w x₁.mem (x₁.regs (bM MC MapW.pa)) cands f
        rw [a₁, em₁]; exact hc)
    (hfit.of_le (by omega))).rename hMinj)
    with y₁ ⟨⟨hArr₁, -⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs mRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs mFrontier = F := ⟨_, rfl⟩
  have hArr : ArrAt (cosetRep n n') 1 w y₁.mem R₁ (rebased S cands) F₁ := by
    rw [← hR₁, ← hF₁]; exact hArr₁
  have hlo : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi : F₁ ≤ f + MapW.time (RebaseElem.elemCode n n') w S cands := by
    rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁ps : y₁.regs ps = PS := by rw [hout₁ ps o₁, x₁ps]
  have y₁pa : y₁.regs pa = PA := by rw [hout₁ pa o₂, x₁pa]
  have y₁beta : y₁.regs beta = radix w := by rw [hout₁ beta o₃, x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [hout₁ half o₄, x₁half]
  wram_exec [hR₁, hF₁, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bG MC MergeW.pcs) = R₁ := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bG MC MergeW.beta) = radix w := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bG MC MergeW.half) = w / 2 := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bG MC MergeW.frontier) = F₁ := by subst hx₂; wram_simp
  have x₂ps : x₂.regs ps = PS := by subst hx₂; wram_simp [y₁ps]
  have x₂pa : x₂.regs pa = PA := by subst hx₂; wram_simp [y₁pa]
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  have hCs : CosetListAt w x₂.mem R₁ (rebased S cands) F₁ := by
    rw [em₂]; exact cosetListAt_iff.2 hArr
  wram_call (MergeW.exec_rename MC (bG MC) hGinj hw x₂ (Cs := rebased S cands) (f := F₁)
    (d := headRank (rebased S cands)) (b := cosRepBits (rebased S cands))
    (G := gensCount (rebased S cands)) (N := (rebased S cands).length)
    (L₀ := cosGenDigits w (rebased S cands)) b₂ b₃ b₄ (by rw [b₁]; exact hCs)
    d_eq_headRank le_rfl le_rfl (fun C hC i k => num_den_le_cosRepBits hC i k)
    (fun C hC g hg i j => digitLen_le_cosGenDigits w hC hg i j) (hfit.of_le (by omega)))
    with y₂ ⟨hopt₂, hlo₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs gRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs gFrontier = F := ⟨_, rfl⟩
  have hreb : (cands.filterMap id).filterMap (fun D => D.rebaseList S) = rebased S cands :=
    filterMap_id_filterMap _ _
  have hopt : OptCosetAt w y₂.mem R₂
      (CosetF.merge O ((cands.filterMap id).filterMap fun D => D.rebaseList S)) F₂ := by
    rw [hreb, ← hR₂, ← hF₂]; exact hopt₂
  have hlo' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi' : F₂ ≤ F₁ + MergeW.alloc MC n' (headRank (rebased S cands))
      (cosRepBits (rebased S cands)) (gensCount (rebased S cands)) (rebased S cands).length := by
    rw [← hF₂]; exact hhi₂
  have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  have y₂ps : y₂.regs ps = PS := by rw [hout₂ ps p₁, x₂ps]
  have y₂pa : y₂.regs pa = PA := by rw [hout₂ pa p₂, x₂pa]
  have y₂beta : y₂.regs beta = radix w := by rw [hout₂ beta p₃, x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [hout₂ half p₄, x₂half]
  wram_exec [hR₂, hF₂]
  refine ⟨by wram_simp; exact hopt, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hm₂ a ha, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · wram_simp; rw [y₂ps, hPS]
  · wram_simp; rw [y₂pa, hPA]
  · wram_simp; rw [y₂beta, hbeta]
  · wram_simp; rw [y₂half, hhalf]

end MergeCoreW

/-! ### The merge phase -/

namespace MergeCodeW

variable {O : MembershipOracle} {MC : MembershipCode O}

/-- The bank of `MergeCoreW`. -/
def bK (MC : MembershipCode O) : Fin (MC.r + 300) → Fin (MC.r + 320) := Fin.castLE (by omega)

/-- The bank of `DichotomyW.ChainToArray`. -/
def bZ (MC : MembershipCode O) : Fin 10 → Fin (MC.r + 320) := Fin.castLE (by omega)

/-- Input: the basis `S` (preserved). -/
abbrev ps : Fin (MC.r + 320) := ⟨MC.r + 300, by omega⟩
/-- Input: the chain of answers. -/
abbrev pc : Fin (MC.r + 320) := ⟨MC.r + 301, by omega⟩
/-- Input: the number of answers. -/
abbrev pn : Fin (MC.r + 320) := ⟨MC.r + 302, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (MC.r + 320) := ⟨MC.r + 303, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (MC.r + 320) := ⟨MC.r + 304, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (MC.r + 320) := ⟨MC.r + 305, by omega⟩
/-- Output: the address of the merged coset. -/
abbrev res : Fin (MC.r + 320) := ⟨MC.r + 306, by omega⟩
/-- Constant one. -/
abbrev one : Fin (MC.r + 320) := ⟨MC.r + 307, by omega⟩
/-- The array of the answers. -/
abbrev arr : Fin (MC.r + 320) := ⟨MC.r + 308, by omega⟩
/-- Scratch. -/
abbrev t : Fin (MC.r + 320) := ⟨MC.r + 309, by omega⟩

/-- Bank register `ChainToArray.hd`. -/
abbrev aHd : Fin (MC.r + 320) := bZ MC DichotomyW.ChainToArray.hd
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt : Fin (MC.r + 320) := bZ MC DichotomyW.ChainToArray.cnt
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier : Fin (MC.r + 320) := bZ MC DichotomyW.ChainToArray.frontier
/-- Bank register `MergeCoreW.ps`. -/
abbrev kPs : Fin (MC.r + 320) := bK MC MergeCoreW.ps
/-- Bank register `MergeCoreW.pa`. -/
abbrev kPa : Fin (MC.r + 320) := bK MC MergeCoreW.pa
/-- Bank register `MergeCoreW.beta`. -/
abbrev kBeta : Fin (MC.r + 320) := bK MC MergeCoreW.beta
/-- Bank register `MergeCoreW.half`. -/
abbrev kHalf : Fin (MC.r + 320) := bK MC MergeCoreW.half
/-- Bank register `MergeCoreW.frontier`. -/
abbrev kFrontier : Fin (MC.r + 320) := bK MC MergeCoreW.frontier
/-- Bank register `MergeCoreW.res`. -/
abbrev kRes : Fin (MC.r + 320) := bK MC MergeCoreW.res

/-- The bank of `MergeCoreW` is injective. -/
theorem bK_injective (MC : MembershipCode O) : (bK MC).Injective := Fin.castLE_injective _

/-- The bank of `ChainToArray` is injective. -/
theorem bZ_injective (MC : MembershipCode O) : (bZ MC).Injective := Fin.castLE_injective _

/-- The bank of `MergeCoreW` avoids the registers from `MC.r + 300` on. -/
theorem bK_ne (MC : MembershipCode O) (i : Fin (MC.r + 300)) {q : Fin (MC.r + 320)}
    (hq : MC.r + 300 ≤ (q : ℕ)) : bK MC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bK, Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `ChainToArray` avoids the registers from `10` on. -/
theorem bZ_ne (MC : MembershipCode O) (i : Fin 10) {q : Fin (MC.r + 320)}
    (hq : 10 ≤ (q : ℕ)) : bZ MC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bZ, Fin.val_castLE] at h₁
  have := i.2
  omega

/-- **The merge phase**: the header `[|cands|]` at the frontier, the answers in order after it
(`ChainToArray`), then the rebase and the merge (`MergeCoreW`). -/
def program (MC : MembershipCode O) : Code .standard (MC.r + 320) := ram[
  one ← #1; arr ← frontier; *arr ← pn; t ← arr + one; frontier ← t;
  aHd ← pc; aCnt ← pn; aFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename (bZ MC)⟫;
  frontier ← aFrontier;
  kPs ← ps; kPa ← arr; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪(MergeCoreW.program MC).rename (bK MC)⟫;
  res ← kRes; frontier ← kFrontier ]

/-- **The instruction bound** of the merge phase, at the answers in order. -/
def time (MC : MembershipCode O) (w : ℕ) (S : List (Vec n)) (cs : List (Option (CosetF n n'))) :
    ℕ :=
  MergeCoreW.time MC w S cs + 10 * cs.length + 40

set_option maxHeartbeats 4000000 in
/-- **The merge phase on the word RAM** (the contract `AsmCoW.MergeCode`): for `w ≥ 2`, `S` at
`ps` (`VecListAt`) and the answers `cands` (most recent first) at `pc` (`AsmCoW.CandsAt`), their
number in `pn`, below the frontier `f`, with `f + time MC w S cands.reverse` fitting a word, the
program leaves at `res` the coset
`CosetF.merge O ((cands.reverse.filterMap id).filterMap fun D => D.rebaseList S)` (`OptCosetAt`),
within `time MC w S cands.reverse` instructions; in the shape `CitedRun` (`beta`, `half`
preserved). -/
theorem exec (MC : MembershipCode O) {w : ℕ} (x : Data (MC.r + 320)) {f : ℕ}
    {S : List (Vec n)} {cands : List (Option (CosetF n n'))} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : VecListAt w x.mem (x.regs ps) S.get f)
    (hc : AsmCoW.CandsAt w x.mem (x.regs pc) cands f) (hn : x.regs pn = cands.length)
    (hfit : Fits w (f + time MC w S cands.reverse)) :
    CitedRun w (program MC) x frontier [beta, half] f (time MC w S cands.reverse) fun y =>
      OptCosetAt w y.mem (y.regs res)
        (CosetF.merge O ((cands.reverse.filterMap id).filterMap fun D => D.rebaseList S))
        (y.regs frontier) := by
  have hZinj := bZ_injective MC
  have hKinj := bK_injective MC
  have d₁ : DichotomyW.ChainToArray.hd ≠ DichotomyW.ChainToArray.cnt := by decide
  have d₂ : DichotomyW.ChainToArray.hd ≠ DichotomyW.ChainToArray.frontier := by decide
  have d₃ : DichotomyW.ChainToArray.cnt ≠ DichotomyW.ChainToArray.frontier := by decide
  have d₄ : DichotomyW.ChainToArray.cnt ≠ DichotomyW.ChainToArray.hd := by decide
  have d₅ : DichotomyW.ChainToArray.frontier ≠ DichotomyW.ChainToArray.hd := by decide
  have d₆ : DichotomyW.ChainToArray.frontier ≠ DichotomyW.ChainToArray.cnt := by decide
  have o₁ : ∀ i, bZ MC i ≠ ps := fun i => bZ_ne MC i (by simp)
  have o₂ : ∀ i, bZ MC i ≠ pc := fun i => bZ_ne MC i (by simp)
  have o₃ : ∀ i, bZ MC i ≠ pn := fun i => bZ_ne MC i (by simp)
  have o₄ : ∀ i, bZ MC i ≠ beta := fun i => bZ_ne MC i (by simp)
  have o₅ : ∀ i, bZ MC i ≠ half := fun i => bZ_ne MC i (by simp)
  have o₆ : ∀ i, bZ MC i ≠ frontier := fun i => bZ_ne MC i (by simp)
  have o₇ : ∀ i, bZ MC i ≠ res := fun i => bZ_ne MC i (by simp)
  have o₈ : ∀ i, bZ MC i ≠ one := fun i => bZ_ne MC i (by simp)
  have o₉ : ∀ i, bZ MC i ≠ arr := fun i => bZ_ne MC i (by simp)
  have o₁₀ : ∀ i, bZ MC i ≠ t := fun i => bZ_ne MC i (by simp)
  have q₁ : ∀ i, bK MC i ≠ ps := fun i => bK_ne MC i (by simp)
  have q₂ : ∀ i, bK MC i ≠ pc := fun i => bK_ne MC i (by simp)
  have q₃ : ∀ i, bK MC i ≠ pn := fun i => bK_ne MC i (by simp)
  have q₄ : ∀ i, bK MC i ≠ beta := fun i => bK_ne MC i (by simp)
  have q₅ : ∀ i, bK MC i ≠ half := fun i => bK_ne MC i (by simp)
  have q₆ : ∀ i, bK MC i ≠ frontier := fun i => bK_ne MC i (by simp)
  have q₇ : ∀ i, bK MC i ≠ res := fun i => bK_ne MC i (by simp)
  have q₈ : ∀ i, bK MC i ≠ one := fun i => bK_ne MC i (by simp)
  have q₉ : ∀ i, bK MC i ≠ arr := fun i => bK_ne MC i (by simp)
  have q₁₀ : ∀ i, bK MC i ≠ t := fun i => bK_ne MC i (by simp)
  have k1 : (MergeCoreW.ps : Fin (MC.r + 300)) ≠ MergeCoreW.pa := by simp [Fin.ext_iff]
  have k2 : (MergeCoreW.ps : Fin (MC.r + 300)) ≠ MergeCoreW.beta := by simp [Fin.ext_iff]
  have k3 : (MergeCoreW.ps : Fin (MC.r + 300)) ≠ MergeCoreW.half := by simp [Fin.ext_iff]
  have k4 : (MergeCoreW.ps : Fin (MC.r + 300)) ≠ MergeCoreW.frontier := by simp [Fin.ext_iff]
  have k5 : (MergeCoreW.pa : Fin (MC.r + 300)) ≠ MergeCoreW.ps := by simp [Fin.ext_iff]
  have k6 : (MergeCoreW.pa : Fin (MC.r + 300)) ≠ MergeCoreW.beta := by simp [Fin.ext_iff]
  have k7 : (MergeCoreW.pa : Fin (MC.r + 300)) ≠ MergeCoreW.half := by simp [Fin.ext_iff]
  have k8 : (MergeCoreW.pa : Fin (MC.r + 300)) ≠ MergeCoreW.frontier := by simp [Fin.ext_iff]
  have k9 : (MergeCoreW.beta : Fin (MC.r + 300)) ≠ MergeCoreW.ps := by simp [Fin.ext_iff]
  have k10 : (MergeCoreW.beta : Fin (MC.r + 300)) ≠ MergeCoreW.pa := by simp [Fin.ext_iff]
  have k11 : (MergeCoreW.beta : Fin (MC.r + 300)) ≠ MergeCoreW.half := by simp [Fin.ext_iff]
  have k12 : (MergeCoreW.beta : Fin (MC.r + 300)) ≠ MergeCoreW.frontier := by simp [Fin.ext_iff]
  have k13 : (MergeCoreW.half : Fin (MC.r + 300)) ≠ MergeCoreW.ps := by simp [Fin.ext_iff]
  have k14 : (MergeCoreW.half : Fin (MC.r + 300)) ≠ MergeCoreW.pa := by simp [Fin.ext_iff]
  have k15 : (MergeCoreW.half : Fin (MC.r + 300)) ≠ MergeCoreW.beta := by simp [Fin.ext_iff]
  have k16 : (MergeCoreW.half : Fin (MC.r + 300)) ≠ MergeCoreW.frontier := by simp [Fin.ext_iff]
  have k17 : (MergeCoreW.frontier : Fin (MC.r + 300)) ≠ MergeCoreW.ps := by simp [Fin.ext_iff]
  have k18 : (MergeCoreW.frontier : Fin (MC.r + 300)) ≠ MergeCoreW.pa := by simp [Fin.ext_iff]
  have k19 : (MergeCoreW.frontier : Fin (MC.r + 300)) ≠ MergeCoreW.beta := by simp [Fin.ext_iff]
  have k20 : (MergeCoreW.frontier : Fin (MC.r + 300)) ≠ MergeCoreW.half := by simp [Fin.ext_iff]
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hPS] at hS
  rw [hPC] at hc
  have hch := candsAt_chainAt hc
  have hent := candsAt_optCosetAt hc
  have hrl : cands.reverse.length = cands.length := List.length_reverse
  have htm : time MC w S cands.reverse =
      MergeCoreW.time MC w S cands.reverse + 10 * cands.reverse.length + 40 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hf, hn, hPC]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have c₀ : x₁.mem f = cands.length := by subst hx₁; wram_simp [hn]
  have a₁ : x₁.regs (bZ MC DichotomyW.ChainToArray.hd) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bZ MC DichotomyW.ChainToArray.cnt) = cands.length := by
    subst hx₁; wram_simp [hn]
  have a₃ : x₁.regs (bZ MC DichotomyW.ChainToArray.frontier) = f + 1 := by
    subst hx₁; wram_simp
  have x₁ps : x₁.regs ps = PS := by subst hx₁; wram_simp [hPS]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁arr : x₁.regs arr = f := by subst hx₁; wram_simp [hf]
  have hct : DichotomyW.ChainToArray.time cands.length = cands.length * 10 + 8 := rfl
  wram_call (DichotomyW.ChainToArray.exec (x₁.comap (bZ MC)) (v := Step4CoW.tblPtr x.mem PC cands)
    (h := PC) (N := cands.length) (f := f + 1) a₁ a₂ a₃
    ((hch.mono_mem fun a ha => em₁ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed hZinj with y₁ ⟨⟨-, hfr₁, hval₁, hmem₁⟩, hout₁⟩
  have hfr₁' : y₁.regs aFrontier = f + 1 + cands.length := hfr₁
  have hm₁ : ∀ a < f + 1, y₁.mem a = x₁.mem a := hmem₁
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hm₁ a (by omega), em₁ a ha]
  have y₁ps : y₁.regs ps = PS := by rw [hout₁ ps o₁, x₁ps]
  have y₁beta : y₁.regs beta = radix w := by rw [hout₁ beta o₄, x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [hout₁ half o₅, x₁half]
  have y₁arr : y₁.regs arr = f := by rw [hout₁ arr o₉, x₁arr]
  have hArr : ArrAt (optCosetRep n n') 1 w y₁.mem f cands.reverse (f + 1 + cands.length) := by
    refine ⟨by omega, by rw [hrl], by rw [hm₁ f (by omega), c₀, hrl], fun i hi => ?_⟩
    rw [hval₁ i (by rw [← hrl]; exact hi)]
    exact (optCosetRep n n').mono ((optCosetRep n n').mono_mem (hent i hi) hmx₁) (by omega)
  have hS₁ : VecListAt w y₁.mem PS S.get (f + 1 + cands.length) :=
    Proj.vecListAt_mono (hS.mono_mem hmx₁) (by omega)
  wram_exec [hfr₁', y₁ps, y₁arr, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bK MC MergeCoreW.ps) = PS := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bK MC MergeCoreW.pa) = f := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bK MC MergeCoreW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bK MC MergeCoreW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bK MC MergeCoreW.frontier) = f + 1 + cands.length := by
    subst hx₂; wram_simp
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  have hfitK : Fits w (f + 1 + cands.length + MergeCoreW.time MC w S cands.reverse) :=
    hfit.of_le (by omega)
  wram_call ((MergeCoreW.exec MC hw (x₂.comap (bK MC)) (S := S) (cands := cands.reverse)
    (f := f + 1 + cands.length) b₃ b₄ b₅
    (by show VecListAt w x₂.mem (x₂.regs (bK MC MergeCoreW.ps)) S.get _; rw [b₁, em₂]; exact hS₁)
    (by show ArrAt (optCosetRep n n') 1 w x₂.mem (x₂.regs (bK MC MergeCoreW.pa)) _ _
        rw [b₂, em₂]; exact hArr) hfitK).rename hKinj)
    with y₂ ⟨hopt₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs kRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs kFrontier = F := ⟨_, rfl⟩
  have hopt : OptCosetAt w y₂.mem R₂
      (CosetF.merge O ((cands.reverse.filterMap id).filterMap fun D => D.rebaseList S)) F₂ := by
    rw [← hR₂, ← hF₂]; exact hopt₂
  have hlo' : f + 1 + cands.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi' : F₂ ≤ f + 1 + cands.length + MergeCoreW.time MC w S cands.reverse := by
    rw [← hF₂]; exact hhi₂
  have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hmx₁ a ha]
  have y₂beta : y₂.regs beta = radix w := by rw [hout₂ beta q₄, x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [hout₂ half q₅, x₂half]
  wram_exec [hR₂, hF₂]
  refine ⟨by wram_simp; exact hopt, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hm₂ a ha, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · wram_simp; rw [y₂beta, hbeta]
  · wram_simp; rw [y₂half, hhalf]

end MergeCodeW

/-- **The merge phase of the assembly** (`AsmCoW.MergeCode`): `MergeCodeW.program MC`, relative to
the code `MC` of the membership test. -/
def mergeCodeOf {O : MembershipOracle} (MC : MembershipCode O) : AsmCoW.MergeCode O where
  r := MC.r + 320
  code := MergeCodeW.program MC
  ps := MergeCodeW.ps
  pc := MergeCodeW.pc
  pn := MergeCodeW.pn
  beta := MergeCodeW.beta
  half := MergeCodeW.half
  frontier := MergeCodeW.frontier
  res := MergeCodeW.res
  roles_nodup := by simp [Fin.ext_iff]
  time := fun w {_ _} S cs => MergeCodeW.time MC w S cs
  exec := by
    intro w x n n' f S cands hw hbeta hhalf hf hS hc hn hfit
    exact MergeCodeW.exec MC x hw hbeta hhalf hf hS hc hn hfit

/-- **One fixed program**: the program of the merge phase depends only on the code `MC` of the
membership test (proof `rfl`). -/
theorem mergeCodeOf_code {O : MembershipOracle} (MC : MembershipCode O) :
    (mergeCodeOf MC).code = MergeCodeW.program MC :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
