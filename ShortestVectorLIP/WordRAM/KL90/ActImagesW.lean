import ShortestVectorLIP.WordRAM.KL90.ActionW2
import ShortestVectorLIP.WordRAM.KL90.PermFnW

/-!
# [KL90] toolkit on the word RAM (stage W1): induced permutations

Word-RAM (Level W) refinement of `actImages r pts S = S.map (inducedPerm r pts)` of
`Algorithm/KL90/Action.lean` (Luk93, (3.1)): for every generator `g`, the table of the induced
function (for each representative `pts[i]`, the first `j` with `r (g • pts[i]) pts[j]`, else `i`)
and the permutation `permOfFn` of it (`PermFnW`). Generic in a layout of points, an action code and
a test code of `WordRAM/Groups/PairStabilizer.lean`. No result of the paper is proved here.

## Level F

* `inducedFunA act r pts g` (the induced function for an abstract action), `val_inducedFunA`
  (the first index found by a scan of `List.range`), `inducedFunA_eq_inducedFun`,
  **`map_inducedFunA_eq`**: `S.map (permOfFn ∘ inducedFunA act r pts) = actImages r pts S` for
  `act g x = g • x`.

## Programs

* `ActImagesW` (`48 + bk Ca Ce` registers: own registers below `32`, `PermFnW` in a bank at `32`,
  the action and test codes in a shared bank at `48`; inputs `pS 0`, `pP 1`, `pc 2`, `nn 3`,
  `beta 4`, `half 5`, `frontier 6`, output `res 7`): the generators `S` (`PermListAt`), the points
  (`PtsAt`) and the context of the test give the images `S.map (permOfFn ∘ inducedFunA act (rel c) pts)`
  (`PermListAt`, degree `|pts|`); `exec`, `exec_rename`. Per generator: the table of the induced
  function (`point_exec`: per point one call of the action code and `|pts|` calls of the test code,
  `scan_exec`) and `PermFnW`. Costs: `time Ca Ce N |S| m cs s = |S| (genTime + 2) + 14` with
  `genTime = m (pointTime + 2) + PermFnW.time m + 27`,
  `pointTime = Ca.time N s + m (Ce.time N cs (s + s) + 19) + 27`;
  `alloc = 1 + |S| + |S| (3 m + 2) + Ca.time N s + Ce.time N cs (s + s)` (`time_mono`, `alloc_mono`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F -/

section InducedF

variable {N : ℕ} {X : Type*}

/-- **The induced function** for an abstract action: the first representative related to the image,
the identity where there is none. -/
def inducedFunA (act : Equiv.Perm (Fin N) → X → X) (r : X → X → Bool) (pts : List X)
    (g : Equiv.Perm (Fin N)) (i : Fin pts.length) : Fin pts.length :=
  ((List.finRange pts.length).find? fun j => r (act g pts[i]) pts[j]).getD i

/-- The test of the scan, on indices. -/
def scanP (act : Equiv.Perm (Fin N) → X → X) (r : X → X → Bool) (pts : List X)
    (g : Equiv.Perm (Fin N)) (i : Fin pts.length) (j : ℕ) : Bool :=
  if h : j < pts.length then r (act g pts[i]) pts[j] else false

/-- One more index of the scan. -/
theorem scan_find?_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).find? p = ((List.range k).find? p).or (if p k then some k else none) := by
  rw [List.range_succ, List.find?_append, List.find?_singleton]

/-- **The induced function is the first index found by the scan.** -/
theorem val_inducedFunA (act : Equiv.Perm (Fin N) → X → X) (r : X → X → Bool) (pts : List X)
    (g : Equiv.Perm (Fin N)) (i : Fin pts.length) :
    (inducedFunA act r pts g i : ℕ) =
      ((List.range pts.length).find? (scanP act r pts g i)).getD i := by
  have h : (List.range pts.length).find? (scanP act r pts g i) =
      ((List.finRange pts.length).find? fun j => r (act g pts[i]) pts[j]).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range, List.find?_map]
    congr 2
    funext j
    simp [scanP, j.2]
  rw [h, inducedFunA]
  cases ((List.finRange pts.length).find? fun j => r (act g pts[i]) pts[j]) <;> rfl

/-- With `act g x = g • x`, the induced function of the toolkit. -/
theorem inducedFunA_eq_inducedFun [MulAction (Equiv.Perm (Fin N)) X]
    (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x) (r : X → X → Bool)
    (pts : List X) (g : Equiv.Perm (Fin N)) :
    inducedFunA act r pts g = KL90.inducedFun r pts g := by
  funext i
  simp [inducedFunA, KL90.inducedFun, hact]

/-- **The images computed by `ActImagesW` are `actImages`.** -/
theorem map_inducedFunA_eq [MulAction (Equiv.Perm (Fin N)) X]
    (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x) (r : X → X → Bool)
    (pts : List X) (S : List (Equiv.Perm (Fin N))) :
    S.map (fun g => KL90.permOfFn (inducedFunA act r pts g)) = KL90.actImages r pts S := by
  simp only [KL90.actImages, inducedFunA_eq_inducedFun act hact]
  rfl

end InducedF

/-! ### `ActImagesW` -/

namespace ActImagesW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

section Regs

variable {M : ℕ}

/-- Input: the generators (`PermListAt`; preserved). -/
abbrev pS : Fin (48 + M) := ⟨0, by omega⟩
/-- Input: the points (`PtsAt`; preserved). -/
abbrev pP : Fin (48 + M) := ⟨1, by omega⟩
/-- Input: the context of the test (preserved). -/
abbrev pc : Fin (48 + M) := ⟨2, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (48 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (48 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (48 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (48 + M) := ⟨6, by omega⟩
/-- Output: the images (`PermListAt`). -/
abbrev res : Fin (48 + M) := ⟨7, by omega⟩
/-- The number of generators. -/
abbrev ns : Fin (48 + M) := ⟨8, by omega⟩
/-- The number of points. -/
abbrev mm : Fin (48 + M) := ⟨9, by omega⟩
/-- The generator index. -/
abbrev si : Fin (48 + M) := ⟨10, by omega⟩
/-- The current generator. -/
abbrev gp : Fin (48 + M) := ⟨11, by omega⟩
/-- The table of the induced function. -/
abbrev tb : Fin (48 + M) := ⟨12, by omega⟩
/-- The point index. -/
abbrev ii : Fin (48 + M) := ⟨13, by omega⟩
/-- The scan index. -/
abbrev jj : Fin (48 + M) := ⟨14, by omega⟩
/-- The image of the current point. -/
abbrev yv : Fin (48 + M) := ⟨15, by omega⟩
/-- `1` once a related point is found. -/
abbrev fnd : Fin (48 + M) := ⟨16, by omega⟩
/-- The first related index (or the point index). -/
abbrev ans : Fin (48 + M) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev t : Fin (48 + M) := ⟨18, by omega⟩
/-- Address scratch. -/
abbrev ad : Fin (48 + M) := ⟨19, by omega⟩
/-- Constant one. -/
abbrev one : Fin (48 + M) := ⟨20, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (48 + M) := ⟨21, by omega⟩
/-- The frontier before the current point. -/
abbrev saveF : Fin (48 + M) := ⟨22, by omega⟩
/-- The current point. -/
abbrev ptI : Fin (48 + M) := ⟨23, by omega⟩
/-- The compared point. -/
abbrev ptJ : Fin (48 + M) := ⟨24, by omega⟩
/-- `PermFnW.pg` in the bank. -/
abbrev fPg : Fin (48 + M) := ⟨32, by omega⟩
/-- `PermFnW.mm` in the bank. -/
abbrev fMm : Fin (48 + M) := ⟨33, by omega⟩
/-- `PermFnW.frontier` in the bank. -/
abbrev fFr : Fin (48 + M) := ⟨34, by omega⟩
/-- `PermFnW.res` in the bank. -/
abbrev fRes : Fin (48 + M) := ⟨35, by omega⟩

end Regs

/-- The bank of `PermFnW`: register `j` is register `32 + j`. -/
def fbank {M : ℕ} (j : Fin 16) : Fin (48 + M) := ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank of the action and test codes: register `j` is register `48 + j`. -/
def obank {M k : ℕ} (hk : k ≤ M) (j : Fin k) : Fin (48 + M) := ⟨48 + j.val, by have := j.2; omega⟩

theorem fbank_injective {M : ℕ} : (fbank (M := M)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [fbank] at this; exact Fin.ext (by omega)

theorem fbank_ne {M : ℕ} (j : Fin 16) (i : Fin (48 + M)) (hi : i.val < 32 ∨ 48 ≤ i.val) :
    fbank j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; have h₂ := j.2; simp only [fbank] at h₁; omega

theorem obank_injective {M k : ℕ} (hk : k ≤ M) : (obank hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [obank] at this; exact Fin.ext (by omega)

theorem obank_ne {M k : ℕ} (hk : k ≤ M) (j : Fin k) (i : Fin (48 + M)) (hi : i.val < 48) :
    obank hk j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; simp only [obank] at h₁; omega

section Roles

variable {Ca : ActCode R act} {Ce : EqvCode R RC rel}

/-- Bank register `Ca.pg`. -/
abbrev aPg : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.pg
/-- Bank register `Ca.px`. -/
abbrev aPx : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.px
/-- Bank register `Ca.nn`. -/
abbrev aNn : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.nn
/-- Bank register `Ca.beta`. -/
abbrev aBeta : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.beta
/-- Bank register `Ca.half`. -/
abbrev aHalf : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.half
/-- Bank register `Ca.frontier`. -/
abbrev aFr : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.frontier
/-- Bank register `Ca.res`. -/
abbrev aRes : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leA Ca Ce) Ca.res
/-- Bank register `Ce.pc`. -/
abbrev ePc : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.pc
/-- Bank register `Ce.pa`. -/
abbrev ePa : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.pa
/-- Bank register `Ce.pb`. -/
abbrev ePb : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.pb
/-- Bank register `Ce.nn`. -/
abbrev eNn : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.nn
/-- Bank register `Ce.beta`. -/
abbrev eBeta : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.beta
/-- Bank register `Ce.half`. -/
abbrev eHalf : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.half
/-- Bank register `Ce.frontier`. -/
abbrev eFr : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.frontier
/-- Bank register `Ce.flag`. -/
abbrev eFlag : Fin (48 + ActOrbitW.bk Ca Ce) := obank (ActOrbitW.leE Ca Ce) Ce.flag

end Roles

/-- The roles of the action code are distinct registers. -/
theorem aroles (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    aPg (Ca := Ca) (Ce := Ce) ≠ aPx ∧ aPg (Ca := Ca) (Ce := Ce) ≠ aNn ∧
      aPg (Ca := Ca) (Ce := Ce) ≠ aBeta ∧ aPg (Ca := Ca) (Ce := Ce) ≠ aHalf ∧
      aPg (Ca := Ca) (Ce := Ce) ≠ aFr ∧ aPx (Ca := Ca) (Ce := Ce) ≠ aNn ∧
      aPx (Ca := Ca) (Ce := Ce) ≠ aBeta ∧ aPx (Ca := Ca) (Ce := Ce) ≠ aHalf ∧
      aPx (Ca := Ca) (Ce := Ce) ≠ aFr ∧ aNn (Ca := Ca) (Ce := Ce) ≠ aBeta ∧
      aNn (Ca := Ca) (Ce := Ce) ≠ aHalf ∧ aNn (Ca := Ca) (Ce := Ce) ≠ aFr ∧
      aBeta (Ca := Ca) (Ce := Ce) ≠ aHalf ∧ aBeta (Ca := Ca) (Ce := Ce) ≠ aFr ∧
      aHalf (Ca := Ca) (Ce := Ce) ≠ aFr := by
  have hnd := Ca.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, -⟩, ⟨n23, n24, n25, n26, -⟩, ⟨n34, n35, n36, -⟩,
    ⟨n45, n46, -⟩, ⟨n56, -⟩, -⟩ := hnd
  have inj := obank_injective (M := ActOrbitW.bk Ca Ce) (ActOrbitW.leA Ca Ce)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n23, inj.ne n24,
    inj.ne n25, inj.ne n26, inj.ne n34, inj.ne n35, inj.ne n36, inj.ne n45, inj.ne n46,
    inj.ne n56⟩

/-- The roles of the test code are distinct registers. -/
theorem eroles (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    ePc (Ca := Ca) (Ce := Ce) ≠ ePa ∧ ePc (Ca := Ca) (Ce := Ce) ≠ ePb ∧
      ePc (Ca := Ca) (Ce := Ce) ≠ eNn ∧ ePc (Ca := Ca) (Ce := Ce) ≠ eBeta ∧
      ePc (Ca := Ca) (Ce := Ce) ≠ eHalf ∧ ePc (Ca := Ca) (Ce := Ce) ≠ eFr ∧
      ePa (Ca := Ca) (Ce := Ce) ≠ ePb ∧ ePa (Ca := Ca) (Ce := Ce) ≠ eNn ∧
      ePa (Ca := Ca) (Ce := Ce) ≠ eBeta ∧ ePa (Ca := Ca) (Ce := Ce) ≠ eHalf ∧
      ePa (Ca := Ca) (Ce := Ce) ≠ eFr ∧ ePb (Ca := Ca) (Ce := Ce) ≠ eNn ∧
      ePb (Ca := Ca) (Ce := Ce) ≠ eBeta ∧ ePb (Ca := Ca) (Ce := Ce) ≠ eHalf ∧
      ePb (Ca := Ca) (Ce := Ce) ≠ eFr ∧ eNn (Ca := Ca) (Ce := Ce) ≠ eBeta ∧
      eNn (Ca := Ca) (Ce := Ce) ≠ eHalf ∧ eNn (Ca := Ca) (Ce := Ce) ≠ eFr ∧
      eBeta (Ca := Ca) (Ce := Ce) ≠ eHalf ∧ eBeta (Ca := Ca) (Ce := Ce) ≠ eFr ∧
      eHalf (Ca := Ca) (Ce := Ce) ≠ eFr := by
  have hnd := Ce.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, -⟩, ⟨n23, n24, n25, n26, n27, -⟩,
    ⟨n34, n35, n36, n37, -⟩, ⟨n45, n46, n47, -⟩, ⟨n56, n57, -⟩, ⟨n67, -⟩, -⟩ := hnd
  have inj := obank_injective (M := ActOrbitW.bk Ca Ce) (ActOrbitW.leE Ca Ce)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n17, inj.ne n23,
    inj.ne n24, inj.ne n25, inj.ne n26, inj.ne n27, inj.ne n34, inj.ne n35, inj.ne n36,
    inj.ne n37, inj.ne n45, inj.ne n46, inj.ne n47, inj.ne n56, inj.ne n57, inj.ne n67⟩

/-- The test code in the bank. -/
def eqvCode (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (48 + ActOrbitW.bk Ca Ce) :=
  Ce.code.rename (obank (ActOrbitW.leE Ca Ce))

/-- The action code in the bank. -/
def actCode (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (48 + ActOrbitW.bk Ca Ce) :=
  Ca.code.rename (obank (ActOrbitW.leA Ca Ce))

/-- Compare the image with point `jj`, keeping the first related index. -/
def scanBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) := ram[
  ad ← pP + one; ad ← ad + jj; ptJ ← *ad;
  ePc ← pc; ePa ← yv; ePb ← ptJ; eNn ← nn; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪eqvCode Ca Ce⟫; t ← eFlag;
  if t = zero then [ t ← t ] else [ if fnd = zero then [ ans ← jj; fnd ← one ] else [ t ← t ] ];
  jj ← jj + one ]

/-- All points. -/
def scanLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) :=
  .loop (.lt jj mm) (scanBody Ca Ce)

set_option maxHeartbeats 2000000 in
/-- **The scan.** With the image `a` at `yv`, the points `pts` at `pP` and the context `c` at `pc`
below the frontier `F`, `jj = 0`, `fnd = 0` and the point index `i` in `ans`, the scan sets `fnd`
to `1` iff some point is related to `a`, and `ans` to the first such index (else `i`), calling
the test code once per point. Memory below `F` and the registers below `32` other than `ad`, `t`,
`ptJ`, `fnd`, `ans`, `jj` are unchanged. -/
theorem scan_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w) {N : ℕ}
    {c : Cx N} {pts : List (X N)} {a : X N} {s : ℕ} (p : ℕ → Bool)
    (hp : ∀ j (hj : j < pts.length), p j = rel c a pts[j])
    (y : Data (48 + ActOrbitW.bk Ca Ce)) {F i : ℕ} (hF : y.regs frontier = F)
    (hpc : RC.At w y.mem (y.regs pc) c F) (hyv : R.At w y.mem (y.regs yv) a F)
    (hP : PtsAt R w y.mem (y.regs pP) pts F) (hmm : y.regs mm = pts.length)
    (hnn : y.regs nn = N) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (hjj : y.regs jj = 0)
    (hfnd : y.regs fnd = 0) (hans : y.regs ans = i) (has : R.size a = s)
    (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (F + Ce.time N (RC.size c) (s + s))) :
    ∃ z, ExecWithin w (scanLoop Ca Ce) y z
        (pts.length * (Ce.time N (RC.size c) (s + s) + 17 + 2) + 2) ∧
      z.regs fnd = ((List.range pts.length).find? p).isSome.toNat ∧
      z.regs ans = ((List.range pts.length).find? p).getD i ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ → j ≠ fnd →
        j ≠ ans → j ≠ jj → z.regs j = y.regs j := by
  set T := Ce.time N (RC.size c) (s + s) with hT
  have hq := hP.1
  have hfq : Fits w F := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21⟩ := eroles Ca Ce
  let P : ℕ → Data (48 + ActOrbitW.bk Ca Ce) → Prop := fun k z =>
    z.regs fnd = ((List.range k).find? p).isSome.toNat ∧
      z.regs ans = ((List.range k).find? p).getD i ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ → j ≠ fnd →
        j ≠ ans → j ≠ jj → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs jj) z → z.regs jj < pts.length →
      ∃ z', ExecWithin w (scanBody Ca Ce) z z' (T + 17) ∧ P (z.regs jj + 1) z' ∧
        z'.regs jj = z.regs jj + 1 := by
    intro z ⟨hzf, hza, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs jj = k := ⟨_, rfl⟩
    rw [hk] at hzf hza hlt ⊢
    have r_pP : z.regs pP = y.regs pP := hzr pP (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have r_pc : z.regs pc = y.regs pc := hzr pc (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have r_yv : z.regs yv = y.regs yv := hzr yv (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have r_nn : z.regs nn = N := (hzr nn (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hnn
    have r_beta : z.regs beta = radix w := (hzr beta (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hbeta
    have r_half : z.regs half = w / 2 := (hzr half (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hhalf
    have r_fr : z.regs frontier = F := (hzr frontier (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hF
    have r_one : z.regs one = 1 := (hzr one (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hone
    have r_zero : z.regs zero = 0 := (hzr zero (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)).trans hzero
    have hreadJ : z.mem (y.regs pP + 1 + k) = y.mem (y.regs pP + 1 + k) := hzm _ (by omega)
    have hptk : R.At w z.mem (y.mem (y.regs pP + 1 + k)) pts[k] F :=
      R.mono_mem (hP.2.2 k hlt) hzm
    have f1 : Fits w (y.regs pP + 1) := hfq.of_le (by omega)
    have f2 : Fits w (y.regs pP + 1 + k) := hfq.of_le (by omega)
    have f3 : Fits w (k + 1) := hfq.of_le (by omega)
    unfold scanBody
    wram_exec [r_pP, r_one, hk, hreadJ]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have k₁ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ≠ ad → j ≠ ptJ →
        z₁.regs j = z.regs j := by
      intro j hj h₁ h₂
      have n₁ := obank_ne (ActOrbitW.leE Ca Ce) Ce.pc j (by omega)
      have n₂ := obank_ne (ActOrbitW.leE Ca Ce) Ce.pa j (by omega)
      have n₃ := obank_ne (ActOrbitW.leE Ca Ce) Ce.pb j (by omega)
      have n₄ := obank_ne (ActOrbitW.leE Ca Ce) Ce.nn j (by omega)
      have n₅ := obank_ne (ActOrbitW.leE Ca Ce) Ce.beta j (by omega)
      have n₆ := obank_ne (ActOrbitW.leE Ca Ce) Ce.half j (by omega)
      have n₇ := obank_ne (ActOrbitW.leE Ca Ce) Ce.frontier j (by omega)
      subst hz₁
      wram_simp
    obtain ⟨z₂, hz₂, hflag₂, -, -, hmem₂, -, hframe₂⟩ :=
      Ce.exec_rename (obank_injective (ActOrbitW.leE Ca Ce)) z₁ (f := F) (c := c) (a := a)
        (b := pts[k]) hw
        (by subst hz₁; wram_simp [d16, d17, d18, d19, d20, d21, r_beta])
        (by subst hz₁; wram_simp [d19, d20, d21, r_half])
        (by subst hz₁; wram_simp [d15, d18, d16, d17, d12, r_nn])
        (by subst hz₁; wram_simp [r_fr])
        (by
          have e : z₁.regs ePc = y.regs pc := by
            subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6, r_pc]
          rw [e, em₁]
          exact RC.mono_mem hpc hzm)
        (by
          have e : z₁.regs ePa = y.regs yv := by
            subst hz₁; wram_simp [d7, d8, d9, d10, d11, r_yv]
          rw [e, em₁]
          exact R.mono_mem hyv hzm)
        (by
          have e : z₁.regs ePb = y.mem (y.regs pP + 1 + k) := by
            subst hz₁; wram_simp [d12, d13, d14, d15, hk, hreadJ]
          rw [e, em₁]
          exact hptk)
        (by rw [has, hsz _ (List.getElem_mem hlt)]; exact hfit)
    rw [has, hsz _ (List.getElem_mem hlt)] at hz₂
    refine WP.of_execWithin hz₂ ?_
    have k₂ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → z₂.regs j = z₁.regs j :=
      fun j hj => hframe₂ j fun l => obank_ne _ l j (by omega)
    have hflag : z₂.regs eFlag = (p k).toNat := by
      rw [hp k hlt]; exact hflag₂
    have z₂zero : z₂.regs zero = 0 := by
      rw [k₂ zero (by simp), k₁ zero (by simp) (by simp) (by simp), r_zero]
    have z₂one : z₂.regs one = 1 := by
      rw [k₂ one (by simp), k₁ one (by simp) (by simp) (by simp), r_one]
    have z₂fnd : z₂.regs fnd = ((List.range k).find? p).isSome.toNat := by
      rw [k₂ fnd (by simp), k₁ fnd (by simp) (by simp) (by simp), hzf]
    have z₂jj : z₂.regs jj = k := by
      rw [k₂ jj (by simp), k₁ jj (by simp) (by simp) (by simp), hk]
    have hm₂ : ∀ b < F, z₂.mem b = y.mem b := fun b hb => by
      rw [hmem₂ b hb, em₁, hzm b hb]
    have hr₂ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ →
        j ≠ fnd → j ≠ ans → j ≠ jj → z₂.regs j = y.regs j := fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [k₂ j hj, k₁ j hj h₁ h₃]; exact hzr j hj h₁ h₂ h₃ h₄ h₅ h₆
    have hsucc := scan_find?_range_succ p k
    cases hpk : p k with
    | false =>
      rw [hpk] at hflag hsucc
      simp only [Bool.false_eq_true, ite_false, Option.or_none] at hsucc
      wram_exec [hflag, z₂zero, z₂jj, z₂one]
      refine ⟨?_, by wram_simp⟩
      dsimp only [P]
      refine ⟨?_, ?_, fun b hb => by wram_simp; exact hm₂ b hb, fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
      · wram_simp [z₂fnd, hsucc]
      · wram_simp [hsucc]
        rw [k₂ ans (by simp), k₁ ans (by simp) (by simp) (by simp), hza]
      · wram_simp; exact hr₂ j hj h₁ h₂ h₃ h₄ h₅ h₆
    | true =>
      rw [hpk] at hflag hsucc
      simp only [ite_true] at hsucc
      cases hfk : (List.range k).find? p with
      | some j₀ =>
        rw [hfk] at z₂fnd hsucc
        simp only [Option.isSome_some, Bool.toNat_true, Option.some_or] at z₂fnd hsucc
        wram_exec [hflag, z₂zero, z₂jj, z₂one, z₂fnd]
        refine ⟨?_, by wram_simp⟩
        dsimp only [P]
        refine ⟨?_, ?_, fun b hb => by wram_simp; exact hm₂ b hb,
          fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
        · wram_simp [hsucc, z₂fnd]; rfl
        · wram_simp [hsucc]
          rw [k₂ ans (by simp), k₁ ans (by simp) (by simp) (by simp), hza, hfk]
        · wram_simp; exact hr₂ j hj h₁ h₂ h₃ h₄ h₅ h₆
      | none =>
        rw [hfk] at z₂fnd hsucc
        simp only [Option.isSome_none, Bool.toNat_false, Option.none_or] at z₂fnd hsucc
        wram_exec [hflag, z₂zero, z₂jj, z₂one, z₂fnd]
        refine ⟨?_, by wram_simp⟩
        dsimp only [P]
        refine ⟨?_, ?_, fun b hb => by wram_simp; exact hm₂ b hb,
          fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
        · wram_simp [hsucc]; rfl
        · wram_simp [hsucc]; rfl
        · wram_simp; exact hr₂ j hj h₁ h₂ h₃ h₄ h₅ h₆
  have hP0 : P (y.regs jj) y := by
    rw [hjj]
    refine ⟨by rw [hfnd]; rfl, by rw [hans]; rfl, fun b _ => rfl,
      fun j _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzf, hza, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := jj) (limit := mm) (body := scanBody Ca Ce)
      (N := pts.length) (T := T + 17) P
      (fun z hz => (hz.2.2.2 mm (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).trans hmm)
      hstep (by rw [hjj]; exact Nat.zero_le _) hP0
  rw [hjj, Nat.sub_zero] at hz
  exact ⟨z, hz, hzf, hza, hzm, hzr⟩

/-- One point: its image under the current generator (the action code), the scan, the table cell;
the frontier reset. -/
def pointBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) := ram[
  ad ← pP + one; ad ← ad + ii; ptI ← *ad; saveF ← frontier;
  aPg ← gp; aPx ← ptI; aNn ← nn; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪actCode Ca Ce⟫; yv ← aRes; frontier ← aFr;
  fnd ← zero; ans ← ii; jj ← zero; ⟪scanLoop Ca Ce⟫;
  ad ← tb + one; ad ← ad + ii; *ad ← ans; frontier ← saveF; ii ← ii + one ]

/-- All points. -/
def pointLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) :=
  .loop (.lt ii mm) (pointBody Ca Ce)

/-- The instruction bound of one point, for `m` points, a context of size `cs` and points of
size `s`. -/
def pointTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s m : ℕ) : ℕ :=
  Ca.time N s + (m * (Ce.time N cs (s + s) + 17 + 2) + 2) + 25

/-- The scratch registers of a point. -/
abbrev ptRegs {M : ℕ} : List (Fin (48 + M)) := [ad, t, ptJ, fnd, ans, jj, ptI, saveF, yv, ii]

/-- The induced function as a table of numbers. -/
def tableVal {N : ℕ} {Y : Type*} (actY : Equiv.Perm (Fin N) → Y → Y) (r : Y → Y → Bool)
    (pts : List Y) (g : Equiv.Perm (Fin N)) (i : ℕ) : ℕ :=
  if h : i < pts.length then (inducedFunA actY r pts g ⟨i, h⟩ : ℕ) else 0

set_option maxHeartbeats 4000000 in
/-- **The table of the induced function** of one generator `σ` (at `gp`): with the points at `pP`
and the context at `pc` below `TB`, the cell `TB` written, the frontier at `TB + 1 + m`
(`m = |pts|`) and `ii = 0`, the loop writes `(inducedFunA act (rel c) pts σ i : ℕ)` to the cells
`TB + 1 + i`, keeping the frontier and the memory below `TB + 1`. -/
theorem point_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w) {N : ℕ}
    {c : Cx N} {pts : List (X N)} {σ : Equiv.Perm (Fin N)} {s TB : ℕ}
    (z₀ : Data (48 + ActOrbitW.bk Ca Ce))
    (hF : z₀.regs frontier = TB + 1 + pts.length) (htb : z₀.regs tb = TB)
    (hgp : PermAt w z₀.mem (z₀.regs gp) σ TB) (hpc : RC.At w z₀.mem (z₀.regs pc) c TB)
    (hP : PtsAt R w z₀.mem (z₀.regs pP) pts TB) (hmm : z₀.regs mm = pts.length)
    (hnn : z₀.regs nn = N) (hbeta : z₀.regs beta = radix w) (hhalf : z₀.regs half = w / 2)
    (hone : z₀.regs one = 1) (hzero : z₀.regs zero = 0) (hii : z₀.regs ii = 0)
    (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (TB + 1 + pts.length + Ca.time N s + Ce.time N (RC.size c) (s + s))) :
    ∃ z, ExecWithin w (pointLoop Ca Ce) z₀ z
        (pts.length * (pointTime Ca Ce N (RC.size c) s pts.length + 2) + 2) ∧
      (∀ i < pts.length, z.mem (TB + 1 + i) = tableVal act (rel c) pts σ i) ∧
      (∀ a < TB + 1, z.mem a = z₀.mem a) ∧
      ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ ptRegs → z.regs j = z₀.regs j := by
  set m := pts.length with hm
  set Ta := Ca.time N s with hTa
  set Te := Ce.time N (RC.size c) (s + s) with hTe
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := aroles Ca Ce
  have hq := hP.1
  have hgq := hgp.1
  let Q : ℕ → Data (48 + ActOrbitW.bk Ca Ce) → Prop := fun i z =>
    (∀ i' < i, z.mem (TB + 1 + i') = tableVal act (rel c) pts σ i') ∧
      (∀ a < TB + 1 + m, ¬(TB + 1 ≤ a ∧ a < TB + 1 + i) → z.mem a = z₀.mem a) ∧
      ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ ptRegs → z.regs j = z₀.regs j
  have hstep : ∀ z, Q (z.regs ii) z → z.regs ii < m →
      ∃ z', ExecWithin w (pointBody Ca Ce) z z' (pointTime Ca Ce N (RC.size c) s m) ∧
        Q (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
    intro z ⟨hzd, hzm, hzr⟩ hlt
    obtain ⟨i, hi⟩ : ∃ i, z.regs ii = i := ⟨_, rfl⟩
    rw [hi] at hzd hzm hlt ⊢
    have hr : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ ptRegs →
        z.regs j = z₀.regs j := hzr
    have r_pP : z.regs pP = z₀.regs pP := hr pP (by simp) (by simp)
    have r_pc : z.regs pc = z₀.regs pc := hr pc (by simp) (by simp)
    have r_gp : z.regs gp = z₀.regs gp := hr gp (by simp) (by simp)
    have r_tb : z.regs tb = TB := (hr tb (by simp) (by simp)).trans htb
    have r_mm : z.regs mm = m := (hr mm (by simp) (by simp)).trans hmm
    have r_nn : z.regs nn = N := (hr nn (by simp) (by simp)).trans hnn
    have r_beta : z.regs beta = radix w := (hr beta (by simp) (by simp)).trans hbeta
    have r_half : z.regs half = w / 2 := (hr half (by simp) (by simp)).trans hhalf
    have r_fr : z.regs frontier = TB + 1 + m := (hr frontier (by simp) (by simp)).trans hF
    have r_one : z.regs one = 1 := (hr one (by simp) (by simp)).trans hone
    have r_zero : z.regs zero = 0 := (hr zero (by simp) (by simp)).trans hzero
    have hmT : ∀ a < TB, z.mem a = z₀.mem a := fun a ha => hzm a (by omega) (by omega)
    have hreadI : z.mem (z₀.regs pP + 1 + i) = z₀.mem (z₀.regs pP + 1 + i) := hmT _ (by omega)
    have hpti : R.At w z.mem (z₀.mem (z₀.regs pP + 1 + i)) pts[i] (TB + 1 + m) :=
      R.mono (R.mono_mem (hP.2.2 i hlt) hmT) (by omega)
    have hσz : PermAt w z.mem (z₀.regs gp) σ (TB + 1 + m) := (hgp.mono_mem hmT).mono (by omega)
    have hcz : RC.At w z.mem (z₀.regs pc) c (TB + 1 + m) := RC.mono (RC.mono_mem hpc hmT) (by omega)
    have hPz : PtsAt R w z.mem (z₀.regs pP) pts (TB + 1 + m) := (hP.mono_mem hmT).mono (by omega)
    have f1 : Fits w (z₀.regs pP + 1) := hfit.of_le (by omega)
    have f2 : Fits w (z₀.regs pP + 1 + i) := hfit.of_le (by omega)
    have f3 : Fits w (TB + 1) := hfit.of_le (by omega)
    have f4 : Fits w (TB + 1 + i) := hfit.of_le (by omega)
    have f5 : Fits w (i + 1) := hfit.of_le (by omega)
    have hsi : R.size pts[i] = s := hsz _ (List.getElem_mem hlt)
    unfold pointBody
    wram_exec [r_pP, r_one, hi, hreadI, r_fr]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have k₁ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ≠ ad → j ≠ ptI → j ≠ saveF →
        z₁.regs j = z.regs j := by
      intro j hj h₁ h₂ h₃
      have n₁ := obank_ne (ActOrbitW.leA Ca Ce) Ca.pg j (by omega)
      have n₂ := obank_ne (ActOrbitW.leA Ca Ce) Ca.px j (by omega)
      have n₃ := obank_ne (ActOrbitW.leA Ca Ce) Ca.nn j (by omega)
      have n₄ := obank_ne (ActOrbitW.leA Ca Ce) Ca.beta j (by omega)
      have n₅ := obank_ne (ActOrbitW.leA Ca Ce) Ca.half j (by omega)
      have n₆ := obank_ne (ActOrbitW.leA Ca Ce) Ca.frontier j (by omega)
      subst hz₁
      wram_simp
    obtain ⟨z₂, hz₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
      Ca.exec_rename (obank_injective (ActOrbitW.leA Ca Ce)) z₁ (f := TB + 1 + m) (σ := σ)
        (p := pts[i]) hw
        (by subst hz₁; wram_simp [d13, d14, r_beta])
        (by subst hz₁; wram_simp [d15, r_half])
        (by subst hz₁; wram_simp [d10, d11, d12, r_nn])
        (by subst hz₁; wram_simp [r_fr])
        (by
          have e : z₁.regs aPg = z₀.regs gp := by
            subst hz₁; wram_simp [d1, d2, d3, d4, d5, r_gp]
          rw [e, em₁]
          exact hσz)
        (by
          have e : z₁.regs aPx = z₀.mem (z₀.regs pP + 1 + i) := by
            subst hz₁; wram_simp [d6, d7, d8, d9, r_pP, r_one, hi, hreadI]
          rw [e, em₁]
          exact hpti)
        (by rw [hsi]; exact hfit.of_le (by omega))
    rw [hsi] at hz₂ hhi₂
    refine WP.of_execWithin hz₂ ?_
    obtain ⟨F₂, hF₂⟩ : ∃ F₂, z₂.regs aFr = F₂ := ⟨_, rfl⟩
    have hout₂' : R.At w z₂.mem (z₂.regs aRes) (act σ pts[i]) F₂ := by rw [← hF₂]; exact hout₂
    have hlo₂' : TB + 1 + m ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ TB + 1 + m + Ta := by rw [← hF₂]; exact hhi₂
    have k₂ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → z₂.regs j = z₁.regs j :=
      fun j hj => hframe₂ j fun l => obank_ne _ l j (by omega)
    have hm₂ : ∀ a < TB + 1 + m, z₂.mem a = z.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    wram_exec [hF₂]
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = z₂.mem := by subst hz₃; rfl
    have hsa : R.size (act σ pts[i]) = s := by rw [Ca.size_act]; exact hsi
    have hpts₃ : PtsAt R w z₃.mem (z₃.regs pP) pts F₂ := by
      have e : z₃.regs pP = z₀.regs pP := by
        subst hz₃; wram_simp; rw [k₂ pP (by simp), k₁ pP (by simp) (by simp) (by simp) (by simp)]
        exact r_pP
      rw [e, em₃]
      exact (hPz.mono_mem hm₂).mono hlo₂'
    obtain ⟨z₄, hz₄, hz₄f, hz₄a, hz₄m, hz₄r⟩ :=
      scan_exec Ca Ce hw (c := c) (pts := pts) (a := act σ pts[i]) (s := s)
        (scanP act (rel c) pts σ ⟨i, hlt⟩)
        (fun j hj => by simp [scanP, hj]) z₃ (F := F₂) (i := i)
        (by subst hz₃; wram_simp)
        (by
          have e : z₃.regs pc = z₀.regs pc := by
            subst hz₃; wram_simp; rw [k₂ pc (by simp), k₁ pc (by simp) (by simp) (by simp) (by simp)]
            exact r_pc
          rw [e, em₃]
          exact RC.mono (RC.mono_mem hcz hm₂) hlo₂')
        (by subst hz₃; wram_simp; exact hout₂')
        hpts₃
        (by subst hz₃; wram_simp; rw [k₂ mm (by simp), k₁ mm (by simp) (by simp) (by simp) (by simp)]
            exact r_mm)
        (by subst hz₃; wram_simp; rw [k₂ nn (by simp), k₁ nn (by simp) (by simp) (by simp) (by simp)]
            exact r_nn)
        (by subst hz₃; wram_simp
            rw [k₂ beta (by simp), k₁ beta (by simp) (by simp) (by simp) (by simp)]; exact r_beta)
        (by subst hz₃; wram_simp
            rw [k₂ half (by simp), k₁ half (by simp) (by simp) (by simp) (by simp)]; exact r_half)
        (by subst hz₃; wram_simp
            rw [k₂ one (by simp), k₁ one (by simp) (by simp) (by simp) (by simp)]; exact r_one)
        (by subst hz₃; wram_simp
            rw [k₂ zero (by simp), k₁ zero (by simp) (by simp) (by simp) (by simp)]; exact r_zero)
        (by subst hz₃; wram_simp
            rw [k₂ zero (by simp), k₁ zero (by simp) (by simp) (by simp) (by simp)]; exact r_zero)
        (by subst hz₃; wram_simp
            rw [k₂ zero (by simp), k₁ zero (by simp) (by simp) (by simp) (by simp)]; exact r_zero)
        (by subst hz₃; wram_simp
            rw [k₂ ii (by simp), k₁ ii (by simp) (by simp) (by simp) (by simp)]; exact hi)
        hsa hsz (hfit.of_le (by omega))
    refine WP.of_execWithin hz₄ ?_
    have hval : z₄.regs ans = tableVal act (rel c) pts σ i := by
      rw [hz₄a]
      unfold tableVal
      rw [dite_eq_left_of_eq_true (eq_true hlt), val_inducedFunA]
    have r4 : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ ptRegs → j ≠ frontier →
        z₄.regs j = z₀.regs j := by
      intro j hj hn hfr
      simp only [ptRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := hn
      rw [hz₄r j hj h₁ h₂ h₃ h₄ h₅ h₆]
      subst hz₃
      simp only [Data.set, Function.update_of_ne h₉, Function.update_of_ne hfr,
        Function.update_of_ne h₄, Function.update_of_ne h₅, Function.update_of_ne h₆]
      rw [k₂ j hj, k₁ j hj h₁ h₇ h₈]
      exact hr j hj (by simp [ptRegs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀])
    have z₄tb : z₄.regs tb = TB := (r4 tb (by simp) (by simp) (by simp)).trans htb
    have z₄one : z₄.regs one = 1 := (r4 one (by simp) (by simp) (by simp)).trans hone
    have z₄ii : z₄.regs ii = i := by
      rw [hz₄r ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      subst hz₃; wram_simp
      rw [k₂ ii (by simp), k₁ ii (by simp) (by simp) (by simp) (by simp), hi]
    have z₄sF : z₄.regs saveF = TB + 1 + m := by
      rw [hz₄r saveF (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      subst hz₃; wram_simp
      rw [k₂ saveF (by simp)]
      subst hz₁; wram_simp [r_fr]
    have hm₄ : ∀ a < TB + 1 + m, z₄.mem a = z.mem a := fun a ha => by
      rw [hz₄m a (by omega), em₃, hm₂ a ha]
    wram_exec [z₄tb, z₄one, z₄ii, hval, z₄sF]
    refine ⟨by unfold pointTime; simp only [← hm]; omega, ?_, by wram_simp⟩
    dsimp only [Q]
    refine ⟨fun i' hi' => ?_, fun a ha hna => ?_, fun j hj hn => ?_⟩
    · simp only [Data.write_mem, Data.set]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · rw [Function.update_of_ne (by omega), hm₄ _ (by omega), hzd i' hi']
      · rw [Function.update_self]
    · simp only [Data.write_mem, Data.set]
      rw [Function.update_of_ne (by omega), hm₄ a ha, hzm a ha (by omega)]
    · by_cases hfr : j = frontier
      · subst hfr
        wram_simp
        exact hF.symm
      · have hn' := hn
        simp only [ptRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨h₁, -, -, -, -, -, -, -, -, h₁₀⟩ := hn'
        simp only [Data.set, Data.write_regs, Function.update_of_ne h₁, Function.update_of_ne h₁₀,
          Function.update_of_ne hfr]
        exact r4 j hj hn hfr
  have hQ0 : Q (z₀.regs ii) z₀ := by
    rw [hii]
    exact ⟨fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ _ => rfl, fun j _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzd, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := mm) (body := pointBody Ca Ce)
      (N := m) (T := pointTime Ca Ce N (RC.size c) s m) Q
      (fun z hz => (hz.2.2 mm (by simp) (by simp)).trans hmm) hstep
      (by rw [hii]; exact Nat.zero_le _) hQ0
  rw [hii, Nat.sub_zero] at hz
  exact ⟨z, hz, hzd, fun a ha => hzm a (by omega) (by omega), hzr⟩

/-- One generator: the table of its induced function (`pointLoop`), the permutation of it
(`PermFnW`), and its pointer in the output header. -/
def genBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) := ram[
  gp ← pS + one; gp ← gp + si; gp ← *gp;
  tb ← frontier; *tb ← mm; frontier ← tb + one; frontier ← frontier + mm; ii ← zero;
  ⟪pointLoop Ca Ce⟫;
  fPg ← tb; fFr ← frontier; ⟪PermFnW.program.rename fbank⟫; t ← fRes; frontier ← fFr;
  ad ← res + one; ad ← ad + si; *ad ← t; si ← si + one ]

/-- All generators. -/
def genLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) :=
  .loop (.lt si ns) (genBody Ca Ce)

/-- **The induced permutations of all generators**: the header of the output, then the
generators. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (48 + ActOrbitW.bk Ca Ce) := ram[
  zero ← #0; one ← #1; ns ← *pS; mm ← *pP; res ← frontier; *res ← ns; frontier ← res + one;
  frontier ← frontier + ns; si ← zero; ⟪genLoop Ca Ce⟫ ]

/-- The instruction bound of one generator. -/
def genTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s m : ℕ) : ℕ :=
  m * (pointTime Ca Ce N cs s m + 2) + 2 + PermFnW.time m + 25

/-- **The instruction bound**, for `ns` generators, `m` points, a context of size `cs` and points
of size `s`. -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns m cs s : ℕ) : ℕ :=
  ns * (genTime Ca Ce N cs s m + 2) + 2 + 12

/-- **The cells used**: the header, per generator its table and its permutation (`3 m + 2`), and
the scratch of one action and one test. -/
def alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns m cs s : ℕ) : ℕ :=
  1 + ns + ns * (3 * m + 2) + Ca.time N s + Ce.time N cs (s + s)

/-- The registers changed by a generator (besides the frontier). -/
abbrev genRegs {M : ℕ} : List (Fin (48 + M)) :=
  [ad, t, ptJ, fnd, ans, jj, ptI, saveF, yv, ii, gp, tb, si]

set_option maxHeartbeats 4000000 in
/-- **The induced permutations on the word RAM.** With the generators `S` at `pS`
(`PermListAt`), the points `pts` at `pP` (`PtsAt`, all of size `s`) and the context `c` of the
test at `pc` below the frontier `f`, `N` in `nn`, `radix w` in `beta` and `w / 2` in `half`, the
program writes `S.map fun g => permOfFn (inducedFunA act (rel c) pts g)` (`PermListAt`; by
`map_inducedFunA_eq` this is `KL90.actImages (rel c) pts S` for `act g x = g • x`) at `f`, leaves
`f` in `res`, and ends with the frontier at `f + 1 + |S| (3 |pts| + 3)`, within `time` instructions.
Memory below `f` and the input registers are unchanged. -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (48 + ActOrbitW.bk Ca Ce)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N}
    {pts : List (X N)} {s : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hP : PtsAt R w x.mem (x.regs pP) pts f)
    (hc : RC.At w x.mem (x.regs pc) c f) (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (f + alloc Ca Ce N S.length pts.length (RC.size c) s)) :
    ∃ y, ExecWithin w (program Ca Ce) x y
        (time Ca Ce N S.length pts.length (RC.size c) s) ∧ y.regs res = f ∧
      PermListAt w y.mem f (S.map fun g => KL90.permOfFn (inducedFunA act (rel c) pts g))
        (y.regs frontier) ∧
      y.regs frontier = f + 1 + S.length + S.length * (3 * pts.length + 2) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pP = x.regs pP ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨nS, hnS⟩ : ∃ n, S.length = n := ⟨_, rfl⟩
  rw [hnS] at hfit
  set Ta := Ca.time N s with hTa
  set Te := Ce.time N (RC.size c) (s + s) with hTe
  have hSq : x.regs pS + 1 + nS ≤ f := hnS ▸ hS.1
  have hSl : x.mem (x.regs pS) = nS := hS.2.1.trans hnS
  have hPq : x.regs pP + 1 + pts.length ≤ f := hP.1
  have hPl : x.mem (x.regs pP) = pts.length := hP.2.1
  have hAl : alloc Ca Ce N nS pts.length (RC.size c) s = 1 + nS + nS * (3 * pts.length + 2) + Ta + Te := rfl
  have f0 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + nS) := hfit.of_le (by omega)
  unfold program
  wram_exec [hSl, hPl, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem f nS := by subst hx₁; rfl
  have x₁r : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j ≠ zero → j ≠ one → j ≠ ActImagesW.ns → j ≠ mm →
      j ≠ res → j ≠ frontier → j ≠ si → x₁.regs j = x.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆ h₇
    subst hx₁
    simp only [Data.set, Data.write_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃, Function.update_of_ne h₄, Function.update_of_ne h₅,
      Function.update_of_ne h₆, Function.update_of_ne h₇]
  let G : ℕ → Data (48 + ActOrbitW.bk Ca Ce) → Prop := fun k z =>
    z.regs frontier = f + 1 + nS + k * (3 * pts.length + 2) ∧ z.mem f = nS ∧
      (∀ k' < k, ∀ hk : k' < nS, f + 1 + nS ≤ z.mem (f + 1 + k') ∧
        PermAt w z.mem (z.mem (f + 1 + k')) (KL90.permOfFn (inducedFunA act (rel c) pts S[k']))
          (z.regs frontier)) ∧
      (∀ a < f, z.mem a = x.mem a) ∧
      ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ genRegs → j ≠ frontier →
        z.regs j = x₁.regs j
  have hstep : ∀ z, G (z.regs si) z → z.regs si < nS →
      ∃ z', ExecWithin w (genBody Ca Ce) z z' (genTime Ca Ce N (RC.size c) s pts.length) ∧
        G (z.regs si + 1) z' ∧ z'.regs si = z.regs si + 1 := by
    intro z ⟨hzF, hzh, hzp, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs si = k := ⟨_, rfl⟩
    rw [hk] at hzF hzp hlt ⊢
    set TB := f + 1 + nS + k * (3 * pts.length + 2) with hTB
    have hkm : k * (3 * pts.length + 2) + (3 * pts.length + 2) ≤ nS * (3 * pts.length + 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    have hr : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ genRegs → j ≠ frontier →
        z.regs j = x₁.regs j := hzr
    have r_pS : z.regs pS = x.regs pS := (hr pS (by simp) (by simp) (by simp)).trans
      (x₁r pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    have r_one : z.regs one = 1 := (hr one (by simp) (by simp) (by simp)).trans
      (by subst hx₁; wram_simp)
    have r_res : z.regs res = f := (hr res (by simp) (by simp) (by simp)).trans
      (by subst hx₁; wram_simp [hf])
    have r_mm : z.regs mm = pts.length := (hr mm (by simp) (by simp) (by simp)).trans
      (by subst hx₁; wram_simp [hPl])
    have hreadG : z.mem (x.regs pS + 1 + k) = x.mem (x.regs pS + 1 + k) := hzm _ (by omega)
    have f3 : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
    have f4 : Fits w (x.regs pS + 1 + k) := hfit.of_le (by omega)
    have f5 : Fits w (TB + 1) := hfit.of_le (by rw [hAl]; omega)
    have f6 : Fits w (TB + 1 + pts.length) := hfit.of_le (by rw [hAl]; omega)
    unfold genBody
    wram_exec [r_pS, r_one, hk, hreadG, hzF, r_mm]
    refine WP.name fun z₂ hz₂ => ?_
    have em₂ : z₂.mem = Function.update z.mem TB pts.length := by subst hz₂; rfl
    have hσ : PermAt w z₂.mem (z₂.regs gp) S[k] TB := by
      have e : z₂.regs gp = x.mem (x.regs pS + 1 + k) := by subst hz₂; wram_simp
      rw [e, em₂]
      refine ((hS.2.2 k (by omega)).mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), hzm a ha]
    have hmT : ∀ a < f, z₂.mem a = x.mem a := fun a ha => by
      rw [em₂, Function.update_of_ne (by omega), hzm a ha]
    obtain ⟨z₃, hz₃, hz₃d, hz₃m, hz₃r⟩ := point_exec Ca Ce hw (c := c) (pts := pts) (σ := S[k])
      (s := s) (TB := TB) z₂
      (by subst hz₂; wram_simp) (by subst hz₂; wram_simp) hσ
      (by
        have e : z₂.regs pc = x.regs pc := by
          subst hz₂; wram_simp
          exact (hr pc (by simp) (by simp) (by simp)).trans
            (x₁r pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        rw [e]; exact RC.mono (RC.mono_mem hc hmT) (by omega))
      (by
        have e : z₂.regs pP = x.regs pP := by
          subst hz₂; wram_simp
          exact (hr pP (by simp) (by simp) (by simp)).trans
            (x₁r pP (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        rw [e]; exact (hP.mono_mem hmT).mono (by omega))
      (by subst hz₂; wram_simp [r_mm])
      (by subst hz₂; wram_simp
          exact (hr nn (by simp) (by simp) (by simp)).trans ((x₁r nn (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp)).trans hn))
      (by subst hz₂; wram_simp
          exact (hr beta (by simp) (by simp) (by simp)).trans ((x₁r beta (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta))
      (by subst hz₂; wram_simp
          exact (hr half (by simp) (by simp) (by simp)).trans ((x₁r half (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf))
      (by subst hz₂; wram_simp [r_one])
      (by subst hz₂; wram_simp
          exact (hr zero (by simp) (by simp) (by simp)).trans (by subst hx₁; wram_simp))
      (by subst hz₂; wram_simp
          exact (hr zero (by simp) (by simp) (by simp)).trans (by subst hx₁; wram_simp))
      hsz (hfit.of_le (by rw [hAl]; omega))
    refine WP.of_execWithin hz₃ ?_
    have z₃tb : z₃.regs tb = TB := by
      rw [hz₃r tb (by simp) (by simp)]; subst hz₂; wram_simp
    have z₃fr : z₃.regs frontier = TB + 1 + pts.length := by
      rw [hz₃r frontier (by simp) (by simp)]; subst hz₂; wram_simp
    have z₃tab : z₃.regs tb + 1 + pts.length ≤ TB + 1 + pts.length ∧ z₃.mem (z₃.regs tb) = pts.length ∧
        ∀ i : Fin pts.length, z₃.mem (z₃.regs tb + 1 + i) = (inducedFunA act (rel c) pts S[k] i : ℕ) := by
      rw [z₃tb]
      refine ⟨le_rfl, by rw [hz₃m TB (by omega), em₂, Function.update_self], fun i => ?_⟩
      rw [hz₃d i i.2, tableVal, dite_eq_left_of_eq_true (eq_true i.2)]
    wram_exec [z₃tb, z₃fr]
    refine WP.name fun z₄ hz₄ => ?_
    obtain ⟨z₅, hz₅, hres₅, hperm₅, hfr₅, hmem₅, -, hframe₅⟩ :=
      PermFnW.exec_rename fbank fbank_injective z₄ (m := pts.length) (f := TB + 1 + pts.length)
        (g := inducedFunA act (rel c) pts S[k])
        (by show z₄.regs fFr = TB + 1 + pts.length; subst hz₄; wram_simp [z₃fr])
        (by
          have e : z₄.regs (fbank PermFnW.pg) = z₃.regs tb := by
            show z₄.regs fPg = _; subst hz₄; wram_simp [z₃tb]
          have em₄ : z₄.mem = z₃.mem := by subst hz₄; rfl
          rw [e, em₄]; exact z₃tab)
        (hfit.of_le (by unfold PermFnW.alloc; rw [hAl]; omega))
    refine WP.of_execWithin hz₅ ?_
    have em₄ : z₄.mem = z₃.mem := by subst hz₄; rfl
    have k₄ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → z₅.regs j = z₃.regs j := by
      intro j hj
      rw [hframe₅ j fun l => fbank_ne l j (Or.inl hj)]
      subst hz₄
      have n₁ : j ≠ fPg := fun e => by subst e; simp at hj
      have n₂ : j ≠ fFr := fun e => by subst e; simp at hj
      simp only [Data.set, Function.update_of_ne n₁, Function.update_of_ne n₂]
    have k₃ : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ ptRegs → j ≠ gp → j ≠ tb →
        j ≠ frontier → j ≠ ii → z₃.regs j = z.regs j := by
      intro j hj hn h₁ h₂ h₃ h₄
      rw [hz₃r j hj hn]
      subst hz₂
      simp only [Data.set, Data.write_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
        Function.update_of_ne h₃, Function.update_of_ne h₄]
    have z₅res : z₅.regs res = f := by
      rw [k₄ res (by simp), k₃ res (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r_res]
    have z₅si : z₅.regs si = k := by
      rw [k₄ si (by simp), k₃ si (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hk]
    have z₅one : z₅.regs one = 1 := by
      rw [k₄ one (by simp), k₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r_one]
    have hres₅' : z₅.regs fRes = TB + 1 + pts.length := hres₅
    obtain ⟨F₅, hF₅⟩ : ∃ F₅, z₅.regs fFr = F₅ := ⟨_, rfl⟩
    have hfr₅' : F₅ = TB + 1 + pts.length + PermFnW.alloc pts.length := by rw [← hF₅]; exact hfr₅
    have hperm₅' : PermAt w z₅.mem (TB + 1 + pts.length)
        (KL90.permOfFn (inducedFunA act (rel c) pts S[k])) F₅ := by rw [← hF₅]; exact hperm₅
    have hmz : ∀ a < TB, z₅.mem a = z.mem a := fun a ha => by
      rw [hmem₅ a (by omega), em₄, hz₃m a (by omega), em₂, Function.update_of_ne (by omega)]
    have f7 : Fits w (f + 1 + k) := hfit.of_le (by rw [hAl]; omega)
    have f8 : Fits w (k + 1) := hfit.of_le (by rw [hAl]; omega)
    wram_exec [hres₅', hF₅, z₅res, z₅si, z₅one]
    have hmem6 : ∀ a, a < TB → a ≠ f + 1 + k →
        (Function.update z₅.mem (f + 1 + k) (TB + 1 + pts.length)) a = z.mem a := fun a ha hne => by
      rw [Function.update_of_ne hne, hmz a ha]
    refine ⟨by unfold genTime; omega, ?_, by wram_simp⟩
    dsimp only [G]
    refine ⟨?_, ?_, fun k' hk' hkS => ?_, fun a ha => ?_, fun j hj hn hfr => ?_⟩
    · wram_simp
      rw [hfr₅']
      unfold PermFnW.alloc
      have hv : (k + 1) * (3 * pts.length + 2) = k * (3 * pts.length + 2) + (3 * pts.length + 2) :=
        by ring
      omega
    · show Function.update z₅.mem (f + 1 + k) (TB + 1 + pts.length) f = nS
      rw [hmem6 f (by omega) (by omega), hzh]
    · show f + 1 + nS ≤ Function.update z₅.mem (f + 1 + k) (TB + 1 + pts.length) (f + 1 + k') ∧
        PermAt w (Function.update z₅.mem (f + 1 + k) (TB + 1 + pts.length))
          (Function.update z₅.mem (f + 1 + k) (TB + 1 + pts.length) (f + 1 + k'))
          (KL90.permOfFn (inducedFunA act (rel c) pts S[k'])) F₅
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · obtain ⟨hlo, hpa⟩ := hzp k' hk' hkS
        rw [hmem6 (f + 1 + k') (by omega) (by omega)]
        refine ⟨hlo, ?_⟩
        have hpq := hpa.1
        refine (hpa.frame fun a h₁ h₂ => ?_).mono ?_
        · exact hmem6 a (by rw [hzF] at hpq; omega) (by omega)
        · rw [hfr₅', hzF]
          unfold PermFnW.alloc
          omega
      · rw [Function.update_self]
        refine ⟨by omega, ?_⟩
        refine (hperm₅'.frame fun a h₁ h₂ => ?_)
        rw [Function.update_of_ne (by omega)]
    · show Function.update z₅.mem (f + 1 + k) (TB + 1 + pts.length) a = x.mem a
      rw [hmem6 a (by omega) (by omega), hzm a ha]
    · have hn' := hn
      simp only [genRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨h₁, h₂, -, -, -, -, -, -, -, h₁₀, h₁₁, h₁₂, h₁₃⟩ := hn'
      simp only [Data.set, Data.write_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
        Function.update_of_ne h₁₃, Function.update_of_ne hfr]
      rw [k₄ j hj, k₃ j hj (by simp_all [ptRegs]) h₁₁ h₁₂ hfr h₁₀]
      exact hr j hj hn hfr
  have hG0 : G (x₁.regs si) x₁ := by
    have hsi : x₁.regs si = 0 := by subst hx₁; wram_simp
    rw [hsi]
    refine ⟨by subst hx₁; wram_simp [hf]; simp, by rw [em₁, Function.update_self],
      fun k' hk' => absurd hk' (Nat.not_lt_zero _), fun a ha => ?_, fun j _ _ _ => rfl⟩
    rw [em₁, Function.update_of_ne (by omega)]
  obtain ⟨z, hz, ⟨hzF, hzh, hzp, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := si) (limit := ActImagesW.ns) (body := genBody Ca Ce)
      (N := nS) (T := genTime Ca Ce N (RC.size c) s pts.length) G
      (fun z hz => (hz.2.2.2.2 ActImagesW.ns (by simp) (by simp) (by simp)).trans
        (by subst hx₁; wram_simp [hSl]))
      hstep (by subst hx₁; wram_simp; omega) hG0
  have hsi0 : x₁.regs si = 0 := by subst hx₁; wram_simp
  rw [hsi0, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hxr : ∀ j : Fin (48 + ActOrbitW.bk Ca Ce), j.val < 32 → j ∉ genRegs → j ≠ frontier →
      j ≠ zero → j ≠ one → j ≠ ActImagesW.ns → j ≠ mm → j ≠ res → z.regs j = x.regs j :=
    fun j hj hn hfr h₁ h₂ h₃ h₄ h₅ =>
      (hzr j hj hn hfr).trans (x₁r j h₁ h₂ h₃ h₄ h₅ hfr (fun e => hn (by simp [e])))
  have zres : z.regs res = f := (hzr res (by simp) (by simp) (by simp)).trans
    (by subst hx₁; wram_simp [hf])
  refine ⟨by unfold time; rw [hnS]; omega, zres, ⟨?_, ?_, fun k' hk' => ?_⟩, ?_, hzm, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [List.length_map]; rw [hzF, hnS]; omega
  · simp only [List.length_map]; rw [hzh, hnS]
  · simp only [List.length_map] at hk'
    rw [List.getElem_map]
    exact (hzp k' (by omega) (by omega)).2
  · rw [hzF, hnS]
  · exact hxr pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact hxr pP (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact hxr pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact (hxr nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hn
  · exact (hxr beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hbeta
  · exact (hxr half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hhalf

/-- `ActImagesW.exec` on injectively renamed registers; the registers outside the image keep their
contents. -/
theorem exec_rename (Ca : ActCode R act) (Ce : EqvCode R RC rel) {r' w : ℕ}
    (g : Fin (48 + ActOrbitW.bk Ca Ce) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {pts : List (X N)} {s : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hP : PtsAt R w x.mem (x.regs (g pP)) pts f)
    (hc : RC.At w x.mem (x.regs (g pc)) c f) (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (f + alloc Ca Ce N S.length pts.length (RC.size c) s)) :
    ∃ y, ExecWithin w ((program Ca Ce).rename g) x y
        (time Ca Ce N S.length pts.length (RC.size c) s) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (S.map fun σ => KL90.permOfFn (inducedFunA act (rel c) pts σ))
        (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + S.length + S.length * (3 * pts.length + 2) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g pP) = x.regs (g pP) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec Ca Ce hw (x.comap g) hf hn hbeta hhalf hS hP hc hsz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- `time` is monotone in the numbers of generators and points. -/
theorem time_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s : ℕ) {ns ns' m m' : ℕ}
    (hns : ns ≤ ns') (hm : m ≤ m') :
    time Ca Ce N ns m cs s ≤ time Ca Ce N ns' m' cs s := by
  unfold time genTime pointTime PermFnW.time
  gcongr

/-- `alloc` is monotone in the numbers of generators and points. -/
theorem alloc_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s : ℕ) {ns ns' m m' : ℕ}
    (hns : ns ≤ ns') (hm : m ≤ m') :
    alloc Ca Ce N ns m cs s ≤ alloc Ca Ce N ns' m' cs s := by
  unfold alloc
  gcongr

end ActImagesW

end ShortestVectorLIP.WordRAM.KL90W
