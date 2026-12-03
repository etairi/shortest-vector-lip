import ShortestVectorLIP.WordRAM.KL90.PNSWRest
import ShortestVectorLIP.WordRAM.KL90.PNSWFinset
import ShortestVectorLIP.WordRAM.KL90.PNSWFirstOut

/-!
# [KL90] stage W4 on the word RAM: Step 6 of a round of Luks's simplicity test

Step 6 of a round (`Algorithm/KL90/PNSRound.lean`, `step6`, Luk87, p. 95: "`x :=` any point; for all
`y ≠ x`: `Z_y :=` the `G`-orbit of `{x, y}`; TEST_ACTION(`Z_y`)"), at `x = 0` (`step6F`,
`Algorithm`-level wrapper of `PNSWRest.lean`), for a TEST_ACTION code `A` on sets of points
(`TestActCode O finsetRep unitCtxRep (fun _ => eqRel)`). No result of the paper is proved here.

## The program (`PnsStep6W.code A`, `32 + A.r` registers)

Registers `pT 0, nn 1, thr 2, beta 3, half 4, frontier 5, tag 6, deg 7, res 8, one 9, zero 10,
two 11, idx 12, done 13, pv 14, ad 15, kk 16`, the code `A` in a bank at `32`. For `k < 2` the
outcome is `pass`. Otherwise the characteristic vector of `{0}` is written once at the frontier
(`fillLoop`); for `y = idx`, `cand` sets the cell `y` (the vector is `{0, y}`), calls `A`
(`TestCallW`, fuel `k²`) and on `pass` clears the cell again. The loop over `y < k` is
`FoLoopW.loop` (the first decisive outcome).

## Main results

* `PnsStep6W.exec`: the program computes `step6F O thr T` (`TestOutAt`) within `time A k |T|`.
* `PnsStep6W.stepCode A : StepCodeW O (@step6F O)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW
open scoped Pointwise

/-! ### Level F -/

section LevelF

variable {O : MembershipOracle} {k : ℕ}

theorem step6F_of_two_le {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : 2 ≤ k) :
    step6F O thr T = firstOut (step6Cand O thr T ⟨0, by omega⟩) (List.finRange k) := by
  simp only [step6F, dite_eq_left h]
  rfl

theorem step6F_of_lt {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : ¬2 ≤ k) :
    step6F O thr T = .pass := by
  simp only [step6F, dite_eq_right h]

theorem step6Cand_self {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (x : Fin k) :
    step6Cand O thr T x x = .pass := by
  simp [step6Cand]

theorem step6Cand_of_ne {thr : ℕ} {T : List (Equiv.Perm (Fin k))} {x y : Fin k} (h : y ≠ x) :
    step6Cand O thr T x y = testAction O thr eqRel T ({x, y} : Finset (Fin k)) (k * k) := by
  simp [step6Cand, h]

end LevelF

/-- The TEST_ACTION codes on sets of points. -/
abbrev SetTestCode (O : MembershipOracle) : Type :=
  TestActCode O finsetRep unitCtxRep (fun _ => KL90.eqRel)

namespace PnsStep6W

variable {O : MembershipOracle}

/-! ### Registers -/

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `k` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the threshold (kept). -/
abbrev thr : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the tag. -/
abbrev tag : Fin (32 + M) := ⟨6, by omega⟩
/-- Output: the degree of a smaller action. -/
abbrev deg : Fin (32 + M) := ⟨7, by omega⟩
/-- Output: the list. -/
abbrev res : Fin (32 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨11, by omega⟩
/-- The index `y`. -/
abbrev idx : Fin (32 + M) := ⟨12, by omega⟩
/-- `1` after a decisive outcome. -/
abbrev done : Fin (32 + M) := ⟨13, by omega⟩
/-- The characteristic vector. -/
abbrev pv : Fin (32 + M) := ⟨14, by omega⟩
/-- Address scratch. -/
abbrev ad : Fin (32 + M) := ⟨15, by omega⟩
/-- The fuel `k²`. -/
abbrev kk : Fin (32 + M) := ⟨16, by omega⟩

end Regs

/-- The bank at `32`. -/
def aB {M : ℕ} (j : Fin M) : Fin (32 + M) := ⟨32 + j.val, by have := j.2; omega⟩

theorem aB_injective {M : ℕ} : (aB (M := M)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [aB] at this; exact Fin.ext (by omega)

theorem aB_ne {M : ℕ} (j : Fin M) (i : Fin (32 + M)) (hi : i.val < 32) : aB j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [aB] at this; omega

/-! ### The program -/

section Prog

section BRegs

variable {A : SetTestCode O}

/-- Bank register `A.tag`. -/
abbrev aTag : Fin (32 + A.r) := aB A.tag
/-- Bank register `A.deg`. -/
abbrev aDeg : Fin (32 + A.r) := aB A.deg
/-- Bank register `A.res`. -/
abbrev aRes : Fin (32 + A.r) := aB A.res
/-- Bank register `A.frontier`. -/
abbrev aFr : Fin (32 + A.r) := aB A.frontier

end BRegs

variable (A : SetTestCode O)

/-- One zero cell of the vector. -/
def fillBody {M : ℕ} : Code .standard (32 + M) := ram[
  ad ← pv + one; ad ← ad + idx; *ad ← zero; idx ← idx + one ]

/-- The `k` zero cells. -/
def fillLoop {M : ℕ} : Code .standard (32 + M) := .loop (.lt idx nn) fillBody

/-- **One point `y = idx`**: `pass` for `y = 0`; otherwise the set `{0, y}` (the cell `y`
set), TEST_ACTION, and on `pass` the cell cleared. -/
def cand : Code .standard (32 + A.r) := ram[
  if idx = zero then [ tag ← zero ] else [
    ad ← pv + one; ad ← ad + idx; *ad ← one;
    ⟪TestCallW.code A aB pT pv pv nn thr kk beta half frontier⟫;
    tag ← aTag; deg ← aDeg; res ← aRes; frontier ← aFr;
    if tag = zero then [ *ad ← zero ] else [ ad ← ad ] ] ]

/-- **Step 6** (`step6F O thr T`). -/
def code : Code .standard (32 + A.r) := ram[
  one ← #1; zero ← #0; two ← #2; tag ← zero;
  if nn < two then [ tag ← zero ] else [
    pv ← frontier; *pv ← nn; idx ← #0; ⟪fillLoop⟫; ad ← pv + one; *ad ← one;
    frontier ← ad + nn; kk ← nn * nn; idx ← #0; done ← #0;
    ⟪FoLoopW.loop (cand A) idx nn done tag zero one⟫ ] ]

/-- The instruction bound of one point. -/
def candTime (k s : ℕ) : ℕ := A.time k s 0 0 (k * k) + 21

/-- **The instruction bound** of Step 6 (degree `k`, `s` generators). -/
def time (k s : ℕ) : ℕ := k * (candTime A k s + 8) + 6 * k + k * k + 40

theorem candTime_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    candTime A k s ≤ candTime A k' s' := by
  unfold candTime
  have := A.time_mono hk hs (le_refl 0) (le_refl 0) (Nat.mul_le_mul hk hk)
  omega

theorem time_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') : time A k s ≤ time A k' s' := by
  unfold time
  have h1 := candTime_mono A hk hs
  have h2 : k * (candTime A k s + 8) ≤ k' * (candTime A k' s' + 8) :=
    Nat.mul_le_mul hk (by omega)
  have h3 : k * k ≤ k' * k' := Nat.mul_le_mul hk hk
  omega

end Prog

/-! ### The invariants -/

/-- The invariant of the loop: the inputs, the vector pointer `V`, the fuel `k²` and memory below
the initial frontier. -/
def Q6 {M : ℕ} (w k h PT V : ℕ) (m₀ : ℕ → ℕ) (y : Data (32 + M)) : Prop :=
  y.regs pT = PT ∧ y.regs nn = k ∧ y.regs thr = h ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs pv = V ∧ y.regs kk = k * k ∧ ∀ a < V, y.mem a = m₀ a

/-- The vector `{0}` at `V`. -/
def Rd6 {M : ℕ} (V k : ℕ) (y : Data (32 + M)) : Prop :=
  y.mem V = k ∧ ∀ i < k, y.mem (V + 1 + i) = if i = 0 then 1 else 0

theorem q6_frame {M w k h PT V : ℕ} {m₀ : ℕ → ℕ} (y z : Data (32 + M))
    (hy : Q6 w k h PT V m₀ y) (hm : z.mem = y.mem)
    (hr : ∀ q, q ≠ idx → q ≠ done → z.regs q = y.regs q) : Q6 w k h PT V m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy
  refine ⟨(hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h1,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h2,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h3,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h4,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h5,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h6,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h7, fun a ha => ?_⟩
  rw [hm]; exact h8 a ha

theorem rd6_frame {M V k : ℕ} (y z : Data (32 + M)) (hy : Rd6 V k y) (hm : z.mem = y.mem) :
    Rd6 V k z := by
  rw [Rd6, hm]; exact hy

/-! ### One point -/

section Cand

variable (A : SetTestCode O)

set_option maxHeartbeats 8000000 in
/-- **One point.** -/
theorem cand_exec {w : ℕ} (hw : 2 ≤ w) {k h PT V : ℕ} {T : List (Equiv.Perm (Fin k))}
    {m₀ : ℕ → ℕ} (hT : PermListAt w m₀ PT T V) {j : ℕ} (hj : j < k) (hk0 : 0 < k)
    (y : Data (32 + A.r)) (hQ : Q6 w k h PT V m₀ y) (hRd : Rd6 V k y) (hidx : y.regs idx = j)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1) (hdone : y.regs done = 0)
    (hlo : V + 1 + k ≤ y.regs frontier)
    (hfit : Fits w (y.regs frontier + candTime A k T.length)) :
    ∃ z, ExecWithin w (cand A) y z (candTime A k T.length) ∧ Q6 w k h PT V m₀ z ∧
      TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
        (step6Cand O h T ⟨0, hk0⟩ ⟨j, hj⟩) (z.regs frontier) ∧
      (step6Cand O h T ⟨0, hk0⟩ ⟨j, hj⟩ = .pass → Rd6 V k z) ∧
      y.regs frontier ≤ z.regs frontier ∧ z.regs frontier ≤ y.regs frontier + candTime A k T.length ∧
      z.regs idx = j ∧ z.regs nn = k ∧ z.regs done = 0 ∧ z.regs zero = 0 ∧ z.regs one = 1 := by
  obtain ⟨hPT, hnn, hthr, hbeta, hhalf, hpv, hkk, hmem⟩ := hQ
  obtain ⟨hV, hcells⟩ := hRd
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hfit ⊢
  have hct : candTime A k T.length = A.time k T.length 0 0 (k * k) + 21 := rfl
  rw [hct]
  by_cases hj0 : j = 0
  · subst hj0
    unfold cand
    refine WP.exists_execWithin ?_
    wram_exec [hidx, hzero]
    refine ⟨⟨by wram_simp [hPT], by wram_simp [hnn], by wram_simp [hthr], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hpv], by wram_simp [hkk],
      fun a ha => by wram_simp; exact hmem a ha⟩, ?_,
      fun _ => ⟨by wram_simp [hV], fun i hi => by wram_simp; exact hcells i hi⟩,
      by wram_simp [hF]; omega, by wram_simp [hF]; omega, by wram_simp [hidx], by wram_simp [hnn],
      by wram_simp [hdone], by wram_simp [hzero], by wram_simp [hone]⟩
    rw [show (⟨0, hj⟩ : Fin k) = ⟨0, hk0⟩ from rfl, step6Cand_self]
    wram_simp
    rfl
  · have hVj : V + 1 + j < F := by omega
    have f1 : Fits w (V + 1) := hfit.of_le (by omega)
    have f2 : Fits w (V + 1 + j) := hfit.of_le (by omega)
    have hne0 : (⟨j, hj⟩ : Fin k) ≠ ⟨0, hk0⟩ := fun e => hj0 (congrArg Fin.val e)
    -- the set `{0, j}`
    have hsrc : ∀ q : Fin A.r, aB q ≠ (pT : Fin (32 + A.r)) ∧ aB q ≠ pv ∧ aB q ≠ pv ∧
        aB q ≠ nn ∧ aB q ≠ thr ∧ aB q ≠ kk ∧ aB q ≠ beta ∧ aB q ≠ half ∧ aB q ≠ frontier :=
      fun q => ⟨aB_ne q _ (by simp), aB_ne q _ (by simp), aB_ne q _ (by simp),
        aB_ne q _ (by simp), aB_ne q _ (by simp), aB_ne q _ (by simp), aB_ne q _ (by simp),
        aB_ne q _ (by simp), aB_ne q _ (by simp)⟩
    unfold cand
    refine WP.exists_execWithin ?_
    wram_exec [hidx, hzero, hj0, hpv, hone]
    refine WP.name fun y₁ hy₁ => ?_
    have k₁ : ∀ q : Fin (32 + A.r), q ≠ ad → y₁.regs q = y.regs q := by
      intro q hq; subst hy₁; wram_simp
    have hy₁ad : y₁.regs ad = V + 1 + j := by subst hy₁; wram_simp [hpv, hone, hidx]
    have m₁ : ∀ a, a ≠ V + 1 + j → y₁.mem a = y.mem a := by
      intro a ha; subst hy₁; wram_simp [hpv, hone, hidx]
    have m₁j : y₁.mem (V + 1 + j) = 1 := by subst hy₁; wram_simp [hpv, hone, hidx]
    have hS₁ : finsetRep.At w y₁.mem V ({⟨0, hk0⟩, ⟨j, hj⟩} : Finset (Fin k)) F := by
      refine ⟨hlo, by rw [m₁ V (by omega)]; exact hV, fun i => ?_⟩
      by_cases hij : (i : ℕ) = j
      · have : i = ⟨j, hj⟩ := Fin.ext hij
        subst this
        rw [m₁j]; simp
      · rw [m₁ _ (by omega), hcells i i.2]
        by_cases hi0 : (i : ℕ) = 0
        · have : i = ⟨0, hk0⟩ := Fin.ext hi0
          subst this
          simp
        · have h1 : i ∉ ({⟨0, hk0⟩, ⟨j, hj⟩} : Finset (Fin k)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => hi0 (congrArg Fin.val e), fun e => hij (congrArg Fin.val e)⟩
          rw [ite_eq_right hi0, ite_eq_right h1]
    have hAt : A.time k T.length (unitCtxRep.size (N := k) ())
        (finsetRep.size ({⟨0, hk0⟩, ⟨j, hj⟩} : Finset (Fin k))) (k * k) =
        A.time k T.length 0 0 (k * k) := rfl
    obtain ⟨y₂, hy₂, hto, -, hlo₂, hhi₂, hmem₂, hframe₂⟩ :=
      TestCallW.exec A aB_injective hsrc hw y₁ (N := k) (f := F) (h := h) (u := k * k)
        (S := T) (c := ()) (x₀ := ({⟨0, hk0⟩, ⟨j, hj⟩} : Finset (Fin k)))
        (by rw [k₁ _ (by simp [Fin.ext_iff])]; exact hbeta)
        (by rw [k₁ _ (by simp [Fin.ext_iff])]; exact hhalf)
        (by rw [k₁ _ (by simp [Fin.ext_iff])]; exact hF)
        (by rw [k₁ _ (by simp [Fin.ext_iff])]; exact hnn)
        (by rw [k₁ _ (by simp [Fin.ext_iff])]; exact hthr)
        (by rw [k₁ _ (by simp [Fin.ext_iff])]; exact hkk)
        (by
          rw [k₁ _ (by simp [Fin.ext_iff]), hPT]
          exact (hT.mono_mem fun a ha => by rw [m₁ a (by omega), hmem a ha]).mono (by omega))
        trivial
        (by rw [k₁ _ (by simp [Fin.ext_iff]), hpv]; exact hS₁)
        (hfit.of_le (by rw [hAt, hct]; omega))
    refine WP.of_execWithin hy₂ ?_
    rw [hAt] at hhi₂
    have r₂ : ∀ q : Fin (32 + A.r), q.val < 32 → y₂.regs q = y₁.regs q := fun q hq =>
      hframe₂ q fun j' => aB_ne j' q hq
    obtain ⟨TG, hTG⟩ : ∃ v, y₂.regs (aTag (A := A)) = v := ⟨_, rfl⟩
    obtain ⟨DG, hDG⟩ : ∃ v, y₂.regs (aDeg (A := A)) = v := ⟨_, rfl⟩
    obtain ⟨PN, hPN⟩ : ∃ v, y₂.regs (aRes (A := A)) = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (aFr (A := A)) = v := ⟨_, rfl⟩
    have hto' : TestOutAt w y₂.mem TG DG PN
        (testAction O h (KL90.eqRel (X := Finset (Fin k))) T
          ({⟨0, hk0⟩, ⟨j, hj⟩} : Finset (Fin k)) (k * k)) F₂ := by
      rw [← hTG, ← hDG, ← hPN, ← hF₂]; exact hto
    have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F + A.time k T.length 0 0 (k * k) := by rw [← hF₂]; exact hhi₂
    have y₂zero : y₂.regs zero = 0 := by rw [r₂ _ (by simp), k₁ _ (by simp [Fin.ext_iff]), hzero]
    have y₂one : y₂.regs one = 1 := by rw [r₂ _ (by simp), k₁ _ (by simp [Fin.ext_iff]), hone]
    have y₂ad : y₂.regs ad = V + 1 + j := by rw [r₂ _ (by simp), hy₁ad]
    have y₂k : ∀ q : Fin (32 + A.r), q.val < 32 → q ≠ ad → y₂.regs q = y.regs q :=
      fun q hq e => by rw [r₂ q hq, k₁ q e]
    have hQ₂ : ∀ z : Data (32 + A.r), (∀ a < F₂, z.mem a = y₂.mem a ∨ a = V + 1 + j) →
        (∀ q : Fin (32 + A.r), q.val < 32 → q ≠ tag → q ≠ deg → q ≠ res → q ≠ frontier →
          q ≠ ad → z.regs q = y.regs q) → Q6 w k h PT V m₀ z := by
      intro z hzm hzr
      refine ⟨(hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hPT,
        (hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hnn,
        (hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hthr,
        (hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hbeta,
        (hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hhalf,
        (hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hpv,
        (hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hkk,
        fun a ha => ?_⟩
      rcases hzm a (by omega) with e | e
      · rw [e, hmem₂ a (by omega), m₁ a (by omega), hmem a ha]
      · omega
    cases ht : testAction O h (KL90.eqRel (X := Finset (Fin k))) T
        ({⟨0, hk0⟩, ⟨j, hj⟩} : Finset (Fin k)) (k * k) with
    | pass =>
      rw [ht] at hto'
      have hTG0 : TG = 0 := hto'
      have f3 : Fits w (V + 1 + j) := f2
      wram_exec [hTG, hDG, hPN, hF₂, hTG0, y₂zero, y₂ad]
      refine ⟨?_, ?_, fun _ => ?_, by wram_simp; omega, by wram_simp; omega,
        by wram_simp [y₂k idx (by simp) (by simp [Fin.ext_iff]), hidx],
        by wram_simp [y₂k nn (by simp) (by simp [Fin.ext_iff]), hnn],
        by wram_simp [y₂k done (by simp) (by simp [Fin.ext_iff]), hdone], by wram_simp [y₂zero],
        by wram_simp [y₂one]⟩
      · refine hQ₂ _ (fun a ha => ?_) (fun q hq e1 e2 e3 e4 e5 => ?_)
        · by_cases e : a = V + 1 + j
          · exact Or.inr e
          · left; wram_simp [e]
        · wram_simp; exact y₂k q hq e5
      · rw [step6Cand_of_ne hne0, ht]
        wram_simp
        rfl
      · refine ⟨?_, fun i hi => ?_⟩
        · have e : V ≠ V + 1 + j := by omega
          wram_simp [e]
          rw [hmem₂ V (by omega), m₁ V (by omega), hV]
        · by_cases hij : i = j
          · subst hij
            wram_simp
            rw [ite_eq_right hj0]
          · have e : V + 1 + i ≠ V + 1 + j := by omega
            wram_simp [e]
            rw [hmem₂ _ (by omega), m₁ _ e, hcells i hi]
    | normal N =>
      rw [ht] at hto'
      obtain ⟨hTG1, hN⟩ := hto'
      wram_exec [hTG, hDG, hPN, hF₂, hTG1, y₂zero, y₂ad]
      refine ⟨?_, ?_, fun h' => ?_, by wram_simp; omega, by wram_simp; omega,
        by wram_simp [y₂k idx (by simp) (by simp [Fin.ext_iff]), hidx],
        by wram_simp [y₂k nn (by simp) (by simp [Fin.ext_iff]), hnn],
        by wram_simp [y₂k done (by simp) (by simp [Fin.ext_iff]), hdone], by wram_simp [y₂zero],
        by wram_simp [y₂one]⟩
      · refine hQ₂ _ (fun a ha => Or.inl (by wram_simp)) (fun q hq e1 e2 e3 e4 e5 => ?_)
        wram_simp; exact y₂k q hq e5
      · rw [step6Cand_of_ne hne0, ht]
        wram_simp
        exact ⟨rfl, hN⟩
      · rw [step6Cand_of_ne hne0, ht] at h'
        exact absurd h' (by simp)
    | smaller k' U =>
      rw [ht] at hto'
      obtain ⟨hTG2, hDGk, hU⟩ := hto'
      wram_exec [hTG, hDG, hPN, hF₂, hTG2, y₂zero, y₂ad]
      refine ⟨?_, ?_, fun h' => ?_, by wram_simp; omega, by wram_simp; omega,
        by wram_simp [y₂k idx (by simp) (by simp [Fin.ext_iff]), hidx],
        by wram_simp [y₂k nn (by simp) (by simp [Fin.ext_iff]), hnn],
        by wram_simp [y₂k done (by simp) (by simp [Fin.ext_iff]), hdone], by wram_simp [y₂zero],
        by wram_simp [y₂one]⟩
      · refine hQ₂ _ (fun a ha => Or.inl (by wram_simp)) (fun q hq e1 e2 e3 e4 e5 => ?_)
        wram_simp; exact y₂k q hq e5
      · rw [step6Cand_of_ne hne0, ht]
        wram_simp
        exact ⟨rfl, hDGk, hU⟩
      · rw [step6Cand_of_ne hne0, ht] at h'
        exact absurd h' (by simp)

end Cand

/-! ### The zero fill -/

section Fill

/-- The invariant of the zero fill from `x₁`: `j` zero cells at `V + 1`. -/
def FillInv {M : ℕ} (x₁ : Data (32 + M)) (V k : ℕ) (j : ℕ) (y : Data (32 + M)) : Prop :=
  y.regs nn = k ∧ y.regs pv = V ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
    (∀ q, q ≠ idx → q ≠ ad → y.regs q = x₁.regs q) ∧
    (∀ a, (a < V + 1 ∨ V + 1 + k ≤ a) → y.mem a = x₁.mem a) ∧ ∀ i < j, y.mem (V + 1 + i) = 0

theorem fill_step {M w V k : ℕ} (x₁ : Data (32 + M)) (hfit : Fits w (V + 1 + k))
    (y : Data (32 + M)) (hy : FillInv x₁ V k (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w fillBody y z 4 ∧ FillInv x₁ V k (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨hn, hpv, hz, h1, hr, hm, hc⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hc hlt ⊢
  have f1 : Fits w (V + 1) := hfit.of_le (by omega)
  have f2 : Fits w (V + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold fillBody
  wram_exec [hpv, h1, hj, hz]
  refine ⟨⟨by wram_simp [hn], by wram_simp [hpv], by wram_simp [hz], by wram_simp [h1],
    fun q e1 e2 => by wram_simp; exact hr q e1 e2, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
  · have : a ≠ V + 1 + j := by omega
    wram_simp; exact hm a ha
  · by_cases e : i = j
    · subst e; wram_simp
    · have : V + 1 + i ≠ V + 1 + j := by omega
      wram_simp; exact hc i (by omega)

end Fill

/-! ### Step 6 -/

section Main

variable (A : SetTestCode O)

set_option maxHeartbeats 16000000 in
/-- **Step 6 on the word RAM.** With generators `T` (`PermListAt`, degree `k` in `nn`) at `pT`
below the frontier `f`, the threshold `h` in `thr`, `radix w` and `w / 2` in `beta`, `half`, the
program computes `step6F O h T` (`TestOutAt`) within `time A k |T|` instructions, in the shape
of `StepCodeW.exec`. -/
theorem exec {w : ℕ} (x : Data (32 + A.r)) {k f h : ℕ} {T : List (Equiv.Perm (Fin k))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = k) (hthr : x.regs thr = h)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hfit : Fits w (f + time A k T.length)) :
    CitedRun w (code A) x frontier [pT, nn, thr, beta, half] f (time A k T.length) fun y =>
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (step6F O h T)
        (y.regs frontier) := by
  obtain ⟨PT, hPT⟩ : ∃ v, x.regs pT = v := ⟨_, rfl⟩
  rw [hPT] at hT
  have htime : time A k T.length =
      k * (candTime A k T.length + 8) + 6 * k + k * k + 40 := rfl
  rw [htime] at hfit ⊢
  have hdist : k * (candTime A k T.length + 8) = k * candTime A k T.length + 8 * k := by ring
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  by_cases hk : 2 ≤ k
  · have hk' : ¬k < 2 := by omega
    have hk0 : 0 < k := by omega
    wram_exec [hnn, hk', hf]
    refine WP.name fun y₁ hy₁ => ?_
    have y₁idx : y₁.regs idx = 0 := by subst hy₁; wram_simp
    have y₁mf : y₁.mem f = k := by subst hy₁; wram_simp [hf, hnn]
    have y₁m : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
      have : a ≠ f := by omega
      subst hy₁; wram_simp [hf]
    have y₁r : ∀ q : Fin (32 + A.r), q ≠ one → q ≠ zero → q ≠ two → q ≠ tag → q ≠ pv →
        q ≠ idx → y₁.regs q = x.regs q := fun q e1 e2 e3 e4 e5 e6 => by subst hy₁; wram_simp
    have y₁tag : y₁.regs tag = 0 := by subst hy₁; wram_simp
    have hFI : FillInv y₁ f k (y₁.regs idx) y₁ := by
      rw [y₁idx]
      exact ⟨by subst hy₁; wram_simp [hnn], by subst hy₁; wram_simp [hf], by subst hy₁; wram_simp,
        by subst hy₁; wram_simp, fun q _ _ => rfl, fun a _ => rfl,
        fun i hi => absurd hi (by omega)⟩
    obtain ⟨y₂, hy₂, ⟨hn₂, hpv₂, hz₂, h1₂, hr₂, hm₂, hc₂⟩, -⟩ :=
      ExecWithin.loop_count (index := idx) (limit := nn) (body := fillBody) (FillInv y₁ f k)
        (fun y hy => hy.1) (fill_step y₁ (hfit.of_le (by omega))) (by omega) hFI
    rw [y₁idx, Nat.sub_zero] at hy₂
    refine WP.of_execWithin hy₂ ?_
    have f3 : Fits w (f + 1 + k) := hfit.of_le (by omega)
    have f4 : Fits w (k * k) := hfit.of_le (by omega)
    wram_exec [hpv₂, h1₂, hn₂]
    refine WP.name fun y₃ hy₃ => ?_
    have y₂r : ∀ q : Fin (32 + A.r), q ≠ one → q ≠ zero → q ≠ two → q ≠ tag → q ≠ pv →
        q ≠ idx → q ≠ ad → y₂.regs q = x.regs q := fun q e1 e2 e3 e4 e5 e6 e7 =>
      (hr₂ q e6 e7).trans (y₁r q e1 e2 e3 e4 e5 e6)
    have y₂pT : y₂.regs pT = PT :=
      (y₂r pT (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])).trans hPT
    have y₂thr : y₂.regs thr = h :=
      (y₂r thr (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])).trans hthr
    have y₂beta : y₂.regs beta = radix w :=
      (y₂r beta (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])).trans hbeta
    have y₂half : y₂.regs half = w / 2 :=
      (y₂r half (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])).trans hhalf
    have y₂tag : y₂.regs tag = 0 :=
      (hr₂ tag (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₁tag
    have hQ₃ : Q6 w k h PT f x.mem y₃ := by
      subst hy₃
      refine ⟨by wram_simp [y₂pT], by wram_simp [hn₂], by wram_simp [y₂thr],
        by wram_simp [y₂beta], by wram_simp [y₂half], by wram_simp [hpv₂], by wram_simp [hn₂],
        fun a ha => ?_⟩
      have : a ≠ f + 1 := by omega
      wram_simp
      rw [hm₂ a (Or.inl (by omega)), y₁m a ha]
    have hRd₃ : Rd6 f k y₃ := by
      subst hy₃
      refine ⟨?_, fun i hi => ?_⟩
      · have : f ≠ f + 1 := by omega
        wram_simp
        rw [hm₂ f (Or.inl (by omega)), y₁mf]
      · by_cases hi0 : i = 0
        · subst hi0
          wram_simp
        · have : f + 1 + i ≠ f + 1 := by omega
          wram_simp
          rw [hc₂ i hi, ite_eq_right hi0]
    have hcand : ∀ (j : ℕ) (hj : j < (List.finRange k).length) (y : Data (32 + A.r)),
        Q6 w k h PT f x.mem y → Rd6 f k y → y.regs idx = j →
        y.regs nn = (List.finRange k).length → y.regs done = 0 → y.regs zero = 0 →
        y.regs one = 1 → f + 1 + k ≤ y.regs frontier →
        y.regs frontier ≤ f + 1 + k + j * candTime A k T.length →
        ∃ z, ExecWithin w (cand A) y z (candTime A k T.length) ∧ Q6 w k h PT f x.mem z ∧
          TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
            (step6Cand O h T ⟨0, hk0⟩ (List.finRange k)[j]) (z.regs frontier) ∧
          (step6Cand O h T ⟨0, hk0⟩ (List.finRange k)[j] = .pass → Rd6 f k z) ∧
          y.regs frontier ≤ z.regs frontier ∧
          z.regs frontier ≤ y.regs frontier + candTime A k T.length ∧
          z.regs idx = j ∧ z.regs nn = (List.finRange k).length ∧ z.regs done = 0 ∧
          z.regs zero = 0 ∧ z.regs one = 1 := by
      intro j hj y hQ hRd hidx hlim hdone hzero hone hlo hhi
      rw [List.length_finRange] at hj hlim
      have hjT : (j + 1) * candTime A k T.length ≤ k * candTime A k T.length :=
        Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at hjT
      obtain ⟨z, hz, hQz, houtz, hRdz, hloz, hhiz, hidxz, hnnz, hdonez, hzeroz, honez⟩ :=
        cand_exec A hw hT hj hk0 y hQ hRd hidx hzero hone hdone hlo
          (hfit.of_le (by omega))
      simp only [List.getElem_finRange, List.length_finRange]
      exact ⟨z, hz, hQz, houtz, hRdz, hloz, hhiz, hidxz, hnnz, hdonez, hzeroz, honez⟩
    obtain ⟨y₄, hy₄, hQ₄, hout₄, hlo₄, hhi₄⟩ :=
      FoLoopW.exec (cand := cand A) (idx := idx) (lim := nn) (done := done) (tag := tag)
        (deg := deg) (res := res) (frontier := frontier) (zero := zero) (one := one) (w := w)
        (fo := step6Cand O h T ⟨0, hk0⟩) (l := List.finRange k) (Q := Q6 w k h PT f x.mem)
        (Rd := Rd6 f k) (Tc := candTime A k T.length) (F₀ := f + 1 + k)
        (by simp [Fin.ext_iff]) q6_frame (fun y z hy hm _ => rd6_frame y z hy hm)
        (by rw [List.length_finRange]; exact hfit.of_le (by omega)) hcand y₃ hQ₃ hRd₃
        (by subst hy₃; wram_simp)
        (by rw [List.length_finRange]; subst hy₃; wram_simp [hn₂])
        (by subst hy₃; wram_simp)
        (by subst hy₃; wram_simp [y₂tag])
        (by subst hy₃; wram_simp [hz₂])
        (by subst hy₃; wram_simp [h1₂])
        (by subst hy₃; wram_simp [hpv₂, h1₂, hn₂])
    rw [List.length_finRange] at hy₄ hhi₄
    refine WP.of_execWithin hy₄ ?_
    obtain ⟨q1, q2, q3, q4, q5, -, -, q8⟩ := hQ₄
    have hjT : 0 ≤ k * candTime A k T.length := Nat.zero_le _
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => q8 a ha, fun q hq => ?_⟩
    · rw [step6F_of_two_le hk]; exact hout₄
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [q1, hPT]
      · rw [q2, hnn]
      · rw [q3, hthr]
      · rw [q4, hbeta]
      · rw [q5, hhalf]
  · have hk' : k < 2 := by omega
    wram_exec [hnn, hk', hf]
    refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a ha => by wram_simp,
      fun q hq => ?_⟩
    · rw [step6F_of_lt hk]
      wram_simp
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-- **Step 6 as a step code.** -/
def stepCode : StepCodeW O (@step6F O) where
  r := 32 + A.r
  code := code A
  pT := pT
  nn := nn
  thr := thr
  beta := beta
  half := half
  frontier := frontier
  tag := tag
  deg := deg
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  time := time A
  time_mono := time_mono A
  exec {_} x {_ _ _} {_} hw hbeta hhalf hf hnn hthr hT hfit :=
    exec A x hw hbeta hhalf hf hnn hthr hT hfit

theorem stepCode_code : (stepCode A).code = code A := rfl

end Main

end PnsStep6W

end ShortestVectorLIP.WordRAM.KL90W
