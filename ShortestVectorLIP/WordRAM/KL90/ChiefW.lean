import ShortestVectorLIP.WordRAM.KL90.MnLoopW
import ShortestVectorLIP.WordRAM.KL90.SocleWLists
import ShortestVectorLIP.WordRAM.KL90.PNSWLoopCost
import ShortestVectorLIP.Algorithm.KL90.SocleBridge

/-!
# [KL90] stage W5 on the word RAM: P11(iii), the chief series of Luk87 §6

Word-RAM (Level W) refinement of `chiefRun O p gG gK = chRec O p (n² + 1) (gG, gK)`
(`Algorithm/KL90/ChiefSeries.lean`, [KL90, P11(iii)] when `G/K` is a direct product of nonabelian
simple groups): from `S = gG`, while `⟨S⟩ ⊄ ⟨K⟩`, put `S` in front of the chain and replace it by
the maximal normal subgroup `maxNormal O p S K` (Luk87 §6, `MnLoopW.lean`). No result of the paper
is proved here.

## Level F

* `chP`, `chG`, **`chRec_append_eq_stopIter`**: `chRec O p k (S, K) ++ acc` is the accumulator after
  `k` iterations with a stop flag (`stopLoop_eq`); hence `chiefRun_eq_stopIter`;
* `chiefRun_nil`: on the empty input the output is `[]` in every degree;
* sizes: `length_stopIter_ch_snd_le` (the accumulator has at most `j` terms) and
  `length_stopIter_ch_le` (all lists have at most `max |gG| (max |gK| (2n)²)` generators).

## The program `ChiefW.program C A P` (`32 + KB C A P` registers: `pG 0, pK 1, beta 2, half 3,
frontier 4, res 5, …`; one bank at `32` shared by `SubBW`, `MnLoopW` and `PermListAppendW`)

The empty list if `gG = []`; otherwise the degree `N` from the first generator of `gG`, the
accumulator `[]` and `n² + 1` iterations with a stop flag: `SubBW` (`subB O S K`) stops; otherwise
`MnLoopW` gives `maxNormal O p S K`, the one-term list `[S]` is put in front of the accumulator
(`PermListAppendW` on lists of lists) and `S` is replaced. **`exec`**: `chiefRun O p gG gK` within
`time C A P N |gG| |gK|` instructions.

* **`chiefCodeOf C A P hp hspec c hc hT : QuotientChiefSeriesCode (kl90ChiefSeriesOracleOf O p
  hspec)`** from a polynomial time certificate (one fixed program: `chiefCodeOf_code`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section ChLevelF

variable (O : MembershipOracle) (p : PNSFn) {n : ℕ}

/-- The stop test of the chain: `⟨S⟩ ≤ ⟨K⟩`. -/
def chP (K : List (Equiv.Perm (Fin n)))
    (a : List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n)))) : Bool :=
  subB O a.1 K

/-- One step of the chain: `S` replaced by `maxNormal O p S K` and put in front of the
accumulator. -/
def chG (K : List (Equiv.Perm (Fin n)))
    (a : List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n)))) :
    List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n))) :=
  (maxNormal O p a.1 K, a.1 :: a.2)

/-- **The chain with an accumulator**: `chRec O p k (S, K) ++ acc` is the accumulator after `k`
iterations with a stop flag. -/
theorem chRec_append_eq_stopIter (K : List (Equiv.Perm (Fin n))) (k : ℕ)
    (a : List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n)))) :
    chRec O p k (a.1, K) ++ a.2 = (stopIter (chP O K) (chG O p K) a k).2.2 := by
  have h := stopLoop_eq (chP O K) (chG O p K) (fun a => a.2)
    (fun k a => chRec O p k (a.1, K) ++ a.2) (fun k a => by
      show chRec O p (k + 1) (a.1, K) ++ a.2 = _
      rw [chRec_succ]
      unfold chP chG
      by_cases hs : subB O a.1 K = true
      · rw [ite_eq_left hs, ite_eq_left hs, List.nil_append]
      · rw [ite_eq_right hs, ite_eq_right hs, List.append_assoc, List.singleton_append]) a k
  rw [h]
  split
  · rfl
  · show chRec O p 0 _ ++ _ = _
    rfl

/-- **`chiefRun` is the accumulator** after `n² + 1` iterations from `(gG, [])`. -/
theorem chiefRun_eq_stopIter (gG gK : List (Equiv.Perm (Fin n))) :
    chiefRun O p gG gK = (stopIter (chP O gK) (chG O p gK) (gG, []) (n * n + 1)).2.2 := by
  rw [← chRec_append_eq_stopIter O p gK (n * n + 1) (gG, []), List.append_nil]
  rfl

/-- **The empty input**: `chiefRun O p [] gK = []` in every degree. -/
theorem chiefRun_nil (gK : List (Equiv.Perm (Fin n))) : chiefRun O p [] gK = [] := by
  show chRec O p (n * n + 1) ([], gK) = []
  rw [chRec_succ]
  exact ite_eq_left (show subB O [] gK = true from rfl)

/-- The bound `max |gG| (max |gK| (2n)²)` on the generators of the lists of the chain. -/
abbrev chB (g k n : ℕ) : ℕ := max g (max k ((n + n) * (n + n)))

/-- **All lists of the chain are small**: the current list and every term of the accumulator have
at most `max |gG| (max |gK| (2n)²)` generators. -/
theorem length_stopIter_ch_le (gG gK : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (stopIter (chP O gK) (chG O p gK) (gG, []) j).2.1.length ≤ chB gG.length gK.length n ∧
      ∀ L ∈ (stopIter (chP O gK) (chG O p gK) (gG, []) j).2.2,
        L.length ≤ chB gG.length gK.length n :=
  stopIter_induction (chP O gK) (chG O p gK) (gG, [])
    (fun a => a.1.length ≤ chB gG.length gK.length n ∧
      ∀ L ∈ a.2, L.length ≤ chB gG.length gK.length n)
    ⟨le_max_left _ _, fun L hL => absurd hL List.not_mem_nil⟩
    (fun a h => by
      refine ⟨(length_mnRec_le O p (n * n + 1) a.1 gK).trans
        (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _))), fun L hL => ?_⟩
      rcases List.mem_cons.1 hL with rfl | hL
      · exact h.1
      · exact h.2 L hL) j

/-- **The accumulator has at most `j` terms** after `j` iterations. -/
theorem length_stopIter_ch_snd_le (gG gK : List (Equiv.Perm (Fin n))) :
    ∀ j, (stopIter (chP O gK) (chG O p gK) (gG, []) j).2.2.length ≤ j
  | 0 => by simp [stopIter]
  | j + 1 => by
    have ih := length_stopIter_ch_snd_le gG gK j
    by_cases h1 : (stopIter (chP O gK) (chG O p gK) (gG, []) j).1 = true
    · rw [stopIter_succ_of_stopped h1]; omega
    · have h1' : (stopIter (chP O gK) (chG O p gK) (gG, []) j).1 = false := by simpa using h1
      by_cases h2 : chP O gK (stopIter (chP O gK) (chG O p gK) (gG, []) j).2 = true
      · rw [stopIter_succ_of_test h1' h2]
        show (stopIter (chP O gK) (chG O p gK) (gG, []) j).2.2.length ≤ j + 1
        omega
      · have h2' : chP O gK (stopIter (chP O gK) (chG O p gK) (gG, []) j).2 = false := by
          simpa using h2
        rw [stopIter_succ_of_not_test h1' h2']
        simp only [chG, List.length_cons]
        omega

end ChLevelF

/-! ### The program -/

namespace ChiefW

variable {O : MembershipOracle} {p : PNSFn}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (A : MnActCodeW O) (P : PnsFnCodeW p) : ℕ :=
  max (C.r + 16) (max (32 + MnLoopW.KB C A P) 12)

section Banks

variable {C : MembershipCode O} {A : MnActCodeW O} {P : PnsFnCodeW p}

theorem le_KB_s : C.r + 16 ≤ KB C A P := le_max_left _ _
theorem le_KB_m : 32 + MnLoopW.KB C A P ≤ KB C A P := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KB_a : 12 ≤ KB C A P := le_trans (le_max_right _ _) (le_max_right _ _)

end Banks

variable (C : MembershipCode O) (A : MnActCodeW O) (P : PnsFnCodeW p)

/-- The bank of `SubBW`. -/
def sb (j : Fin (C.r + 16)) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_s (C := C) (A := A) (P := P); omega⟩
/-- The bank of `MnLoopW`. -/
def mb (j : Fin (32 + MnLoopW.KB C A P)) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_m (C := C) (A := A) (P := P); omega⟩
/-- The bank of `PermListAppendW`. -/
def ab (j : Fin 12) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_a (C := C) (A := A) (P := P); omega⟩

theorem sb_injective : (sb C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)
theorem mb_injective : (mb C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [mb] at this; exact Fin.ext (by omega)
theorem ab_injective : (ab C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)
theorem sb_ne (j : Fin (C.r + 16)) (i : Fin (32 + KB C A P)) (hi : i.val < 32) : sb C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega
theorem mb_ne (j : Fin (32 + MnLoopW.KB C A P)) (i : Fin (32 + KB C A P)) (hi : i.val < 32) :
    mb C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [mb] at this; omega
theorem ab_ne (j : Fin 12) (i : Fin (32 + KB C A P)) (hi : i.val < 32) : ab C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ab] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators of `G` (kept). -/
abbrev pG : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the generators of `K` (kept). -/
abbrev pK : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the address of `chiefRun O p gG gK`. -/
abbrev res : Fin (32 + M) := ⟨5, by omega⟩
/-- The degree `N`. -/
abbrev nn : Fin (32 + M) := ⟨6, by omega⟩
/-- `|gG|`. -/
abbrev ng : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨8, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨9, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨10, by omega⟩
/-- The current list `S`. -/
abbrev cur : Fin (32 + M) := ⟨11, by omega⟩
/-- The accumulator. -/
abbrev acc : Fin (32 + M) := ⟨12, by omega⟩
/-- The stop flag. -/
abbrev stop : Fin (32 + M) := ⟨13, by omega⟩
/-- The iteration index. -/
abbrev ii : Fin (32 + M) := ⟨14, by omega⟩
/-- The number `N² + 1` of iterations. -/
abbrev kmax : Fin (32 + M) := ⟨15, by omega⟩
/-- The flag of the inclusion test. -/
abbrev fl : Fin (32 + M) := ⟨16, by omega⟩
/-- The maximal normal subgroup. -/
abbrev pNew : Fin (32 + M) := ⟨17, by omega⟩
/-- The one-term list `[S]`. -/
abbrev sg : Fin (32 + M) := ⟨18, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {A : MnActCodeW O} {P : PnsFnCodeW p}

abbrev sS : Fin (32 + KB C A P) := sb C A P SubBW.pS
abbrev sT : Fin (32 + KB C A P) := sb C A P SubBW.pT
abbrev sBeta : Fin (32 + KB C A P) := sb C A P SubBW.beta
abbrev sHalf : Fin (32 + KB C A P) := sb C A P SubBW.half
abbrev sFr : Fin (32 + KB C A P) := sb C A P SubBW.frontier
abbrev sFlag : Fin (32 + KB C A P) := sb C A P SubBW.flag
abbrev mS : Fin (32 + KB C A P) := mb C A P MnLoopW.pS
abbrev mM : Fin (32 + KB C A P) := mb C A P MnLoopW.pM
abbrev mN : Fin (32 + KB C A P) := mb C A P MnLoopW.nn
abbrev mBeta : Fin (32 + KB C A P) := mb C A P MnLoopW.beta
abbrev mHalf : Fin (32 + KB C A P) := mb C A P MnLoopW.half
abbrev mFr : Fin (32 + KB C A P) := mb C A P MnLoopW.frontier
abbrev mRes : Fin (32 + KB C A P) := mb C A P MnLoopW.res
abbrev aPa : Fin (32 + KB C A P) := ab C A P PermListAppendW.pa
abbrev aPb : Fin (32 + KB C A P) := ab C A P PermListAppendW.pb
abbrev aFr : Fin (32 + KB C A P) := ab C A P PermListAppendW.frontier
abbrev aRes : Fin (32 + KB C A P) := ab C A P PermListAppendW.res

end BRegs

/-- **One iteration** (skipped once stopped): the inclusion test; if it fails, the maximal normal
subgroup, `[S]` in front of the accumulator, and `S` replaced. -/
def body : Code .standard (32 + KB C A P) := ram[
  if stop = zero then [
    sS ← cur; sT ← pK; sBeta ← beta; sHalf ← half; sFr ← frontier;
    ⟪(SubBW.program C).rename (sb C A P)⟫; fl ← sFlag;
    if fl = zero then [
      mS ← cur; mM ← pK; mN ← nn; mBeta ← beta; mHalf ← half; mFr ← frontier;
      ⟪(MnLoopW.program C A P).rename (mb C A P)⟫; pNew ← mRes; frontier ← mFr;
      sg ← frontier; *sg ← one; t ← sg + one; *t ← cur; t ← t + one; frontier ← t;
      aPa ← sg; aPb ← acc; aFr ← frontier; ⟪PermListAppendW.program.rename (ab C A P)⟫;
      acc ← aRes; frontier ← aFr; cur ← pNew ]
    else [ stop ← one ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The iterations. -/
def loop : Code .standard (32 + KB C A P) := .loop (.lt ii kmax) (body C A P)

/-- **The main path** (`gG ≠ []`). -/
def main : Code .standard (32 + KB C A P) := ram[
  t ← pG + one; t ← *t; nn ← *t;
  stop ← #0; cur ← pG; acc ← frontier; *acc ← zero; t ← frontier + one; frontier ← t;
  kmax ← nn * nn; kmax ← kmax + one; ii ← #0; ⟪loop C A P⟫; res ← acc ]

/-- **P11(iii)**: `chiefRun O p gG gK`. -/
def program : Code .standard (32 + KB C A P) := ram[
  one ← #1; zero ← #0; ng ← *pG;
  if ng = zero then [ res ← frontier; *res ← zero; t ← frontier + one; frontier ← t ]
  else [ ⟪main C A P⟫ ] ]

/-- The instruction and cell bound of one iteration, for degree `n`, `g = |gG|`, `k = |gK|`. -/
def iterB (n g k : ℕ) : ℕ :=
  SubBW.time C n (chB g k n) k + citedPolyBound C.c (n + k) + MnLoopW.time C A P n (chB g k n) k +
    PermListAppendW.time 1 (n * n + 1) + (n * n + 1) + 60

/-- The bound of the main path. -/
def mainT (n g k : ℕ) : ℕ := (n * n + 1) * (iterB C A P n g k + 2) + 40

/-- **The instruction bound** for degree `n`, `g = |gG|`, `k = |gK|`. -/
def time (n g k : ℕ) : ℕ := mainT C A P n g k + 20

/-- The loop invariant after `j` iterations. -/
structure Inv (w : ℕ) (x : Data (32 + KB C A P)) {n : ℕ} (gG gK : List (Equiv.Perm (Fin n)))
    (f B : ℕ) (j : ℕ) (y : Data (32 + KB C A P)) : Prop where
  keep : ∀ q : Fin (32 + KB C A P), q.val < 4 → y.regs q = x.regs q
  nn_eq : y.regs nn = n
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kmax_eq : y.regs kmax = n * n + 1
  stop_eq : y.regs stop = if (stopIter (chP O gK) (chG O p gK) (gG, []) j).1 then 1 else 0
  cur : PermListAt w y.mem (y.regs cur) (stopIter (chP O gK) (chG O p gK) (gG, []) j).2.1
    (y.regs frontier)
  acc : PermListListAt w y.mem (y.regs acc) (stopIter (chP O gK) (chG O p gK) (gG, []) j).2.2
    (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + 1 + j * B
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 32000000 in
/-- **One iteration** of the chain. -/
theorem body_step (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C A P)) {n f : ℕ}
    {gG gK : List (Equiv.Perm (Fin n))} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + 1 + (n * n + 1) * iterB C A P n gG.length gK.length))
    (y : Data (32 + KB C A P))
    (hy : Inv C A P w x gG gK f (iterB C A P n gG.length gK.length) (y.regs ii) y)
    (hlt : y.regs ii < n * n + 1) :
    ∃ z, ExecWithin w (body C A P) y z (iterB C A P n gG.length gK.length) ∧
      Inv C A P w x gG gK f (iterB C A P n gG.length gK.length) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, hnn, h1, h0, hkm, hst, hcur, hacc, hflo, hfhi, hmlo⟩ := hy
  have yK : y.regs pK = x.regs pK := hkeep pK (by simp)
  have yb : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yh : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hcur hacc hflo hfhi
  have hjB : (j + 1) * iterB C A P n gG.length gK.length ≤
      (n * n + 1) * iterB C A P n gG.length gK.length := Nat.mul_le_mul_right _ hlt
  have hexp : (j + 1) * iterB C A P n gG.length gK.length =
      j * iterB C A P n gG.length gK.length + iterB C A P n gG.length gK.length := by ring
  have hIB : iterB C A P n gG.length gK.length =
      SubBW.time C n (chB gG.length gK.length n) gK.length + citedPolyBound C.c (n + gK.length) +
        MnLoopW.time C A P n (chB gG.length gK.length n) gK.length +
        PermListAppendW.time 1 (n * n + 1) + (n * n + 1) + 60 := rfl
  have hj1 : Fits w (j + 1) := by
    refine hfit.of_le ?_
    have : n * n + 1 ≤ (n * n + 1) * iterB C A P n gG.length gK.length :=
      Nat.le_mul_of_pos_right _ (by rw [hIB]; omega)
    omega
  have hKy : PermListAt w y.mem (x.regs pK) gK F := (hK.mono_mem hmlo).mono hflo
  obtain ⟨hSz, hAz⟩ := length_stopIter_ch_le O p gG gK j
  have hAl := length_stopIter_ch_snd_le O p gG gK j
  by_cases hs : (stopIter (chP O gK) (chG O p gK) (gG, []) j).1 = true
  · -- stopped
    rw [ite_eq_left hs] at hst
    have hnext := stopIter_succ_of_stopped (p := chP O gK) (g := chG O p gK) (a₀ := (gG, [])) hs
    unfold body
    wram_exec [hst, h0, hj, h1]
    refine ⟨⟨fun q hq => ?_, by wram_simp [hnn], by wram_simp [h1], by wram_simp [h0],
      by wram_simp [hkm], ?_, ?_, ?_, by wram_simp [hF]; omega, by wram_simp [hF]; omega,
      fun a ha => by wram_simp; exact hmlo a ha⟩, by wram_simp⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
      have n2 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
      wram_simp
      exact hkeep q hq
    · rw [hnext]; wram_simp [hst]; rw [ite_eq_left hs]
    · rw [hnext]; wram_simp [hF]; exact hcur
    · rw [hnext]; wram_simp [hF]; exact hacc
  · -- running: the inclusion test
    have hsf : (stopIter (chP O gK) (chG O p gK) (gG, []) j).1 = false := by simpa using hs
    rw [ite_eq_right hs] at hst
    set St := (stopIter (chP O gK) (chG O p gK) (gG, []) j).2 with hSt
    have sS_sT : sS (C := C) (A := A) (P := P) ≠ sT := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sS_sBeta : sS (C := C) (A := A) (P := P) ≠ sBeta := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sS_sHalf : sS (C := C) (A := A) (P := P) ≠ sHalf := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sS_sFr : sS (C := C) (A := A) (P := P) ≠ sFr := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sT_sBeta : sT (C := C) (A := A) (P := P) ≠ sBeta := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sT_sHalf : sT (C := C) (A := A) (P := P) ≠ sHalf := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sT_sFr : sT (C := C) (A := A) (P := P) ≠ sFr := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sBeta_sHalf : sBeta (C := C) (A := A) (P := P) ≠ sHalf := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sBeta_sFr : sBeta (C := C) (A := A) (P := P) ≠ sFr := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have sHalf_sFr : sHalf (C := C) (A := A) (P := P) ≠ sFr := fun e => by
      have := congrArg Fin.val e; simp [sb] at this
    have mS_mM : mS (C := C) (A := A) (P := P) ≠ mM := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mS_mN : mS (C := C) (A := A) (P := P) ≠ mN := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mS_mBeta : mS (C := C) (A := A) (P := P) ≠ mBeta := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mS_mHalf : mS (C := C) (A := A) (P := P) ≠ mHalf := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mS_mFr : mS (C := C) (A := A) (P := P) ≠ mFr := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mM_mN : mM (C := C) (A := A) (P := P) ≠ mN := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mM_mBeta : mM (C := C) (A := A) (P := P) ≠ mBeta := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mM_mHalf : mM (C := C) (A := A) (P := P) ≠ mHalf := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mM_mFr : mM (C := C) (A := A) (P := P) ≠ mFr := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mN_mBeta : mN (C := C) (A := A) (P := P) ≠ mBeta := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mN_mHalf : mN (C := C) (A := A) (P := P) ≠ mHalf := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mN_mFr : mN (C := C) (A := A) (P := P) ≠ mFr := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mBeta_mHalf : mBeta (C := C) (A := A) (P := P) ≠ mHalf := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mBeta_mFr : mBeta (C := C) (A := A) (P := P) ≠ mFr := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have mHalf_mFr : mHalf (C := C) (A := A) (P := P) ≠ mFr := fun e => by
      have := congrArg Fin.val e; simp [mb] at this
    have aPa_aPb : aPa (C := C) (A := A) (P := P) ≠ aPb := fun e => by
      have := congrArg Fin.val e; simp [ab] at this
    have aPa_aFr : aPa (C := C) (A := A) (P := P) ≠ aFr := fun e => by
      have := congrArg Fin.val e; simp [ab] at this
    have aPb_aFr : aPb (C := C) (A := A) (P := P) ≠ aFr := fun e => by
      have := congrArg Fin.val e; simp [ab] at this
    have hST := SubBW.time_mono C (le_refl n) hSz (le_refl gK.length)
    unfold body
    wram_exec [hst, h0]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have r₁ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₁.regs q = y.regs q := by
      intro q hq
      have e1 : ∀ k, sb C A P k ≠ q := fun k => sb_ne C A P k q hq
      subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, ⟨hfl₂, hmem₂, -, -, -, -, -⟩, hframe₂⟩ :=
      ExecWithin.rename_post (sb_injective C A P)
        (SubBW.exec C hw (y₁.comap (sb C A P)) (N := n) (f := F) (S := St.1) (T := gK)
          (by show y₁.regs sFr = F; subst hy₁; wram_simp [hF])
          (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [yb])
          (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [yh])
          (by show PermListAt w y₁.mem (y₁.regs sS) St.1 F; rw [em₁]; subst hy₁; wram_simp
              exact hcur)
          (by show PermListAt w y₁.mem (y₁.regs sT) gK F; rw [em₁]; subst hy₁; wram_simp [yK]
              exact hKy)
          (hfit.of_le (by omega)))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₂.regs q = y.regs q :=
      fun q hq => (hframe₂ q fun k => sb_ne C A P k q hq).trans (r₁ q hq)
    have hfl₂' : y₂.regs sFlag = if subB O St.1 gK = true then 1 else 0 := hfl₂
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
      have h7 : y₂.mem a = y₁.mem a := hmem₂ a ha
      rw [h7, em₁]
    have hcur₂ : PermListAt w y₂.mem (y.regs cur) St.1 F := hcur.mono_mem m₂
    have hacc₂ : PermListListAt w y₂.mem (y.regs acc) St.2 F := hacc.mono_mem m₂
    have hK₂ : PermListAt w y₂.mem (x.regs pK) gK F := hKy.mono_mem m₂
    have hF₂ : y₂.regs frontier = F := (k₂ frontier (by simp)).trans hF
    by_cases hsub : subB O St.1 gK = true
    · -- `⟨S⟩ ≤ ⟨K⟩`: stop
      rw [ite_eq_left hsub] at hfl₂'
      have hP : chP O gK St = true := hsub
      have hnext := stopIter_succ_of_test (p := chP O gK) (g := chG O p gK) (a₀ := (gG, [])) hsf hP
      wram_exec [hfl₂', k₂ zero (by simp), h0, k₂ one (by simp), h1, k₂ ii (by simp), hj,
        k₂ frontier (by simp), hF]
      refine ⟨⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
        fun a ha => by wram_simp; rw [m₂ a (by omega), hmlo a ha]⟩, by wram_simp⟩
      · have n1 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        have n2 : q ≠ stop := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
        have n3 : q ≠ fl := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
        wram_simp; rw [k₂ q (by omega)]; exact hkeep q hq
      · wram_simp; rw [k₂ nn (by simp), hnn]
      · wram_simp; rw [k₂ one (by simp), h1]
      · wram_simp; rw [k₂ zero (by simp), h0]
      · wram_simp; rw [k₂ kmax (by simp), hkm]
      · rw [hnext]; wram_simp
      · rw [hnext]; wram_simp; rw [k₂ cur (by simp), hF₂]; exact hcur₂
      · rw [hnext]; wram_simp; rw [k₂ acc (by simp), hF₂]; exact hacc₂
    · -- the maximal normal subgroup, `[S]` in front of the accumulator
      rw [ite_eq_right hsub] at hfl₂'
      have hP : chP O gK St = false := by show subB O St.1 gK = false; simpa using hsub
      have hnext :=
        stopIter_succ_of_not_test (p := chP O gK) (g := chG O p gK) (a₀ := (gG, [])) hsf hP
      have hMT := MnLoopW.time_mono C A P (le_refl n) hSz (le_refl gK.length)
      wram_exec [hfl₂', k₂ zero (by simp), h0]
      refine WP.name fun y₃ hy₃ => ?_
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      obtain ⟨y₄, hy₄, hout₄, hlo₄, hhi₄, hmem₄, -, hframe₄⟩ :=
        MnLoopW.exec_rename C A P hp (mb_injective C A P) y₃ (n := n) (f := F) (S := St.1)
          (M := gK) hw
          (by show y₃.regs mBeta = radix w; subst hy₃; wram_simp [k₂ beta (by simp), yb])
          (by show y₃.regs mHalf = w / 2; subst hy₃; wram_simp [k₂ half (by simp), yh])
          (by show y₃.regs mFr = F; subst hy₃; wram_simp [k₂ frontier (by simp), hF])
          (by show y₃.regs mN = n; subst hy₃; wram_simp [k₂ nn (by simp), hnn])
          (by show PermListAt w y₃.mem (y₃.regs mS) St.1 F; rw [em₃]; subst hy₃
              wram_simp [k₂ cur (by simp)]; exact hcur₂)
          (by show PermListAt w y₃.mem (y₃.regs mM) gK F; rw [em₃]; subst hy₃
              wram_simp [k₂ pK (by simp), yK]; exact hK₂)
          (hfit.of_le (by omega))
      refine WP.of_execWithin hy₄ ?_
      have k₄ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₄.regs q = y₃.regs q :=
        fun q hq => hframe₄ q fun k => mb_ne C A P k q hq
      obtain ⟨F₁, hF₁⟩ : ∃ v, y₄.regs mFr = v := ⟨_, rfl⟩
      obtain ⟨PN, hPN⟩ : ∃ v, y₄.regs mRes = v := ⟨_, rfl⟩
      have hNew : PermListAt w y₄.mem PN (maxNormal O p St.1 gK) F₁ := by
        rw [← hPN, ← hF₁]; exact hout₄
      have hlo₄' : F ≤ F₁ := by rw [← hF₁]; exact hlo₄
      have hhi₄' : F₁ ≤ F + MnLoopW.time C A P n St.1.length gK.length := by
        rw [← hF₁]; exact hhi₄
      have m₄ : ∀ a < F, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
      have y₄c : ∀ q : Fin (32 + KB C A P), q.val < 32 → q ≠ fl → y₄.regs q = y.regs q := by
        intro q hq e1
        rw [k₄ q hq]
        have e2 : ∀ k, mb C A P k ≠ q := fun k => mb_ne C A P k q hq
        subst hy₃; wram_simp; exact k₂ q hq
      have hcurv : y₄.regs cur = y.regs cur := y₄c cur (by simp) (by simp)
      have haccv : y₄.regs acc = y.regs acc := y₄c acc (by simp) (by simp)
      have y₄one : y₄.regs one = 1 := (y₄c one (by simp) (by simp)).trans h1
      have fF₁ : Fits w (F₁ + 2) := hfit.of_le (by omega)
      wram_exec [hPN, hF₁, y₄one, hcurv, haccv]
      refine WP.name fun y₅ hy₅ => ?_
      have hy₅m : ∀ a < F₁, y₅.mem a = y₄.mem a := fun a ha => by subst hy₅; wram_simp
      have hPa5 : y₅.regs aPa = F₁ := by subst hy₅; wram_simp
      have hPb5 : y₅.regs aPb = y.regs acc := by subst hy₅; wram_simp
      have hFr5 : y₅.regs aFr = F₁ + 2 := by subst hy₅; wram_simp
      have hsing : PermListListAt w y₅.mem F₁ [St.1] (F₁ + 2) := by
        refine ⟨by simp, ?_, fun k hk => ?_⟩
        · subst hy₅; wram_simp; rfl
        · simp only [List.length_singleton, Nat.lt_one_iff] at hk
          subst hk
          have e : y₅.mem (F₁ + 1 + 0) = y.regs cur := by subst hy₅; wram_simp
          rw [e]
          exact ((hcur₂.mono_mem fun a ha => by rw [hy₅m a (by omega), m₄ a ha]).mono
            (by omega))
      have hacc₅ : PermListListAt w y₅.mem (y.regs acc) St.2 (F₁ + 2) :=
        permListListAt_le (hacc₂.mono_mem fun a ha => by rw [hy₅m a (by omega), m₄ a ha])
          (by omega)
      have hAT : PermListAppendW.time 1 St.2.length ≤ PermListAppendW.time 1 (n * n + 1) := by
        unfold PermListAppendW.time; omega
      obtain ⟨y₆, hy₆, hres₆, hl₆, hfr₆, hmem₆, -, -, hout₆⟩ :=
        llAppend_exec_rename (ab C A P) (ab_injective C A P) y₅ (l₁ := [St.1]) (l₂ := St.2)
          (f := F₁ + 2) hFr5 (by rw [hPa5]; exact hsing) (by rw [hPb5]; exact hacc₅)
          (hfit.of_le (by simp only [List.length_singleton]; omega))
      refine WP.of_execWithin hy₆ ?_
      have k₆ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₆.regs q = y₅.regs q :=
        fun q hq => hout₆ q fun k => ab_ne C A P k q hq
      have y₆c : ∀ q : Fin (32 + KB C A P), q.val < 32 → q ≠ fl → q ≠ pNew → q ≠ frontier →
          q ≠ sg → q ≠ t → y₆.regs q = y.regs q := by
        intro q hq e1 e2 e3 e4 e5
        rw [k₆ q hq]
        have e6 : ∀ k, ab C A P k ≠ q := fun k => ab_ne C A P k q hq
        subst hy₅; wram_simp; exact y₄c q hq e1
      have y₆new : y₆.regs pNew = PN := by rw [k₆ pNew (by simp)]; subst hy₅; wram_simp
      have hii6 := (y₆c ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hj
      have ho6 := (y₆c one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1
      have hfr₆' : y₆.regs aFr = F₁ + 2 + 1 + 1 + St.2.length := by
        rw [hfr₆]; simp only [List.length_singleton]
      have hres₆' : y₆.regs aRes = F₁ + 2 := hres₆
      wram_exec [hres₆', hfr₆', y₆new, hii6, ho6]
      have hAT' : PermListAppendW.time [St.1].length St.2.length ≤
          PermListAppendW.time 1 (n * n + 1) := by
        simp only [List.length_singleton]; exact hAT
      refine ⟨by omega, ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
      · have n1 : q ≠ cur := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
        have n2 : q ≠ acc := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
        have n3 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        wram_simp
        rw [y₆c q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 16; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 17; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 4; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 18; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega))]
        exact hkeep q hq
      · wram_simp
        rw [y₆c nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
      · wram_simp; exact ho6
      · wram_simp; rw [y₆c zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h0]
      · wram_simp; rw [y₆c kmax (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hkm]
      · rw [hnext]; wram_simp
        rw [y₆c stop (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hst]; rfl
      · rw [hnext]; wram_simp
        refine ((hNew.mono_mem fun a ha => ?_).mono (by omega))
        rw [hmem₆ a (by omega), hy₅m a ha]
      · rw [hnext]; wram_simp
        rw [hfr₆] at hl₆
        exact hl₆
      · wram_simp
        rw [hmem₆ a (by omega), hy₅m a (by omega), m₄ a (by omega), m₂ a (by omega), hmlo a ha]

set_option maxHeartbeats 16000000 in
/-- **The main path** (`gG ≠ []`). -/
theorem main_exec (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C A P)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hg : 0 < gG.length) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (h1 : x.regs one = 1)
    (h0 : x.regs zero = 0) (hG : PermListAt w x.mem (x.regs pG) gG f)
    (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + mainT C A P N gG.length gK.length)) :
    ∃ y, ExecWithin w (main C A P) x y (mainT C A P N gG.length gK.length) ∧
      PermListListAt w y.mem (y.regs res) (chiefRun O p gG gK) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + mainT C A P N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ r : Fin (32 + KB C A P), r.val < 4 → y.regs r = x.regs r := by
  have hmT : mainT C A P N gG.length gK.length =
      (N * N + 1) * (iterB C A P N gG.length gK.length + 2) + 40 := rfl
  have hIB1 : 1 ≤ iterB C A P N gG.length gK.length := by unfold iterB; omega
  have hm1 : (N * N + 1) * 1 ≤ (N * N + 1) * iterB C A P N gG.length gK.length :=
    Nat.mul_le_mul_left _ hIB1
  have hm2 : (N * N + 1) * iterB C A P N gG.length gK.length ≤
      (N * N + 1) * (iterB C A P N gG.length gK.length + 2) := Nat.mul_le_mul_left _ (by omega)
  -- the degree from the first generator
  have hq1 : x.regs pG + 1 < f := by have := hG.1; omega
  have hP0 : PermAt w x.mem (x.mem (x.regs pG + 1)) gG[0] f := hG.2.2 0 hg
  have hdeg : x.mem (x.mem (x.regs pG + 1)) = N := hP0.2.1
  have hp0 : x.mem (x.regs pG + 1) + 1 + N ≤ f := hP0.1
  have fq1 : Fits w (x.regs pG + 1) := hfit.of_le (by omega)
  have fp0 : Fits w (x.mem (x.regs pG + 1)) := hfit.of_le (by omega)
  have fN : Fits w (N * N) := hfit.of_le (by omega)
  have fN1 : Fits w (N * N + 1) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold main
  wram_exec [h1, hdeg, hf, h0]
  refine WP.name fun y hy => ?_
  have hyc : y.regs ii = 0 := by subst hy; wram_simp
  have hym : ∀ a < f, y.mem a = x.mem a := fun a ha => by subst hy; wram_simp
  have hI₀ : Inv C A P w x gG gK f (iterB C A P N gG.length gK.length) (y.regs ii) y := by
    rw [hyc]
    have hyf : y.regs frontier = f + 1 := by subst hy; wram_simp
    have hyacc : y.regs acc = f := by subst hy; wram_simp
    have hycur : y.regs cur = x.regs pG := by subst hy; wram_simp
    have hy0 : y.mem f = 0 := by subst hy; wram_simp [h0]
    refine ⟨fun q hq => ?_, by subst hy; wram_simp, by subst hy; wram_simp [h1],
      by subst hy; wram_simp [h0], by subst hy; wram_simp, by subst hy; wram_simp; rfl, ?_, ?_,
      by omega, by omega, hym⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
      have n2 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      have n3 : q ≠ stop := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
      have n4 : q ≠ cur := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n5 : q ≠ acc := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have n6 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
      have n7 : q ≠ kmax := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
      have n8 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
      subst hy; wram_simp
    · show PermListAt w y.mem (y.regs cur) gG (y.regs frontier)
      rw [hycur, hyf]
      exact (hG.mono_mem hym).mono (by omega)
    · show PermListListAt w y.mem (y.regs acc) [] (y.regs frontier)
      rw [hyacc, hyf]
      exact ⟨by simp, by rw [hy0]; rfl, fun k hk => absurd hk (by simp)⟩
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := ii) (limit := kmax)
    (body := body C A P) (Inv C A P w x gG gK f (iterB C A P N gG.length gK.length))
    (fun y hy => hy.kmax_eq) (body_step C A P hp hw x hbeta hhalf hK (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hzacc := hIz.acc
  have hzlo := hIz.fr_lo
  have hzhi := hIz.fr_hi
  obtain ⟨Fz, hFz⟩ : ∃ v, z.regs frontier = v := ⟨_, rfl⟩
  rw [hFz] at hzlo hzhi hzacc
  wram_exec []
  refine ⟨?_, by wram_simp [hFz]; omega, by wram_simp [hFz]; omega,
    fun a ha => by wram_simp; rw [hIz.mem_lt a ha], fun r hr => ?_⟩
  · wram_simp [hFz]
    rw [chiefRun_eq_stopIter]
    exact hzacc
  · have n1 : r ≠ res := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
    wram_simp
    exact hIz.keep r hr

set_option maxHeartbeats 8000000 in
/-- **P11(iii) on the word RAM** (`G/K` a direct product of nonabelian simple groups). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `gG`, `gK` (degree `N`) at `pG`, `pK`
below the frontier `f`, and `f + time C A P N |gG| |gK|` fitting a word, the program puts in `res`
a pointer to `chiefRun O p gG gK` (`PermListListAt`) within `time C A P N |gG| |gK|`
instructions. -/
theorem exec (hp : PnsSizeOK p) {w : ℕ} (x : Data (32 + KB C A P)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + time C A P N gG.length gK.length)) :
    CitedRun w (program C A P) x frontier [pG, pK, beta, half] f (time C A P N gG.length gK.length)
      fun y => PermListListAt w y.mem (y.regs res) (chiefRun O p gG gK) (y.regs frontier) := by
  have htime : time C A P N gG.length gK.length = mainT C A P N gG.length gK.length + 20 := rfl
  have hmT : 40 ≤ mainT C A P N gG.length gK.length := by unfold mainT; omega
  have hng : x.mem (x.regs pG) = gG.length := hG.2.1
  have hpG : x.regs pG < f := by have := hG.1; omega
  have fpG : Fits w (x.regs pG) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  rcases Nat.eq_zero_or_pos gG.length with h0 | hpos
  · -- the empty input
    have hnil : gG = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp only [List.length_nil] at hng
    wram_exec [hng, hf]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp, fun r hr => ?_⟩
    · wram_simp
      rw [chiefRun_nil]
      exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> wram_simp
  · -- the main path
    have hne : gG.length ≠ 0 := by omega
    wram_exec [hng, hne]
    refine WP.name fun y hy => ?_
    have hym : y.mem = x.mem := by subst hy; rfl
    have hyk : ∀ r : Fin (32 + KB C A P), r.val < 5 → y.regs r = x.regs r := by
      intro r hr
      have n1 : r ≠ one := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
      have n2 : r ≠ zero := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      have n3 : r ≠ ng := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
      subst hy; wram_simp
    obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, hk₂⟩ :=
      main_exec C A P hp hw y (N := N) (f := f) (gG := gG) (gK := gK) hpos
        ((hyk beta (by simp)).trans hbeta) ((hyk half (by simp)).trans hhalf)
        ((hyk frontier (by simp)).trans hf) (by subst hy; wram_simp) (by subst hy; wram_simp)
        (by rw [hym, hyk pG (by simp)]; exact hG) (by rw [hym, hyk pK (by simp)]; exact hK)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    refine ⟨by omega, hout₂, hlo₂, by omega, fun a ha => by rw [hmem₂ a ha, hym], fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [hk₂ _ (by simp), hyk _ (by simp)]

/-- `permListsSize` of two lists. -/
theorem chief_permListsSize_pair {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gK] = N + gG.length + gK.length := by
  simp [permListsSize]
  omega

/-- **The size of the chain**: at most `N² + 1` terms of at most `max |gG| (max |gK| (2N)²)`
generators. -/
theorem permListListSize_chiefRun_le {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    permListListSize (chiefRun O p gG gK) ≤ (N * N + 1) * (1 + chB gG.length gK.length N) := by
  unfold permListListSize
  have hl : (chiefRun O p gG gK).length ≤ N * N + 1 := length_chRec_le O p (N * N + 1) gG gK
  have hs : ((chiefRun O p gG gK).map List.length).sum ≤
      (chiefRun O p gG gK).length * chB gG.length gK.length N := by
    have := List.sum_le_length_nsmul ((chiefRun O p gG gK).map List.length)
      (chB gG.length gK.length N) (fun a ha => by
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 ha
        exact length_le_of_mem_chRec O p (N * N + 1) gG gK L hL)
    simpa using this
  have h2 := Nat.mul_le_mul_right (chB gG.length gK.length N) hl
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A bound `(N² + 1) (1 + max g (max k (2N)²))` is below `citedPolyBound c (N + g + k)` for
`c ≥ 4`. -/
theorem chief_le_citedPolyBound {c N g k L : ℕ} (hc : 4 ≤ c)
    (h : L ≤ (N * N + 1) * (1 + chB g k N)) : L ≤ citedPolyBound c (N + g + k) := by
  unfold citedPolyBound
  have hs1 : N * N + 1 ≤ (N + g + k + 1) * (N + g + k + 1) := by nlinarith
  have hX : g + k + (N + N) * (N + N) + 1 ≤ 4 * ((N + g + k + 1) * (N + g + k + 1)) := by
    nlinarith
  have hc2 : chB g k N ≤ g + k + (N + N) * (N + N) :=
    max_le (by omega) (max_le (by omega) (by omega))
  have hs2 : 1 + chB g k N ≤ 4 * ((N + g + k + 1) * (N + g + k + 1)) := by omega
  have h3 : (N * N + 1) * (1 + chB g k N) ≤ (4 * (N + g + k + 1)) ^ 4 := by
    calc (N * N + 1) * (1 + chB g k N)
        ≤ ((N + g + k + 1) * (N + g + k + 1)) * (4 * ((N + g + k + 1) * (N + g + k + 1))) :=
          Nat.mul_le_mul hs1 hs2
      _ ≤ (4 * (N + g + k + 1)) ^ 4 := by ring_nf; nlinarith
  have h4 : (4 * (N + g + k + 1)) ^ 4 ≤ (c * (N + g + k + 1)) ^ 4 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) 4
  have h5 : (c * (N + g + k + 1)) ^ 4 ≤ (c * (N + g + k + 1)) ^ c :=
    Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hc
  omega

/-- **The code of P11(iii)** (`QuotientChiefSeriesCode` of `WordRAM/OracleContracts.lean`) for
`G/K` a direct product of nonabelian simple groups, from a polynomial time certificate: a constant
`c ≥ 4` with `time C A P N g k ≤ (c (N + g + k + 1))^c`. -/
def chiefCodeOf (hp : PnsSizeOK p) (hspec : PNSSpec p) (c : ℕ) (hc : 4 ≤ c)
    (hT : ∀ N g k, time C A P N g k ≤ citedPolyBound c (N + g + k)) :
    QuotientChiefSeriesCode (kl90ChiefSeriesOracleOf O p hspec) where
  r := 32 + KB C A P
  code := program C A P
  pG := pG
  pK := pK
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  c := c
  run_size := fun {N} gG gK => by
    rw [kl90ChiefSeriesOracleOf_run, chief_permListsSize_pair]
    exact chief_le_citedPolyBound hc (permListListSize_chiefRun_le gG gK)
  exec := fun {_} x {N _} {gG gK} hw hbeta hhalf hf hG hK hfit => by
    rw [kl90ChiefSeriesOracleOf_run]
    have hle : time C A P N gG.length gK.length ≤ citedPolyBound c (permListsSize [gG, gK]) := by
      rw [chief_permListsSize_pair]; exact hT N gG.length gK.length
    exact PnsW.citedRun_mono (exec C A P hp x hw hbeta hhalf hf hG hK (hfit.of_le (by omega))) hle

/-- **One fixed program**: the code of `chiefCodeOf` is `ChiefW.program C A P`. -/
theorem chiefCodeOf_code (hp : PnsSizeOK p) (hspec : PNSSpec p) (c : ℕ) (hc : 4 ≤ c)
    (hT : ∀ N g k, time C A P N g k ≤ citedPolyBound c (N + g + k)) :
    (chiefCodeOf C A P hp hspec c hc hT).code = program C A P := rfl

end ChiefW

end ShortestVectorLIP.WordRAM.KL90W
