import ShortestVectorLIP.WordRAM.SW19.CoApiGet
import ShortestVectorLIP.WordRAM.SW19.KeysW10
import ShortestVectorLIP.WordRAM.SW19.ToolCost

/-!
# [SW19] on the word RAM: the branch loop of the transitive cases, part 1 (M9, W3)

The transitive cases of CL_Diag and CL_Hyper ([SW19, Lemmas 5, 12]) run the branch loop of
`WordRAM/SW19/CoApi.lean` (`branchStart`, `branchResume`); its states are stored as
`BranchFrameAt` (`WordRAM/SW19/CoApiLayout.lean`). This file proves the Level-F facts the word-RAM
loop uses and implements its first transition. It proves no numbered statement of [SW19] or of the
paper.

## Level F

* `minSel_singleton`, `minSel_cons_of_lt`, `minSel_cons_of_eq`, `minSel_cons_of_gt`: the answers of
  least key after one more answer, from the least key `μ` of the earlier answers (the update made by
  every resumption, with one comparison); `minSel_reverse`.
* `objSize_relabelObj`: relabeling keeps the tree size (the size of the serialized object).
* `deg_eq_reqN`: the ground set of a request from the cells of its record.
* `branchRankRep O tg kd i`: the states of the loop of procedure `i` (a `BranchFrameAt` whose request
  has rank `i`, with one answer per branch before the one awaited).

## `BranchStartW` (40 registers; `MergeNilW` in the bank `20 + j`)

From a request `r` at `pq` (`CoReqAt`), its branches at `pbs` (`LCosetListAt`) and `r.deg` in `dg`,
the outcome record of `branchStart O r bs`: for `bs = []` the answer `(1, [])` (`MergeNilW`); otherwise
the request of the first branch (the record of `r` with its last cell replaced), the state
`⟨r, bs, 0, []⟩` (`[tg, kd, →r, →bs, 0, 0, 0, 0]`) and the call record. `time M = MergeNilW.time M + 60`,
`alloc M = M + 21`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-- Peel the writes `Function.update m b v a = m a` at addresses `b` that `omega` separates from
`a` (memory frames after `wram_simp`). -/
macro "sw19co_upd" : tactic => `(tactic| repeat rw [Function.update_of_ne (by omega)])

/-! ### Level F: the answers of least key -/

section MinSel

variable {α : Type*} {key : α → List ℕ}

/-- One answer is of least key. -/
theorem minSel_singleton (a : α) : minSel key [a] = [a] := by
  unfold minSel
  rw [List.filter_cons_of_pos]
  · rfl
  · simp

/-- **A new least key**: if `key a` is below the least key `μ` of `l`, only `a` is kept. -/
theorem minSel_cons_of_lt {a : α} {l : List α} {μ : List ℕ} (hle : ∀ b ∈ l, μ ≤ key b)
    (hlt : key a < μ) : minSel key (a :: l) = [a] := by
  unfold minSel
  rw [List.filter_cons_of_pos]
  · congr 1
    rw [List.filter_eq_nil_iff]
    intro x hx h
    rw [List.all_cons, Bool.and_eq_true] at h
    have h₁ := of_decide_eq_true h.1
    exact absurd (lt_of_lt_of_le hlt (hle x hx)) (not_lt.2 h₁)
  · rw [List.all_cons, Bool.and_eq_true]
    refine ⟨decide_eq_true le_rfl, List.all_eq_true.2 fun b hb => ?_⟩
    exact decide_eq_true (le_of_lt (lt_of_lt_of_le hlt (hle b hb)))

/-- **Another answer of the least key**: if `key a` is the least key `μ` of `l`, `a` joins the
answers of least key. -/
theorem minSel_cons_of_eq {a : α} {l : List α} {μ : List ℕ} (hex : ∃ b ∈ l, key b = μ)
    (heq : key a = μ) (hle : ∀ b ∈ l, μ ≤ key b) : minSel key (a :: l) = a :: minSel key l := by
  unfold minSel
  rw [List.filter_cons_of_pos]
  · congr 1
    apply List.filter_congr
    intro x _
    rw [List.all_cons]
    cases h : l.all (fun b => decide (key x ≤ key b)) with
    | false => simp
    | true =>
      obtain ⟨b, hb, hkb⟩ := hex
      have hxb := of_decide_eq_true (List.all_eq_true.1 h b hb)
      have hxa : key x ≤ key a := by rw [heq, ← hkb]; exact hxb
      simp [hxa]
  · rw [List.all_cons, Bool.and_eq_true]
    refine ⟨decide_eq_true le_rfl, List.all_eq_true.2 fun b hb => ?_⟩
    rw [heq]
    exact decide_eq_true (hle b hb)

/-- **A larger key**: if `key a` is above the least key `μ` of `l`, the answers of least key stay. -/
theorem minSel_cons_of_gt {a : α} {l : List α} {μ : List ℕ} (hex : ∃ b ∈ l, key b = μ)
    (hgt : μ < key a) : minSel key (a :: l) = minSel key l := by
  obtain ⟨b, hb, hkb⟩ := hex
  unfold minSel
  rw [List.filter_cons_of_neg]
  · apply List.filter_congr
    intro x _
    rw [List.all_cons]
    cases h : l.all (fun b => decide (key x ≤ key b)) with
    | false => simp
    | true =>
      have hxb := of_decide_eq_true (List.all_eq_true.1 h b hb)
      have hxa : key x ≤ key a := le_of_lt (lt_of_le_of_lt (by rw [← hkb]; exact hxb) hgt)
      simp [hxa]
  · intro h
    rw [List.all_cons, Bool.and_eq_true] at h
    have hab := of_decide_eq_true (List.all_eq_true.1 h.2 b hb)
    rw [hkb] at hab
    exact absurd hgt (not_lt.2 hab)

/-- There are no more answers of least key than answers. -/
theorem length_minSel_le (l : List α) : (minSel key l).length ≤ l.length :=
  List.length_filter_le _ _

/-- The answers of least key of a reversed list. -/
theorem minSel_reverse (l : List α) : minSel key l.reverse = (minSel key l).reverse := by
  unfold minSel
  rw [List.filter_reverse]
  congr 1
  apply List.filter_congr
  intro x _
  rw [List.all_reverse]

end MinSel

/-! ### Level F: sizes and ground sets -/

section Sizes

/-- **Relabeling keeps the tree size.** -/
theorem objSize_relabelObj {N : ℕ} (φ : Equiv.Perm (Fin N)) (X : HFObj N) :
    Keys.objSize (CanonTransporter.relabelObj φ X) = Keys.objSize X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v => rfl
  | coset ρ S => simp [CanonTransporter.relabelObj, Keys.objSize]
  | tuple l ih =>
    rw [CanonTransporter.relabelObj, Keys.objSize, Keys.objSize,
      CanonTransporter.relabelList_eq_map, Keys.objListSize_eq_sum, Keys.objListSize_eq_sum,
      List.map_map]
    congr 2
    exact List.map_congr_left fun x hx => ih x hx
  | set l ih =>
    rw [CanonTransporter.relabelObj, Keys.objSize, Keys.objSize,
      CanonTransporter.relabelList_eq_map, Keys.objListSize_eq_sum, Keys.objListSize_eq_sum,
      List.map_map]
    congr 2
    exact List.map_congr_left fun x hx => ih x hx

/-- The ground set of a request: `n + n` for CL_Diag, `N` otherwise. -/
theorem deg_eq_reqN (r : Req) : r.deg = if r.rank = 1 then reqN r + reqN r else reqN r := by
  cases r <;> simp [Req.deg, Req.rank, reqN]

end Sizes

/-! ### The states of the loop of one procedure -/

section RankRep

/-- **The states of the branch loop of procedure `i`**: a `BranchFrameAt` whose request has rank
`i`, with one answer per branch before the one awaited. -/
def branchRankRep (O : MembershipOracle) (tg kd i : ℕ) : MemRep BranchSt :=
  ⟨fun w m p st f => BranchFrameAt O tg kd w m p st f ∧ st.r.rank = i ∧ st.accRev.length = st.i,
    fun h hm => ⟨h.1.mono_mem hm, h.2⟩, fun h hf => ⟨h.1.mono hf, h.2⟩⟩

end RankRep

/-! ### `BranchStartW` -/

namespace BranchStartW

/-- Input: the request (kept). -/
abbrev pq : Fin 40 := 0
/-- Input: the branches (kept). -/
abbrev pbs : Fin 40 := 1
/-- Input: the ground set `r.deg` (kept). -/
abbrev dg : Fin 40 := 2
/-- The frontier. -/
abbrev frontier : Fin 40 := 3
/-- Output: the outcome record. -/
abbrev res : Fin 40 := 4
/-- The number of branches. -/
abbrev len : Fin 40 := 5
/-- Constant zero. -/
abbrev zero : Fin 40 := 6
/-- Constant one. -/
abbrev one : Fin 40 := 7
/-- The first branch. -/
abbrev c0 : Fin 40 := 8
/-- The request record. -/
abbrev rq : Fin 40 := 9
/-- The state record. -/
abbrev fr : Fin 40 := 10
/-- Address scratch. -/
abbrev t : Fin 40 := 11
/-- Value scratch. -/
abbrev u : Fin 40 := 12
/-- Address scratch. -/
abbrev s : Fin 40 := 13
/-- The procedure. -/
abbrev ctg : Fin 40 := 14
/-- The kind of the state. -/
abbrev ckd : Fin 40 := 15
/-- The node of `(1, [])`. -/
abbrev node : Fin 40 := 16

/-- The bank of `MergeNilW`: register `j` is register `20 + j`. -/
def ebank (j : Fin 20) : Fin 40 := ⟨20 + j.val, by have := j.2; omega⟩

/-- Bank register `MergeNilW.nn`. -/
abbrev eN : Fin 40 := ebank MergeNilW.nn
/-- Bank register `MergeNilW.frontier`. -/
abbrev eFr : Fin 40 := ebank MergeNilW.frontier
/-- Bank register `MergeNilW.res`. -/
abbrev eRes : Fin 40 := ebank MergeNilW.res

/-- `MergeNilW` in its bank. -/
def nilCode : Code .standard 40 := MergeNilW.program.rename ebank

theorem ebank_injective : ebank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [ebank] at this
  exact Fin.ext (by omega)

theorem ebank_ne (j : Fin 20) (i : Fin 40) (hi : i.val < 20) : ebank j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [ebank] at this
  omega

/-- **The first transition of the branch loop** (`branchStart`), for the procedure `tg` and the
kind `kd` of its branch states. -/
def program (tg kd : ℕ) : Code .standard 40 := ram[
  zero ← #0; one ← #1; len ← *pbs;
  if len = zero then [
    eN ← dg; eFr ← frontier; ⟪nilCode⟫; node ← eRes; frontier ← eFr;
    res ← frontier; *res ← one; t ← res + one; *t ← node; t ← t + one; frontier ← t ]
  else [
    t ← pbs + one; c0 ← *t;
    rq ← frontier; u ← *pq; *rq ← u;
    t ← rq + one; s ← pq + one; u ← *s; *t ← u;
    t ← t + one; s ← s + one; u ← *s; *t ← u;
    t ← t + one; *t ← c0;
    fr ← t + one; ctg ← #tg; *fr ← ctg;
    t ← fr + one; ckd ← #kd; *t ← ckd;
    t ← t + one; *t ← pq;
    t ← t + one; *t ← pbs;
    t ← t + one; *t ← zero;
    t ← t + one; *t ← zero;
    t ← t + one; *t ← zero;
    t ← t + one; *t ← zero;
    res ← t + one; *res ← zero;
    t ← res + one; *t ← rq;
    t ← t + one; *t ← fr;
    t ← t + one; frontier ← t ] ]

/-- The instruction bound for the ground set `M`. -/
def time (M : ℕ) : ℕ := MergeNilW.time M + 60

/-- The cells used above the frontier for the ground set `M`. -/
def alloc (M : ℕ) : ℕ := M + 21

theorem time_mono {M M' : ℕ} (h : M ≤ M') : time M ≤ time M' := by
  unfold time MergeNilW.time PermOne.time
  omega

theorem alloc_mono {M M' : ℕ} (h : M ≤ M') : alloc M ≤ alloc M' := by
  unfold alloc
  omega

variable {O : MembershipOracle}

set_option maxHeartbeats 4000000 in
/-- **The first transition of the branch loop on the word RAM** (refines `branchStart`). With a
request `r` at `pq` (`CoReqAt`), its branches `bs` at `pbs` (`LCosetListAt`) and `r.deg` in `dg`,
all below the frontier `f`, `tg`, `kd` and `f + alloc r.deg` fitting a word, the program writes the
outcome record of `branchStart O r bs` (`GYieldAt`, states as `BranchFrameAt O tg kd`) at the address
in `res`, within `time r.deg` instructions; the frontier ends in `[f, f + alloc r.deg]`, memory below
`f` and the inputs are unchanged. -/
theorem exec (tg kd : ℕ) {w : ℕ} (x : Data 40) {f : ℕ} {r : Req} {bs : List (LCoset r.deg)}
    (hf : x.regs frontier = f) (hdg : x.regs dg = r.deg)
    (hq : CoReqAt w x.mem (x.regs pq) r f) (hbs : LCosetListAt w x.mem (x.regs pbs) bs f)
    (htg : Fits w tg) (hkd : Fits w kd) (hfit : Fits w (f + alloc r.deg)) :
    ∃ y, ExecWithin w (program tg kd) x y (time r.deg) ∧
      GYieldAt coRep (branchRep O tg kd) w y.mem (y.regs res) (branchStart O r bs)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc r.deg ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq ∧ y.regs pbs = x.regs pbs ∧ y.regs dg = x.regs dg := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ p, x.regs pbs = p := ⟨_, rfl⟩
  rw [hP] at hq
  rw [hB] at hbs
  have hPf := hq.lt
  have hBf := hbs.1
  have hlen := hbs.2.1
  have hal : alloc r.deg = r.deg + 21 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fB : Fits w (B + 1) := hfit.of_le (by omega)
  have fP : Fits w (P + 2) := hfit.of_le (by omega)
  unfold program
  cases bs with
  | nil =>
    have hlen0 : x.mem B = 0 := hlen
    wram_exec [hB, hlen0, hdg, hf]
    refine WP.name fun z₁ hz₁ => ?_
    wram_call (MergeNilW.exec (z₁.comap ebank) (N := r.deg) (f := f)
        (by show z₁.regs eFr = f; subst hz₁; wram_simp [hf])
        (by show z₁.regs eN = r.deg; subst hz₁; wram_simp [hdg])
        (hfit.of_le (by unfold MergeNilW.alloc; omega)))
      renamed ebank_injective with u₁ ⟨⟨hres₁, hout₁, hfr₁, hmem₁, -⟩, hframe₁⟩
    have k₁ : ∀ i : Fin 40, i.val < 20 → u₁.regs i = z₁.regs i :=
      fun i hi => hframe₁ i fun j => ebank_ne j i hi
    have u₁pq : u₁.regs pq = P := by rw [k₁ pq (by decide)]; subst hz₁; wram_simp [hP]
    have u₁pbs : u₁.regs pbs = B := by rw [k₁ pbs (by decide)]; subst hz₁; wram_simp [hB]
    have u₁dg : u₁.regs dg = r.deg := by rw [k₁ dg (by decide)]; subst hz₁; wram_simp [hdg]
    have u₁one : u₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hz₁; wram_simp
    have hout₁' : LCosetAt w u₁.mem (u₁.regs eRes) ((1, []) : LCoset r.deg) (u₁.regs eFr) :=
      hout₁
    have hfr₁' : u₁.regs eFr = f + MergeNilW.alloc r.deg := hfr₁
    have hres₁' : f ≤ u₁.regs eRes := hres₁
    have hres₁'' : u₁.regs eRes < u₁.regs eFr := by have := hout₁'.1; omega
    have hNA : MergeNilW.alloc r.deg = r.deg + 5 := rfl
    have f2 : Fits w (f + MergeNilW.alloc r.deg + 1) := hfit.of_le (by omega)
    have f3 : Fits w (f + MergeNilW.alloc r.deg + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hfr₁', u₁one]
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => ?_, by wram_simp [u₁pq]; exact hP.symm, by wram_simp [u₁pbs]; exact hB.symm,
      by wram_simp [u₁dg]; exact hdg.symm⟩
    · refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
      wram_simp
      show LCosetAt w _ _ ((1, []) : LCoset r.deg) _
      refine (hout₁'.mono_mem fun c hc => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · wram_simp
      rw [hmem₁ c hc]
      subst hz₁
      rfl
  | cons c cs =>
    have hlenc : x.mem B = cs.length + 1 := by rw [hlen]; rfl
    have hc0 : LCosetAt w x.mem (x.mem (B + 1)) c f := by
      have := hbs.2.2 0 (by simp)
      simpa using this
    obtain ⟨C0, hC0⟩ : ∃ p, x.mem (B + 1) = p := ⟨_, rfl⟩
    rw [hC0] at hc0
    have hne : ¬cs.length + 1 = 0 := by omega
    have fF : Fits w (f + 15) := hfit.of_le (by omega)
    have htg' : Fits w tg := htg
    have hkd' : Fits w kd := hkd
    wram_exec [hB, hlenc, hne, hC0, hP, hf]
    have hqy : ∀ m' : ℕ → ℕ, (∀ a < f, m' a = x.mem a) → CoReqAt w m' P r (f + 15) := fun m' hm =>
      (hq.mono_mem hm).mono (by omega)
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp, by wram_simp [hP], by wram_simp [hB], by wram_simp⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · -- the request of the first branch
      refine CoReqAt.withD (q := P) (hqy _ fun a ha => by wram_simp) (by wram_simp; omega)
        (by wram_simp) (by wram_simp) (by wram_simp) ?_
      wram_simp
      exact (hc0.mono_mem fun a ha => by sw19co_upd).mono (by omega)
    · -- the state `⟨r, bs, 0, []⟩`
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, ?_, by wram_simp, by simp,
        fun h => absurd rfl h, trivial, by wram_simp; rfl⟩
      · wram_simp
        exact hqy _ fun a ha => by sw19co_upd
      · wram_simp
        exact (hbs.mono_mem fun a ha => by sw19co_upd).mono (by omega)

/-- `BranchStartW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (tg kd : ℕ) {r' w : ℕ} (g : Fin 40 → Fin r') (hg : g.Injective) (x : Data r')
    {f : ℕ} {r : Req} {bs : List (LCoset r.deg)} (hf : x.regs (g frontier) = f)
    (hdg : x.regs (g dg) = r.deg) (hq : CoReqAt w x.mem (x.regs (g pq)) r f)
    (hbs : LCosetListAt w x.mem (x.regs (g pbs)) bs f) (htg : Fits w tg) (hkd : Fits w kd)
    (hfit : Fits w (f + alloc r.deg)) :
    ∃ y, ExecWithin w ((program tg kd).rename g) x y (time r.deg) ∧
      GYieldAt coRep (branchRep O tg kd) w y.mem (y.regs (g res)) (branchStart O r bs)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc r.deg ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g pbs) = x.regs (g pbs) ∧ y.regs (g dg) = x.regs (g dg) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (O := O) tg kd (x.comap g) hf hdg hq hbs htg hkd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end BranchStartW

/-- **The first transition of the loop of procedure `i`**: its outcome is one of the loop of
procedure `i` (`branchRankRep`) when the request has rank `i`. -/
theorem gYieldAt_branchStart_rank {O : MembershipOracle} {tg kd i : ℕ} {r : Req}
    {bs : List (LCoset r.deg)} (hri : r.rank = i) {w : ℕ} {m : ℕ → ℕ} {p f : ℕ}
    (h : GYieldAt coRep (branchRep O tg kd) w m p (branchStart O r bs) f) :
    GYieldAt coRep (branchRankRep O tg kd i) w m p (branchStart O r bs) f := by
  cases bs with
  | nil => exact h
  | cons c cs => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hri, rfl⟩

end ShortestVectorLIP.WordRAM.SW19W
