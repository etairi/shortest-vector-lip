import ShortestVectorLIP.WordRAM.Bab16.WStep

/-!
# [Bab16], route A, stage 2: the dispatch loop of the abstract machine

The word-RAM program runs the abstract machine of `ShortestVectorLIP/WordRAM/Bab16/AM.lean` by a
fixed loop (`docs/notes/Bab16-comp-handoff.md`, §3): while the label in `pcR` is below the halting
label in `hltR`, it runs the code of the instruction at that label (`amLoop`). The instruction is
selected by a balanced binary tree of comparisons of `pcR` with constants (`dispatch tbl lo k`,
by recursion on its depth `k`, with the leaves `instrCode (tbl L)` for `lo ≤ L < lo + 2 ^ k`).

* `dispatch_spec`: for `lo ≤ pc < lo + 2 ^ k`, the tree runs as the code of the instruction at
  `pc`, with `3 k` more instructions; only the dispatch register `tD` differs on entry
  (`AgreeD`).
* `amLoop_sim`: **the main loop**, for every table: a run of the abstract machine of weight `W`
  ending at the halting label is simulated by the loop within `loopTime K k B W` instructions,
  where `K` bounds the static constants of the table, `2 ^ k` exceeds the halting label and every
  natural number and length of the first configuration is below `2 ^ B`.

All theorems are generic in the table; the compiled program `babAM` is never evaluated. No
numbered lemma of the paper corresponds to this file; it serves the removal of the cited
algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### Dispatch -/

/-- **The dispatch tree** of depth `k` from the label `lo`: the code of the instruction at the
label in `pcR`, for labels in `[lo, lo + 2 ^ k)`. -/
def dispatch (tbl : ℕ → Bab16.Instr) : ℕ → ℕ → Code .standard R
  | lo, 0 => instrCode (tbl lo)
  | lo, k + 1 => .seq (.op (.const tD (lo + 2 ^ k)))
      (.branch (.lt pcR tD) (dispatch tbl lo k) (dispatch tbl (lo + 2 ^ k) k))

/-- `x'` agrees with `x` except possibly at the dispatch register `tD`. -/
def AgreeD (x x' : Data R) : Prop := x'.mem = x.mem ∧ ∀ j : Fin R, j ≠ tD → x'.regs j = x.regs j

theorem AgreeD.refl (x : Data R) : AgreeD x x := ⟨rfl, fun _ _ => rfl⟩

theorem AgreeD.trans {x y z : Data R} (h : AgreeD x y) (h' : AgreeD y z) : AgreeD x z :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

theorem AgreeD.set (x : Data R) (v : ℕ) : AgreeD x (x.set tD v) :=
  ⟨rfl, fun j hj => by simp only [Data.set_regs]; rw [Function.update_of_ne hj]⟩

theorem AgreeD.cfgRep {w : ℕ} {x x' : Data R} (h : AgreeD x x') {c : Cfg} (hc : CfgRep w x c) :
    CfgRep w x' c := by
  obtain ⟨hp, he, ha, hs⟩ := hc
  rw [← h.2 pcR (by decide)] at hp
  rw [← h.1, ← h.2 frontier (by decide), ← h.2 envR (by decide)] at he
  rw [← h.1, ← h.2 frontier (by decide), ← h.2 accR (by decide)] at ha
  rw [← h.1, ← h.2 frontier (by decide), ← h.2 stkR (by decide)] at hs
  exact ⟨hp, he, ha, hs⟩

theorem AgreeD.glob {w : ℕ} {x x' : Data R} (h : AgreeD x x') (hg : Glob w x) : Glob w x' := by
  obtain ⟨hb, ho, hz, hf⟩ := hg
  exact ⟨by rw [h.2 beta (by decide), hb], by rw [h.2 one (by decide), ho],
    by rw [h.2 zero (by decide), hz], by rw [h.2 frontier (by decide)]; exact hf⟩

theorem AgreeD.growsS {x x' y : Data R} {T : ℕ} (h : AgreeD x x') (hg : GrowsS x' y T) :
    GrowsS x y T := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have hf := h.2 frontier (by decide)
  refine ⟨by omega, by omega, fun a ha => by rw [h3 a (by omega), h.1], fun j hj => ?_⟩
  rw [h4 j hj, h.2 j (keepS_ne hj tD)]

/-- **The dispatch tree runs the instruction at the label.** If the code of the instruction at
`pc` leads every `x'` that agrees with `x` outside `tD` to some `y` with `P y` within `T`
instructions, then so does the dispatch tree from `x`, within `T + 3 k`, for `lo ≤ pc < lo + 2^k`
and a fitting `lo + 2 ^ k`. -/
theorem dispatch_spec {w : ℕ} {tbl : ℕ → Bab16.Instr} {P : Data R → Prop} {T pc : ℕ} :
    ∀ (k lo : ℕ) (x : Data R), x.regs pcR = pc → lo ≤ pc → pc < lo + 2 ^ k →
      Fits w (lo + 2 ^ k) →
      (∀ x', AgreeD x x' → ∃ y, ExecWithin w (instrCode (tbl pc)) x' y T ∧ P y) →
      ∃ y, ExecWithin w (dispatch tbl lo k) x y (T + 3 * k) ∧ P y
  | 0, lo, x, _, hlo, hhi, _, H => by
    have hpc : pc = lo := by rw [Nat.pow_zero] at hhi; omega
    subst hpc
    obtain ⟨y, hy, hP⟩ := H x (AgreeD.refl x)
    exact ⟨y, hy.mono (by omega), hP⟩
  | k + 1, lo, x, hx, hlo, hhi, hfit, H => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have h₀ : ExecWithin w (.op (.const tD (lo + 2 ^ k)) : Code .standard R) x
        (x.set tD (lo + 2 ^ k)) 1 :=
      ExecWithin.const (hfit.of_le (by omega))
    have hx₁ : (x.set tD (lo + 2 ^ k)).regs pcR = pc := by
      simp only [Data.set_regs]
      rw [Function.update_of_ne (by decide)]
      exact hx
    have H₁ : ∀ x', AgreeD (x.set tD (lo + 2 ^ k)) x' →
        ∃ y, ExecWithin w (instrCode (tbl pc)) x' y T ∧ P y :=
      fun x' h' => H x' ((AgreeD.set x _).trans h')
    by_cases hc : pc < lo + 2 ^ k
    · obtain ⟨y, hy, hP⟩ := dispatch_spec k lo _ hx₁ hlo hc (hfit.of_le (by omega)) H₁
      have hcond : (Cond.lt pcR tD).Holds (x.set tD (lo + 2 ^ k)) := by
        rw [Cond.holds_lt, hx₁]
        simp only [Data.set_regs, Function.update_self]
        exact hc
      refine ⟨y, (h₀.seq (ExecWithin.branch_pos hcond hy)).mono (by omega), hP⟩
    · obtain ⟨y, hy, hP⟩ := dispatch_spec k (lo + 2 ^ k) _ hx₁ (by omega) (by omega)
        (hfit.of_le (by omega)) H₁
      have hcond : ¬(Cond.lt pcR tD).Holds (x.set tD (lo + 2 ^ k)) := by
        rw [Cond.holds_lt, hx₁]
        simp only [Data.set_regs, Function.update_self]
        exact hc
      refine ⟨y, (h₀.seq (ExecWithin.branch_neg hcond hy)).mono (by omega), hP⟩

/-! ### The main loop -/

/-- **The main loop** on the table `tbl`, with a dispatch tree of depth `k`: while the label in
`pcR` is below the halting label in `hltR`, run the instruction at the label. -/
def amLoop (tbl : ℕ → Bab16.Instr) (k : ℕ) : Code .standard R :=
  .loop (.lt pcR hltR) (dispatch tbl 0 k)

/-- The instruction bound of the main loop for a run of weight `W`: static constants at most `K`,
a dispatch tree of depth `k`, and every natural number and length of the first configuration
below `2 ^ B`. -/
def loopTime (K k B W : ℕ) : ℕ := W * (100 * (B + W + 1) + 8 * K + 3 * k + 242) + 2

theorem loopTime_step {K k B wt W : ℕ} (hwt : 1 ≤ wt) :
    stepTime K B wt + 3 * k + 2 + loopTime K k (B + wt) W ≤ loopTime K k B (wt + W) := by
  unfold loopTime stepTime primTime
  have h1 : 8 * K + 3 * k + 242 ≤ wt * (8 * K + 3 * k + 242) := Nat.le_mul_of_pos_left _ hwt
  have h2 : 100 * wt * (B + 1) ≤ wt * (100 * (B + (wt + W) + 1)) :=
    calc 100 * wt * (B + 1) = wt * (100 * (B + 1)) := by ring
      _ ≤ wt * (100 * (B + (wt + W) + 1)) := Nat.mul_le_mul_left wt (by omega)
  have e : (wt + W) * (100 * (B + (wt + W) + 1) + 8 * K + 3 * k + 242) =
      wt * (100 * (B + (wt + W) + 1)) + wt * (8 * K + 3 * k + 242) +
        W * (100 * (B + wt + W + 1) + 8 * K + 3 * k + 242) := by ring
  rw [e]
  omega

/-- **The main loop simulates a run.** For a table whose every non-`halt` label is below `hlt`
(held in `hltR`), with `hlt < 2 ^ k`, static constants at most `K` and literals below `2 ^ B₀`:
a run of weight `W` from `c` to a configuration `c'` at the label `hlt` is simulated by `amLoop`
from data representing `c` to data representing `c'`, within `loopTime K k B W` instructions, if
every number and length of `c` is below `2 ^ B` (`B₀ ≤ B`) and the frontier plus that bound
fits a word. -/
theorem amLoop_sim {tbl : ℕ → Bab16.Instr} {hlt K k B₀ w : ℕ} (hw : 2 ≤ w)
    (hhalt : ∀ L, tbl L ≠ .halt → L < hlt) (hk : hlt < 2 ^ k) (hK : ∀ L, instrK (tbl L) ≤ K)
    (hlit : ∀ L, instrLit (tbl L) < 2 ^ B₀) (hfk : Fits w (2 ^ k))
    {c c' : Cfg} {W : ℕ} (hs : Steps tbl c c' W) (hc' : c'.pc = hlt) :
    ∀ (B : ℕ) (x : Data R), B₀ ≤ B → CfgRep w x c → Glob w x → CfgBnd B c →
      x.regs hltR = hlt → Fits w (x.regs frontier + loopTime K k B W) →
      ∃ y, ExecWithin w (amLoop tbl k) x y (loopTime K k B W) ∧
        GrowsS x y (loopTime K k B W) ∧ CfgRep w y c' := by
  induction hs with
  | refl c =>
    intro B x _ hx _ _ hh _
    have hcond : ¬(Cond.lt pcR hltR).Holds x := by
      rw [Cond.holds_lt, hh, hx.1, hc']
      exact Nat.lt_irrefl _
    have h2 : 2 ≤ loopTime K k B 0 := by unfold loopTime; omega
    exact ⟨x, (ExecWithin.loop_exit hcond).mono h2,
      ⟨le_rfl, Nat.le_add_right _ _, fun _ _ => rfl, fun _ _ => rfl⟩, hx⟩
  | @step c c₁ c₂ wt W' hstep _ ih =>
    intro B x hB hx hg hb hh hfit
    have hwt := hstep.one_le_weight
    have hT := loopTime_step (K := K) (k := k) (B := B) (W := W') hwt
    have hpc : c.pc < hlt := hhalt _ hstep.not_halt
    have hcond : (Cond.lt pcR hltR).Holds x := by
      rw [Cond.holds_lt, hh, hx.1]
      exact hpc
    obtain ⟨y, hy, hgy, hcy⟩ := dispatch_spec (P := fun y => GrowsS x y (stepTime K B wt) ∧
        CfgRep w y c₁) (T := stepTime K B wt) (tbl := tbl) k 0 x hx.1 (Nat.zero_le _)
      (by omega) (by rw [Nat.zero_add]; exact hfk) (fun x' hx' => by
        have hf' : x'.regs frontier = x.regs frontier := hx'.2 frontier (by decide)
        obtain ⟨y, hy, hgy, hcy⟩ := step_sim hstep hw (hx'.cfgRep hx) (hx'.glob hg) hb (hK _)
          (by rw [hf']; exact hfit.of_le (by omega))
        exact ⟨y, hy, hx'.growsS hgy, hcy⟩)
    have hb₁ : CfgBnd (B + wt) c₁ :=
      (hstep.bnd hb ((hlit _).trans_le (Nat.pow_le_pow_right (by norm_num) hB))).mono
        (by omega)
    have hhy : y.regs hltR = hlt := by rw [hgy.2.2.2 hltR (by decide), hh]
    have hfy : Fits w (y.regs frontier + loopTime K k (B + wt) W') :=
      hfit.of_le (by have := hgy.2.1; omega)
    obtain ⟨z, hz, hgz, hcz⟩ := ih hc' (B + wt) y (by omega) hcy (hgy.glob hg) hb₁ hhy hfy
    exact ⟨z, (ExecWithin.loop_iter hcond hy hz).mono (by omega),
      (hgy.trans hgz).mono (by omega), hcz⟩

/-! ### Tables of compiled programs -/

/-- In the table of a program whose last instruction is at `hlt`, every label of an instruction
other than `halt` is below `hlt`, provided the instruction at `hlt` is `halt`. -/
theorem amTable_lt_of_ne_halt {code : List Bab16.Instr} {hlt : ℕ}
    (hlen : code.length = hlt + 1) (hh : amTable code hlt = .halt) (L : ℕ)
    (hL : amTable code L ≠ .halt) : L < hlt := by
  by_contra hc
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with h | h
  · subst h
    exact hL hh
  · apply hL
    unfold amTable
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

end ShortestVectorLIP.WordRAM.Bab16
