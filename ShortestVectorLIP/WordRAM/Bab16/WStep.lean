import ShortestVectorLIP.WordRAM.Bab16.WPrim

/-!
# [Bab16], route A, stage 2: one step of the abstract machine on the word RAM

`instrCode ins` is the word-RAM code of the abstract-machine instruction `ins`
(`ShortestVectorLIP/WordRAM/Bab16/AM.lean`), and `step_sim` the per-step refinement
(`docs/notes/Bab16-comp-handoff.md`, §3): if the data `x` represents the configuration `c`
(`CfgRep`) and `c` steps to `c'` with weight `wt`, then the code of the instruction at `c.pc` leads
`x` to data representing `c'`, within `stepTime K B wt` instructions, where every natural number
and length of `c` is below `2 ^ B` and `K` bounds the static constants of the instruction
(`instrK`). Allocation is at the frontier only; the registers of `keepS` are kept (`GrowsS`). No
numbered lemma of the paper corresponds to this file; it serves the removal of the cited
algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### Static bounds and time -/

/-- The size of the default value of the result type of a primitive instruction. -/
def instrDT : Bab16.Instr → ℕ
  | .prim (t := t) _ _ _ => dtime t
  | _ => 0

/-- The static constants of an instruction: indices, drop counts, labels, the literal and the
default size. -/
def instrK (ins : Bab16.Instr) : ℕ :=
  instrIdx ins + instrPop ins + instrLabel ins + instrLit ins + instrDT ins

/-- The instruction bound of a step of weight `wt`. -/
def stepTime (K B wt : ℕ) : ℕ := primTime K B wt + 7 * K + 40

/-- The registers every step keeps. -/
def keepS : List (Fin R) := [beta, half, hltR, inA, inB, flag, one, zero]

/-- **`y` grows `x` within `T`, for a step**: as `Grows`, but the label, environment and stack
registers may change. -/
def GrowsS (x y : Data R) (T : ℕ) : Prop :=
  x.regs frontier ≤ y.regs frontier ∧ y.regs frontier ≤ x.regs frontier + T ∧
    (∀ a < x.regs frontier, y.mem a = x.mem a) ∧ ∀ j ∈ keepS, y.regs j = x.regs j

theorem keepS_spec : ∀ j ∈ keepS, 21 ≤ j.val ∧ j.val < 31 ∧ j ≠ a0 ∧ j ≠ a1 := by decide

/-- A kept register differs from the label, environment, accumulator, stack and frontier
registers, the arguments and all scratch registers. -/
theorem keepS_ne {j : Fin R} (hj : j ∈ keepS) (k : Fin R)
    (hk : k.val < 21 ∨ 31 ≤ k.val ∨ k = a0 ∨ k = a1 := by decide) : j ≠ k := by
  obtain ⟨h1, h2, h3, h4⟩ := keepS_spec j hj
  rintro rfl
  rcases hk with hk | hk | hk | hk
  · omega
  · omega
  · exact h3 hk
  · exact h4 hk

theorem GrowsS.mono {x y : Data R} {T T' : ℕ} (h : GrowsS x y T) (hT : T ≤ T') : GrowsS x y T' :=
  ⟨h.1, by have := h.2.1; omega, h.2.2.1, h.2.2.2⟩

theorem GrowsS.glob {w : ℕ} {x y : Data R} {T : ℕ} (h : GrowsS x y T) (hx : Glob w x) :
    Glob w y := by
  obtain ⟨hb, ho, hz, hf⟩ := hx
  exact ⟨by rw [h.2.2.2 beta (by decide), hb], by rw [h.2.2.2 one (by decide), ho],
    by rw [h.2.2.2 zero (by decide), hz], by have := h.1; omega⟩

/-! ### The code of an instruction -/

/-- **The code of an abstract-machine instruction.** -/
def instrCode : Bab16.Instr → Code .standard R
  | .mov i l => .seq (loadArg i accR) ram[ pcR ← #l ]
  | .push l => ram[
      t2 ← frontier; *t2 ← accR; t3 ← t2 + one; *t3 ← envR; envR ← t2; frontier ← t3 + one;
      pcR ← #l ]
  | .pop n l => .seq (walkN n) ram[ envR ← t0; pcR ← #l ]
  | .prim p is l => .seq (loadArgs is) (.seq (primCode p) ram[ pcR ← #l ])
  | .ite i lt lf => .seq (loadArg i t2) ram[ if t2 = one then [ pcR ← #lt ] else [ pcR ← #lf ] ]
  | .caseOpt i ln ls => .seq (loadArg i t2) ram[
      t3 ← *t2;
      if t3 = zero then [ pcR ← #ln ] else [
        t4 ← t2 + one; t4 ← *t4; t5 ← frontier; *t5 ← t4; t6 ← t5 + one; *t6 ← envR;
        envR ← t5; frontier ← t6 + one; pcR ← #ls ] ]
  | .caseList i ln lc => .seq (loadArg i t2) ram[
      t3 ← *t2;
      if t3 = zero then [ pcR ← #ln ] else [
        t4 ← t2 + one; t4 ← *t4; t5 ← t2 + one; t5 ← t5 + one; t5 ← *t5;
        t6 ← frontier; *t6 ← t4; t7 ← t6 + one; *t7 ← envR;
        t7 ← t7 + one; *t7 ← t5; t8 ← t7 + one; *t8 ← t6;
        envR ← t7; frontier ← t8 + one; pcR ← #lc ] ]
  | .foldStep lb le => ram[
      t2 ← *envR; t3 ← *t2; t9 ← envR + one;
      if t3 = zero then [ envR ← *t9; pcR ← #le ] else [
        t4 ← t2 + one; t4 ← *t4; t5 ← t2 + one; t5 ← t5 + one; t5 ← *t5; t9 ← *t9;
        t6 ← frontier; *t6 ← t5; t7 ← t6 + one; *t7 ← t9;
        t7 ← t7 + one; *t7 ← accR; t8 ← t7 + one; *t8 ← t6;
        t8 ← t8 + one; *t8 ← t4; t0 ← t8 + one; *t0 ← t7;
        envR ← t8; frontier ← t0 + one; pcR ← #lb ] ]
  | .loopEnd lb le => ram[
      t3 ← *accR; t4 ← envR + one;
      if t3 = zero then [ accR ← *envR; envR ← *t4; pcR ← #le ]
      else [ t5 ← accR + one; accR ← *t5; envR ← *t4; pcR ← #lb ] ]
  | .call i lb lr => .seq (loadArg i t2) ram[
      t5 ← frontier; *t5 ← t2; t6 ← t5 + one; *t6 ← zero; t6 ← t6 + one; t3 ← #lr; *t6 ← t3;
      t7 ← t6 + one; *t7 ← envR; t7 ← t7 + one; *t7 ← stkR; stkR ← t6; envR ← t5;
      frontier ← t7 + one; pcR ← #lb ]
  | .ret => ram[ t2 ← stkR; pcR ← *t2; t3 ← t2 + one; envR ← *t3; t3 ← t3 + one; stkR ← *t3 ]
  | .halt => ram[ t2 ← zero ]

/-! ### Data instructions of the environment -/

theorem mov_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc i l : ℕ} {env : List AMVal} {acc v : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some v) (hl : Fits w l) :
    ∃ y, ExecWithin w (instrCode (.mov i l)) x y (3 * i + 3) ∧ GrowsS x y 0 ∧
      CfgRep w y ⟨l, env, v, stk⟩ := by
  obtain ⟨-, he, -, hs⟩ := hx
  obtain ⟨y, hy, hym, hyv, hyr⟩ := loadArg_spec (d := accR) hg hfit he hv
  have hc : ExecWithin w (ram[ pcR ← #l ] : Code .standard R) y (y.set pcR l) 1 :=
    ExecWithin.const hl
  have hf : y.regs frontier = x.regs frontier := hyr _ (by decide) (by decide) (by decide)
  refine ⟨_, (hy.seq hc).mono (by omega), ⟨by wfin [hf], by wfin [hf],
    fun a _ => by wram_simp [hym], fun j hj => ?_⟩, ?_⟩
  · have e1 := keepS_ne hj pcR
    have e2 := keepS_ne hj t0
    have e3 := keepS_ne hj t1
    have e4 := keepS_ne hj accR
    wram_simp [hyr j e2 e3 e4]
  · refine ⟨by wram_simp, ?_, ?_, ?_⟩
    · wram_simp [hf, hym, hyr envR (by decide) (by decide) (by decide)]
      exact he
    · wram_simp [hf, hym]
      exact hyv
    · wram_simp [hf, hym, hyr stkR (by decide) (by decide) (by decide)]
      exact hs

theorem push_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier + 2))
    {pc l : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hl : Fits w l) :
    ∃ y, ExecWithin w (instrCode (.push l)) x y 7 ∧ GrowsS x y 2 ∧
      CfgRep w y ⟨l, acc :: env, acc, stk⟩ := by
  obtain ⟨-, he, ha, hs⟩ := hx
  obtain ⟨-, ho, -, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at he ha hs hfit hf0
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold instrCode
  wram_exec [hf, ho]
  have hm : ∀ q < f, Function.update (Function.update x.mem f (x.regs accR)) (f + 1)
      (x.regs envR) q = x.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨⟨by wfin [hf], by wfin [hf], fun a ha => by wram_simp [hf] at ha ⊢, fun j hj => ?_⟩, ?_⟩
  · have e1 := keepS_ne hj pcR
    have e2 := keepS_ne hj t2
    have e3 := keepS_ne hj t3
    have e4 := keepS_ne hj envR
    have e5 := keepS_ne hj frontier
    wram_simp
  · refine ⟨by wram_simp, ?_, ?_, ?_⟩
    · wram_simp
      refine ⟨hf0, by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact ValAt.mono hm (by omega) _ _ _ ha
      · rw [Function.update_self]
        exact EnvRep.mono hm (by omega) _ _ he
    · wram_simp
      exact ValAt.mono hm (by omega) _ _ _ ha
    · wram_simp
      exact StkRep.mono hm (by omega) _ _ hs

theorem pop_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc n l : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hl : Fits w l) :
    ∃ y, ExecWithin w (instrCode (.pop n l)) x y (3 * n + 3) ∧ GrowsS x y 0 ∧
      CfgRep w y ⟨l, env.drop n, acc, stk⟩ := by
  obtain ⟨-, he, ha, hs⟩ := hx
  obtain ⟨y, hy, hym, hye, hyr⟩ := walkN_spec hg hfit he n
  have hc : ExecWithin w (ram[ envR ← t0; pcR ← #l ] : Code .standard R) y
      ((y.set envR (y.regs t0)).set pcR l) 2 := by
    wram_exec
  have hf : y.regs frontier = x.regs frontier := hyr _ (by decide) (by decide)
  refine ⟨_, (hy.seq hc).mono (by omega), ⟨by wfin [hf], by wfin [hf],
    fun a _ => by wram_simp [hym], fun j hj => ?_⟩, ?_⟩
  · have e1 := keepS_ne hj pcR
    have e2 := keepS_ne hj t0
    have e3 := keepS_ne hj t1
    have e4 := keepS_ne hj envR
    wram_simp [hyr j e2 e3]
  · refine ⟨by wram_simp, ?_, ?_, ?_⟩
    · wram_simp [hf, hym]
      exact hye
    · wram_simp [hf, hym, hyr accR (by decide) (by decide)]
      exact ha
    · wram_simp [hf, hym, hyr stkR (by decide) (by decide)]
      exact hs

theorem ite_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc i lt lf : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)} {b : Bool}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some ⟨.bool, b⟩) (hlt : Fits w lt)
    (hlf : Fits w lf) :
    ∃ y, ExecWithin w (instrCode (.ite i lt lf)) x y (3 * i + 5) ∧ GrowsS x y 0 ∧
      CfgRep w y ⟨if b then lt else lf, env, acc, stk⟩ := by
  obtain ⟨-, he, ha, hs⟩ := hx
  obtain ⟨y, hy, hym, hyv, hyr⟩ := loadArg_spec (d := t2) hg hfit he hv
  change y.regs t2 = b.toNat at hyv
  have hf : y.regs frontier = x.regs frontier := hyr _ (by decide) (by decide) (by decide)
  have ho : y.regs one = 1 := by rw [hyr one (by decide) (by decide) (by decide), hg.2.1]
  have hc : ∃ z, ExecWithin w (ram[ if t2 = one then [ pcR ← #lt ] else [ pcR ← #lf ] ] :
      Code .standard R) y z 3 ∧ z = y.set pcR (if b then lt else lf) := by
    cases b <;> wram_exec [hyv, ho, Bool.toNat_false, Bool.toNat_true] <;> simp
  obtain ⟨z, hz, rfl⟩ := hc
  refine ⟨_, (hy.seq hz).mono (by omega), ⟨by wfin [hf], by wfin [hf],
    fun a _ => by wram_simp [hym], fun j hj => ?_⟩, ?_⟩
  · have e1 := keepS_ne hj pcR
    have e2 := keepS_ne hj t0
    have e3 := keepS_ne hj t1
    have e4 := keepS_ne hj t2
    wram_simp [hyr j e2 e3 e4]
  · refine ⟨by wram_simp, ?_, ?_, ?_⟩
    · wram_simp [hf, hym, hyr envR (by decide) (by decide) (by decide)]
      exact he
    · wram_simp [hf, hym, hyr accR (by decide) (by decide) (by decide)]
      exact ha
    · wram_simp [hf, hym, hyr stkR (by decide) (by decide) (by decide)]
      exact hs

/-! ### Combinators -/

theorem GrowsS.trans {x y z : Data R} {T T' : ℕ} (h : GrowsS x y T) (h' : GrowsS y z T') :
    GrowsS x z (T + T') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨by omega, by omega, fun a ha => ?_, fun j hj => ?_⟩
  · rw [h3' a (by omega), h3 a ha]
  · rw [h4' j hj, h4 j hj]

theorem seq_sim {w T₁ T₂ U₁ U₂ : ℕ} {c₁ c₂ : Code .standard R} {x y : Data R}
    {P : Data R → Prop} (h₁ : ExecWithin w c₁ x y T₁) (hg₁ : GrowsS x y U₁)
    (h₂ : ∃ z, ExecWithin w c₂ y z T₂ ∧ GrowsS y z U₂ ∧ P z) :
    ∃ z, ExecWithin w (.seq c₁ c₂) x z (T₁ + T₂) ∧ GrowsS x z (U₁ + U₂) ∧ P z :=
  let ⟨z, hz, hgz, hP⟩ := h₂
  ⟨z, h₁.seq hz, hg₁.trans hgz, hP⟩

/-- Every kept register differs from the registers an instruction writes. -/
macro "keepS_tac" : tactic => `(tactic| (
  intro j hj
  have := keepS_ne hj pcR; have := keepS_ne hj envR; have := keepS_ne hj accR
  have := keepS_ne hj stkR; have := keepS_ne hj frontier; have := keepS_ne hj t0
  have := keepS_ne hj t1; have := keepS_ne hj t2; have := keepS_ne hj t3
  have := keepS_ne hj t4; have := keepS_ne hj t5; have := keepS_ne hj t6
  have := keepS_ne hj t7; have := keepS_ne hj t8; have := keepS_ne hj t9
  wram_simp))

/-- Loading an argument keeps the configuration. -/
theorem loadArg_cfg {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {c : Cfg} (hx : CfgRep w x c) {i : ℕ} {v : AMVal} (hv : c.env[i]? = some v) :
    ∃ y, ExecWithin w (loadArg i t2) x y (3 * i + 2) ∧ GrowsS x y 0 ∧ CfgRep w y c ∧
      ValAt w y.mem (y.regs frontier) v.1 v.2 (y.regs t2) ∧ Glob w y := by
  obtain ⟨hp, he, ha, hs⟩ := hx
  obtain ⟨y, hy, hym, hyv, hyr⟩ := loadArg_spec (d := t2) hg hfit he hv
  have hf : y.regs frontier = x.regs frontier := hyr _ (by decide) (by decide) (by decide)
  have hgr : GrowsS x y 0 := ⟨by omega, by omega, fun a _ => by rw [hym],
    fun j hj => hyr j (keepS_ne hj t0) (keepS_ne hj t1) (keepS_ne hj t2)⟩
  refine ⟨y, hy, hgr, ⟨?_, ?_, ?_, ?_⟩, by rw [hym, hf]; exact hyv, hgr.glob hg⟩
  · rw [hyr pcR (by decide) (by decide) (by decide), hp]
  · rw [hym, hf, hyr envR (by decide) (by decide) (by decide)]; exact he
  · rw [hym, hf, hyr accR (by decide) (by decide) (by decide)]; exact ha
  · rw [hym, hf, hyr stkR (by decide) (by decide) (by decide)]; exact hs

/-! ### Case analyses -/

theorem caseOpt_none_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc i ln ls : ℕ} {a : Ty} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some ⟨.option a, none⟩)
    (hl : Fits w ln) :
    ∃ y, ExecWithin w (instrCode (.caseOpt i ln ls)) x y (3 * i + 2 + 4) ∧ GrowsS x y (0 + 0) ∧
      CfgRep w y ⟨ln, env, acc, stk⟩ := by
  obtain ⟨y, hy, hgr, hcy, hyv, hgy⟩ := loadArg_cfg hg hfit hx hv
  refine seq_sim hy hgr ?_
  obtain ⟨-, -, hz, -⟩ := hgy
  obtain ⟨hp, he, ha, hs⟩ := hcy
  obtain ⟨-, h0⟩ := hyv
  wram_exec [h0, hz]
  refine ⟨⟨by wfin, by wfin, fun q _ => by wram_simp, by keepS_tac⟩, by wram_simp, ?_, ?_, ?_⟩
  · wram_simp; exact he
  · wram_simp; exact ha
  · wram_simp; exact hs

theorem caseOpt_some_sim {w : ℕ} {x : Data R} (hg : Glob w x)
    (hfit : Fits w (x.regs frontier + 2)) {pc i ln ls : ℕ} {a : Ty} {v : a.denote}
    {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some ⟨.option a, some v⟩)
    (hl : Fits w ls) :
    ∃ y, ExecWithin w (instrCode (.caseOpt i ln ls)) x y (3 * i + 2 + 12) ∧
      GrowsS x y (0 + 2) ∧ CfgRep w y ⟨ls, ⟨a, v⟩ :: env, acc, stk⟩ := by
  obtain ⟨y, hy, hgr, hcy, hyv, hgy⟩ := loadArg_cfg hg (hfit.of_le (by omega)) hx hv
  refine seq_sim hy hgr ?_
  obtain ⟨-, ho, hz, hf0⟩ := hgy
  obtain ⟨hp, he, ha, hs⟩ := hcy
  obtain ⟨f, hf⟩ : ∃ f, y.regs frontier = f := ⟨_, rfl⟩
  have hfx : y.regs frontier = x.regs frontier := hgr.1.antisymm' (by have := hgr.2.1; omega)
  rw [hf] at he ha hs hyv hfx hf0
  rw [← hfx] at hfit
  obtain ⟨hp2, h1, hval⟩ := hyv
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hp1 : Fits w (y.regs t2 + 1) := hfit.of_le (by omega)
  have hne : y.mem (y.regs t2) ≠ 0 := by rw [h1]; omega
  wram_exec [h1, hz, ho, hf]
  have hm : ∀ q < f, Function.update (Function.update y.mem f (y.mem (y.regs t2 + 1))) (f + 1)
      (y.regs envR) q = y.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨⟨by wfin [hf], by wfin [hf], fun q hq => by wram_simp [hf] at hq ⊢, by keepS_tac⟩,
    by wram_simp, ?_, ?_, ?_⟩
  · wram_simp
    refine ⟨hf0, by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact ValAt.mono hm (by omega) _ _ _ hval
    · rw [Function.update_self]
      exact EnvRep.mono hm (by omega) _ _ he
  · wram_simp
    exact ValAt.mono hm (by omega) _ _ _ ha
  · wram_simp
    exact StkRep.mono hm (by omega) _ _ hs

/-- Reads of memory updated at the frontier and above, below it. -/
macro "upd_lt" : tactic => `(tactic| (simp (disch := omega) only [Function.update_of_ne]))

/-- Reads of updated memory at written or other addresses. -/
macro "upd_rd" : tactic =>
  `(tactic| (simp (disch := omega) only [Function.update_of_ne, Function.update_self]))

theorem caseList_nil_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc i ln lc : ℕ} {a : Ty} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some ⟨.list a, []⟩) (hl : Fits w ln) :
    ∃ y, ExecWithin w (instrCode (.caseList i ln lc)) x y (3 * i + 2 + 4) ∧ GrowsS x y (0 + 0) ∧
      CfgRep w y ⟨ln, env, acc, stk⟩ := by
  obtain ⟨y, hy, hgr, hcy, hyv, hgy⟩ := loadArg_cfg hg hfit hx hv
  refine seq_sim hy hgr ?_
  obtain ⟨-, -, hz, -⟩ := hgy
  obtain ⟨hp, he, ha, hs⟩ := hcy
  obtain ⟨-, h0⟩ := hyv
  wram_exec [h0, hz]
  refine ⟨⟨by wfin, by wfin, fun q _ => by wram_simp, by keepS_tac⟩, by wram_simp, ?_, ?_, ?_⟩
  · wram_simp; exact he
  · wram_simp; exact ha
  · wram_simp; exact hs

theorem caseList_cons_sim {w : ℕ} {x : Data R} (hg : Glob w x)
    (hfit : Fits w (x.regs frontier + 4)) {pc i ln lc : ℕ} {a : Ty} {v : a.denote}
    {vs : List a.denote} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some ⟨.list a, v :: vs⟩)
    (hl : Fits w lc) :
    ∃ y, ExecWithin w (instrCode (.caseList i ln lc)) x y (3 * i + 2 + 20) ∧
      GrowsS x y (0 + 4) ∧ CfgRep w y ⟨lc, ⟨.list a, vs⟩ :: ⟨a, v⟩ :: env, acc, stk⟩ := by
  obtain ⟨y, hy, hgr, hcy, hyv, hgy⟩ := loadArg_cfg hg (hfit.of_le (by omega)) hx hv
  refine seq_sim hy hgr ?_
  obtain ⟨-, ho, hz, hf0⟩ := hgy
  obtain ⟨hp, he, ha, hs⟩ := hcy
  obtain ⟨f, hf⟩ : ∃ f, y.regs frontier = f := ⟨_, rfl⟩
  have hfx : y.regs frontier = x.regs frontier := hgr.1.antisymm' (by have := hgr.2.1; omega)
  rw [hf] at he ha hs hyv hfx hf0
  rw [← hfx] at hfit
  obtain ⟨hp3, h1, hval, hrest⟩ := hyv
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have hp1 : Fits w (y.regs t2 + 1) := hfit.of_le (by omega)
  have hp2 : Fits w (y.regs t2 + 1 + 1) := hfit.of_le (by omega)
  have hne : y.mem (y.regs t2) ≠ 0 := by rw [h1]; omega
  have hr2 : y.mem (y.regs t2 + 1 + 1) = y.mem (y.regs t2 + 2) := rfl
  wram_exec [h1, hz, ho, hf, hr2]
  refine ⟨⟨by wfin [hf], by wfin [hf], fun q hq => by wram_simp [hf] at hq ⊢, by keepS_tac⟩,
    by wram_simp, ?_, ?_, ?_⟩
  · wram_simp
    refine ⟨by omega, by omega, ?_, ?_⟩
    · upd_rd
      exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ hrest
    · upd_rd
      refine ⟨hf0, by omega, ?_, ?_⟩
      · upd_rd
        exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ hval
      · upd_rd
        exact EnvRep.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ he
  · wram_simp
    exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ ha
  · wram_simp
    exact StkRep.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ hs

/-! ### Folds and loops -/

theorem foldNil_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc lb le : ℕ} {a : Ty} {rest : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, ⟨.list a, []⟩ :: rest, acc, stk⟩) (hl : Fits w le) :
    ∃ y, ExecWithin w (instrCode (.foldStep lb le)) x y 8 ∧ GrowsS x y 0 ∧
      CfgRep w y ⟨le, rest, acc, stk⟩ := by
  obtain ⟨hp, he, ha, hs⟩ := hx
  obtain ⟨-, ho, hz, -⟩ := hg
  obtain ⟨he0, he2, hl0, hrest⟩ := he
  obtain ⟨-, h0⟩ := hl0
  have hf1 : Fits w (x.regs envR + 1) := hfit.of_le (by omega)
  unfold instrCode
  wram_exec [h0, hz, ho]
  refine ⟨⟨by wfin, by wfin, fun q _ => by wram_simp, by keepS_tac⟩, by wram_simp, ?_, ?_, ?_⟩
  · wram_simp; exact hrest
  · wram_simp; exact ha
  · wram_simp; exact hs

theorem foldCons_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier + 6))
    {pc lb le : ℕ} {a : Ty} {v : a.denote} {vs : List a.denote} {rest : List AMVal} {acc : AMVal}
    {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, ⟨.list a, v :: vs⟩ :: rest, acc, stk⟩) (hl : Fits w lb) :
    ∃ y, ExecWithin w (instrCode (.foldStep lb le)) x y 30 ∧ GrowsS x y 6 ∧
      CfgRep w y ⟨lb, ⟨a, v⟩ :: acc :: ⟨.list a, vs⟩ :: rest, acc, stk⟩ := by
  obtain ⟨hp, he, ha, hs⟩ := hx
  obtain ⟨-, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at he ha hs hfit hf0
  obtain ⟨he0, he2, hl0, hrest⟩ := he
  obtain ⟨hp3, h1, hval, hxs⟩ := hl0
  have hne : x.mem (x.mem (x.regs envR)) ≠ 0 := by rw [h1]; omega
  have hf1 : Fits w (x.regs envR + 1) := hfit.of_le (by omega)
  have hq1 : Fits w (x.mem (x.regs envR) + 1) := hfit.of_le (by omega)
  have hq2 : Fits w (x.mem (x.regs envR) + 1 + 1) := hfit.of_le (by omega)
  have hg1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hg2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hg3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have hg4 : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hg5 : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hg6 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hr2 : x.mem (x.mem (x.regs envR) + 1 + 1) = x.mem (x.mem (x.regs envR) + 2) := rfl
  unfold instrCode
  wram_exec [h1, hz, ho, hf, hr2]
  refine ⟨⟨by wfin [hf], by wfin [hf], fun q hq => by wram_simp [hf] at hq ⊢, by keepS_tac⟩,
    by wram_simp, ?_, ?_, ?_⟩
  · wram_simp
    refine ⟨by omega, by omega, ?_, ?_⟩
    · upd_rd
      exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ hval
    · upd_rd
      refine ⟨by omega, by omega, ?_, ?_⟩
      · upd_rd
        exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ ha
      · upd_rd
        refine ⟨hf0, by omega, ?_, ?_⟩
        · upd_rd
          exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ hxs
        · upd_rd
          exact EnvRep.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ hrest
  · wram_simp
    exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ ha
  · wram_simp
    exact StkRep.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ hs

theorem loopNone_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc lb le : ℕ} {s : Ty} {u : AMVal} {rest : List AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, u :: rest, ⟨.option s, none⟩, stk⟩) (hl : Fits w le) :
    ∃ y, ExecWithin w (instrCode (.loopEnd lb le)) x y 8 ∧ GrowsS x y 0 ∧
      CfgRep w y ⟨le, rest, u, stk⟩ := by
  obtain ⟨hp, he, ha, hs⟩ := hx
  obtain ⟨-, ho, hz, -⟩ := hg
  obtain ⟨he0, he2, hu, hrest⟩ := he
  obtain ⟨-, h0⟩ := ha
  have hf1 : Fits w (x.regs envR + 1) := hfit.of_le (by omega)
  unfold instrCode
  wram_exec [h0, hz, ho]
  refine ⟨⟨by wfin, by wfin, fun q _ => by wram_simp, by keepS_tac⟩, by wram_simp, ?_, ?_, ?_⟩
  · wram_simp; exact hrest
  · wram_simp; exact hu
  · wram_simp; exact hs

theorem loopSome_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    {pc lb le : ℕ} {s : Ty} {v : s.denote} {u : AMVal} {rest : List AMVal}
    {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, u :: rest, ⟨.option s, some v⟩, stk⟩) (hl : Fits w lb) :
    ∃ y, ExecWithin w (instrCode (.loopEnd lb le)) x y 8 ∧ GrowsS x y 0 ∧
      CfgRep w y ⟨lb, rest, ⟨s, v⟩, stk⟩ := by
  obtain ⟨hp, he, ha, hs⟩ := hx
  obtain ⟨-, ho, hz, -⟩ := hg
  obtain ⟨he0, he2, hu, hrest⟩ := he
  obtain ⟨ha2, h1, hval⟩ := ha
  have hne : x.mem (x.regs accR) ≠ 0 := by rw [h1]; omega
  have hf1 : Fits w (x.regs envR + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (x.regs accR + 1) := hfit.of_le (by omega)
  unfold instrCode
  wram_exec [h1, hz, ho]
  refine ⟨⟨by wfin, by wfin, fun q _ => by wram_simp, by keepS_tac⟩, by wram_simp, ?_, ?_, ?_⟩
  · wram_simp; exact hrest
  · wram_simp; exact hval
  · wram_simp; exact hs

/-! ### Calls and returns -/

theorem call_sim {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier + 5))
    {pc i lb lr : ℕ} {env : List AMVal} {acc v : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (hv : env[i]? = some v) (hb : Fits w lb)
    (hr : Fits w lr) :
    ∃ y, ExecWithin w (instrCode (.call i lb lr)) x y (3 * i + 2 + 16) ∧ GrowsS x y (0 + 5) ∧
      CfgRep w y ⟨lb, [v], acc, (lr, env) :: stk⟩ := by
  obtain ⟨y, hy, hgr, hcy, hyv, hgy⟩ := loadArg_cfg hg (hfit.of_le (by omega)) hx hv
  refine seq_sim hy hgr ?_
  obtain ⟨-, ho, hz, hf0⟩ := hgy
  obtain ⟨hp, he, ha, hs⟩ := hcy
  obtain ⟨f, hf⟩ : ∃ f, y.regs frontier = f := ⟨_, rfl⟩
  have hfx : y.regs frontier = x.regs frontier := hgr.1.antisymm' (by have := hgr.2.1; omega)
  rw [hf] at he ha hs hyv hfx hf0
  rw [← hfx] at hfit
  have hg1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hg2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hg3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have hg4 : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hg5 : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hf, ho, hz]
  refine ⟨⟨by wfin [hf], by wfin [hf], fun q hq => by wram_simp [hf] at hq ⊢, by keepS_tac⟩,
    by wram_simp, ?_, ?_, ?_⟩
  · wram_simp
    refine ⟨hf0, by omega, ?_, ?_⟩
    · upd_rd
      exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ hyv
    · upd_rd
      rfl
  · wram_simp
    exact ValAt.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ _ ha
  · wram_simp
    refine ⟨by omega, ?_, ?_, ?_⟩
    · upd_rd
    · upd_rd
      exact EnvRep.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ he
    · rw [show f + 1 + 1 + 2 = f + 1 + 1 + 1 + 1 from rfl]
      upd_rd
      exact StkRep.mono (f := f) (fun q hq => by upd_lt) (by omega) _ _ hs

theorem ret_sim {w : ℕ} {x : Data R} (hfit : Fits w (x.regs frontier))
    {pc l : ℕ} {env e : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, (l, e) :: stk⟩) (hg : Glob w x) :
    ∃ y, ExecWithin w (instrCode .ret) x y 6 ∧ GrowsS x y 0 ∧ CfgRep w y ⟨l, e, acc, stk⟩ := by
  obtain ⟨hp, he, ha, hs⟩ := hx
  obtain ⟨-, ho, -, -⟩ := hg
  obtain ⟨hs3, hl, hse, hss⟩ := hs
  have hf1 : Fits w (x.regs stkR + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (x.regs stkR + 1 + 1) := hfit.of_le (by omega)
  have hr2 : x.mem (x.regs stkR + 1 + 1) = x.mem (x.regs stkR + 2) := rfl
  unfold instrCode
  wram_exec [ho, hr2]
  refine ⟨⟨by wfin, by wfin, fun q _ => by wram_simp, by keepS_tac⟩, by wram_simp [hl], ?_, ?_,
    ?_⟩
  · wram_simp; exact hse
  · wram_simp; exact ha
  · wram_simp; exact hss

/-! ### Primitives -/

theorem prim_sim {w B K : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {pc l : ℕ}
    {args : List Ty} {t : Ty} {p : Prim args t} {is : List ℕ} {xs : Args Ty.denote args}
    {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (hx : CfgRep w x ⟨pc, env, acc, stk⟩) (ha : ArgsAt env is xs) (hb : EnvBnd B env)
    (hK : is.foldr max 0 ≤ K) (hlit : primLit p ≤ K) (hd : dtime t ≤ K) (hl : Fits w l)
    (hfit : Fits w (x.regs frontier + primTime K B (p.cost xs))) :
    ∃ y, ExecWithin w (instrCode (.prim p is l)) x y (6 * K + 4 + (primTime K B (p.cost xs) + 1))
      ∧ GrowsS x y (primTime K B (p.cost xs)) ∧ CfgRep w y ⟨l, env, ⟨t, p.eval xs⟩, stk⟩ := by
  obtain ⟨hp, he, hac, hs⟩ := hx
  obtain ⟨y, hy, hym, hargs, hyr⟩ := loadArgs_spec hg (hfit.of_le (by omega)) he ha hK
  have hfy : y.regs frontier = x.regs frontier :=
    hyr _ (by decide) (by decide) (by decide) (by decide)
  have hgy : Glob w y := by
    obtain ⟨hb', ho, hz, hf0⟩ := hg
    exact ⟨by rw [hyr beta (by decide) (by decide) (by decide) (by decide), hb'],
      by rw [hyr one (by decide) (by decide) (by decide) (by decide), ho],
      by rw [hyr zero (by decide) (by decide) (by decide) (by decide), hz], by omega⟩
  obtain ⟨z, hz, hgz, hres⟩ := primCode_spec hw hgy p xs (by rw [hym, hfy]; exact hargs)
    (hb.argsBnd ha) hlit hd (by rw [hfy]; exact hfit)
  have hc : ExecWithin w (ram[ pcR ← #l ] : Code .standard R) z (z.set pcR l) 1 :=
    ExecWithin.const hl
  have hyE : y.regs envR = x.regs envR := hyr _ (by decide) (by decide) (by decide) (by decide)
  have hyS : y.regs stkR = x.regs stkR := hyr _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, hy.seq (hz.seq hc), ⟨?_, ?_, fun q hq => ?_, fun j hj => ?_⟩, ?_⟩
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (by decide)]
    have := hgz.1
    omega
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (by decide)]
    have := hgz.2.1
    omega
  · simp only [Data.set_mem]
    rw [hgz.2.2.1 q (by omega), hym]
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (keepS_ne hj pcR), hgz.2.2.2 j (by
      simp only [keepS, List.mem_cons, List.not_mem_nil, or_false] at hj
      simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false]
      rcases hj with h | h | h | h | h | h | h | h <;> simp [h]),
      hyr j (keepS_ne hj t0) (keepS_ne hj t1) (keepS_ne hj a0) (keepS_ne hj a1)]
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [Data.set_regs, Data.set_mem]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hgz.keep (j := envR), hyE]
      refine hgz.envRep ?_
      rw [hym, hfy]
      exact he
    · simp only [Data.set_regs, Data.set_mem]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact hres
    · simp only [Data.set_regs, Data.set_mem]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        hgz.keep (j := stkR), hyS]
      refine hgz.stkRep ?_
      rw [hym, hfy]
      exact hs

/-! ### One step -/

theorem stepTime_ge {K B wt : ℕ} : 8 * K + 240 ≤ stepTime K B wt := by
  unfold stepTime primTime
  omega

/-- **The per-step refinement.** If `x` represents `c` and `c` steps to `c'` with weight `wt`,
the code of the instruction at `c.pc` leads `x` to data representing `c'` within
`stepTime K B wt` instructions. -/
theorem step_sim {tbl : ℕ → Bab16.Instr} {c c' : Cfg} {wt : ℕ} (hs : Step tbl c c' wt)
    {w B K : ℕ} (hw : 2 ≤ w) {x : Data R} (hx : CfgRep w x c) (hg : Glob w x)
    (hb : CfgBnd B c) (hK : instrK (tbl c.pc) ≤ K)
    (hfit : Fits w (x.regs frontier + stepTime K B wt)) :
    ∃ y, ExecWithin w (instrCode (tbl c.pc)) x y (stepTime K B wt) ∧
      GrowsS x y (stepTime K B wt) ∧ CfgRep w y c' := by
  have hT := stepTime_ge (K := K) (B := B) (wt := wt)
  have hF : ∀ n, n ≤ K + 6 → Fits w (x.regs frontier + n) := fun n hn => hfit.of_le (by omega)
  have hF0 : Fits w (x.regs frontier) := hF 0 (by omega)
  have hK' : ∀ n, n ≤ K → Fits w n := fun n hn => hfit.of_le (by omega)
  cases hs with
  | @mov pc i l env acc v stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := mov_sim hg hF0 hx hv (hK' l (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @push pc l env acc stk ht =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := push_sim hg (hF 2 (by omega)) hx (hK' l (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @pop pc n l env acc stk ht =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := pop_sim hg hF0 hx (hK' l (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @prim pc l args t p is xs env acc stk ht ha =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := prim_sim (K := K) (B := B) (p := p) (xs := xs) hw hg hx ha hb.1
      (by omega) (by omega) (by omega) (hK' l (by omega)) (hfit.of_le (by unfold stepTime; omega))
    exact ⟨y, hy.mono (by unfold stepTime; omega), hgr.mono (by unfold stepTime; omega), hc⟩
  | @iteTrue pc i lt lf env acc stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := ite_sim hg hF0 hx hv (hK' lt (by omega)) (hK' lf (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @iteFalse pc i lt lf env acc stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := ite_sim hg hF0 hx hv (hK' lt (by omega)) (hK' lf (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @optNone pc i ln ls a env acc stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := caseOpt_none_sim hg hF0 hx hv (hK' ln (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @optSome pc i ln ls a v env acc stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := caseOpt_some_sim hg (hF 2 (by omega)) hx hv (hK' ls (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @listNil pc i ln lc a env acc stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := caseList_nil_sim hg hF0 hx hv (hK' ln (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @listCons pc i ln lc a v vs env acc stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := caseList_cons_sim hg (hF 4 (by omega)) hx hv (hK' lc (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @foldNil pc lb le a rest acc stk ht =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := foldNil_sim hg hF0 hx (hK' le (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @foldCons pc lb le a v vs rest acc stk ht =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := foldCons_sim hg (hF 6 (by omega)) hx (hK' lb (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @loopNone pc lb le s u rest stk ht =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := loopNone_sim hg hF0 hx (hK' le (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @loopSome pc lb le s v u rest stk ht =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := loopSome_sim hg hF0 hx (hK' lb (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @call pc i lb lr env acc v stk ht hv =>
    simp only [ht, instrK, instrIdx, instrPop, instrLabel, instrLit, instrDT] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := call_sim hg (hF 5 (by omega)) hx hv (hK' lb (by omega))
      (hK' lr (by omega))
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩
  | @ret pc l env e acc stk ht =>
    simp only [ht] at hK ⊢
    obtain ⟨y, hy, hgr, hc⟩ := ret_sim hF0 hx hg
    exact ⟨y, hy.mono (by omega), hgr.mono (by omega), hc⟩

end ShortestVectorLIP.WordRAM.Bab16
