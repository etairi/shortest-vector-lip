import ShortestVectorLIP.WordRAM.SW19.CoHyperObj2

/-!
# [SW19, Lemma 12] on the word RAM: the builder of CL_Hyper's branch loop (M9, W4)

`HyperObjW : ObjBuilder 3`: the relabeled object `(x, Δρ)^π = relabelObj π (reqObj r)` of a request
`r = (x, Δρ)` of CL_Hyper, whose serialization is the key compared by the branch loop of the
transitive case (`BranchResumeW`, `WordRAM/SW19/CoApiBranch2.lean`). It proves no numbered statement
of [SW19] or of the paper.

`(x, Δρ)^π = .tuple [(K, A)^π, (Δρ)^π]` (`relabelObj_reqObj_hyper`): `HyperEmbW` on `x`,
`HyperRelCosetW` on `Δρ` (both in the bank `12 + j` of `4 + 68` registers), the tuple node.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-- **The relabeled object of a request of CL_Hyper.** -/
theorem relabelObj_reqObj_hyper {N : ℕ} (x : HyperInst N) (D : LCoset N)
    (π : Equiv.Perm (Fin N)) :
    CanonTransporter.relabelObj π (reqObj (.hyper N x D)) =
      .tuple [CanonTransporter.relabelObj π (hyperEmb x), (hyperRelCoset π D).obj] := by
  rfl

namespace HyperEmbW

/-- `HyperEmbW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 60 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {xi : HyperInst N} {π : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hx : HyperInstAt w x.mem (x.regs (g px)) xi f) (hπ : PermAt w x.mem (x.regs (g pp)) π f)
    (hfit : Fits w (f + alloc N xi.K.length (hyperGens xi.K))) :
    ∃ y, ExecWithin w (program.rename g) x y (time N xi.K.length (hyperGens xi.K)) ∧
      HFObjAt w y.mem (y.regs (g res)) (CanonTransporter.relabelObj π (hyperEmb xi))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc N xi.K.length (hyperGens xi.K) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g pp) = x.regs (g pp) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hx hπ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HyperEmbW

namespace HyperObjW

/-- Constant one. -/
abbrev one : Fin (4 + 68) := ⟨4, by omega⟩
/-- Constant two. -/
abbrev two : Fin (4 + 68) := ⟨5, by omega⟩
/-- The instance record. -/
abbrev px : Fin (4 + 68) := ⟨6, by omega⟩
/-- The allowed coset. -/
abbrev pd : Fin (4 + 68) := ⟨7, by omega⟩
/-- The relabeled hypergraph. -/
abbrev emb : Fin (4 + 68) := ⟨8, by omega⟩
/-- The relabeled coset. -/
abbrev cn : Fin (4 + 68) := ⟨9, by omega⟩
/-- Scratch. -/
abbrev t : Fin (4 + 68) := ⟨10, by omega⟩

/-- The bank of `HyperEmbW`: register `j` is register `12 + j`. -/
def bkE (j : Fin 60) : Fin (4 + 68) := ⟨12 + j.val, by have := j.2; omega⟩
/-- The bank of `HyperRelCosetW`: register `j` is register `12 + j`. -/
def bkC (j : Fin 36) : Fin (4 + 68) := ⟨12 + j.val, by have := j.2; omega⟩

theorem bkE_injective : bkE.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bkE] at this; exact Fin.ext (by omega)

theorem bkC_injective : bkC.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bkC] at this; exact Fin.ext (by omega)

theorem bkE_ne (j : Fin 60) (r : Fin (4 + 68)) (hr : r.val < 12) : bkE j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bkE] at this; omega

theorem bkC_ne (j : Fin 36) (r : Fin (4 + 68)) (hr : r.val < 12) : bkC j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bkC] at this; omega

/-- Bank register `HyperEmbW.px`. -/
abbrev ePx : Fin (4 + 68) := bkE HyperEmbW.px
/-- Bank register `HyperEmbW.pp`. -/
abbrev ePp : Fin (4 + 68) := bkE HyperEmbW.pp
/-- Bank register `HyperEmbW.frontier`. -/
abbrev eFr : Fin (4 + 68) := bkE HyperEmbW.frontier
/-- Bank register `HyperEmbW.res`. -/
abbrev eRes : Fin (4 + 68) := bkE HyperEmbW.res
/-- Bank register `HyperRelCosetW.pc`. -/
abbrev cPc : Fin (4 + 68) := bkC HyperRelCosetW.pc
/-- Bank register `HyperRelCosetW.pp`. -/
abbrev cPp : Fin (4 + 68) := bkC HyperRelCosetW.pp
/-- Bank register `HyperRelCosetW.frontier`. -/
abbrev cFr : Fin (4 + 68) := bkC HyperRelCosetW.frontier
/-- Bank register `HyperRelCosetW.res`. -/
abbrev cRes : Fin (4 + 68) := bkC HyperRelCosetW.res

/-- `HyperEmbW` in its bank. -/
def embCode : Code .standard (4 + 68) := HyperEmbW.program.rename bkE
/-- `HyperRelCosetW` in its bank. -/
def cosCode : Code .standard (4 + 68) := HyperRelCosetW.program.rename bkC

/-- **The relabeled object** `(x, Δρ)^π` of a request `[3, N, →x, →Δρ]`. -/
def program : Code .standard (4 + 68) := ram[
  one ← #1; two ← #2; t ← obQ + two; px ← *t; t ← t + one; pd ← *t;
  ePx ← px; ePp ← obPerm; eFr ← obFr; ⟪embCode⟫; emb ← eRes; obFr ← eFr;
  cPc ← pd; cPp ← obPerm; cFr ← obFr; ⟪cosCode⟫; cn ← cRes; obFr ← cFr;
  obRes ← obFr; *obRes ← two; t ← obRes + one; *t ← two; t ← t + one; *t ← emb; t ← t + one;
  *t ← cn; obFr ← t + one ]

/-- The instruction bound. -/
def time : Req → ℕ
  | .hyper N x D => HyperEmbW.time N x.K.length (hyperGens x.K) +
      HyperRelCosetW.time N D.2.length + 40
  | _ => 0

/-- The cells used above the frontier. -/
def alloc : Req → ℕ
  | .hyper N x D => HyperEmbW.alloc N x.K.length (hyperGens x.K) +
      HyperRelCosetW.alloc N D.2.length + 4
  | _ => 0

set_option maxHeartbeats 3200000 in
/-- **The builder on the word RAM.** -/
theorem exec_hyper {w : ℕ} (x : Data (4 + 68)) {f N : ℕ} {xi : HyperInst N} {D : LCoset N}
    {π : Equiv.Perm (Fin N)} (hf : x.regs obFr = f)
    (hq : CoReqAt w x.mem (x.regs obQ) (.hyper N xi D) f) (hπ : PermAt w x.mem (x.regs obPerm) π f)
    (hfit : Fits w (f + alloc (.hyper N xi D))) :
    ∃ y, ExecWithin w program x y (time (.hyper N xi D)) ∧
      HFObjAt w y.mem (y.regs obRes)
        (CanonTransporter.relabelObj π (reqObj (.hyper N xi D))) (y.regs obFr) ∧
      f ≤ y.regs obFr ∧ y.regs obFr ≤ f + alloc (.hyper N xi D) ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs obQ = x.regs obQ ∧ y.regs obPerm = x.regs obPerm := by
  obtain ⟨Qq, hQq⟩ : ∃ v, x.regs obQ = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs obPerm = v := ⟨_, rfl⟩
  rw [hQq] at hq ⊢
  rw [hQ] at hπ ⊢
  have hqf := hq.lt
  have hxi : HyperInstAt w x.mem (x.mem (Qq + 2)) xi f := hq.field
  have hD : LCosetAt w x.mem (x.mem (Qq + 3)) D f := hq.coset
  obtain ⟨X0, hX0⟩ : ∃ v, x.mem (Qq + 2) = v := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ v, x.mem (Qq + 2 + 1) = v := ⟨_, rfl⟩
  rw [hX0] at hxi
  rw [show Qq + 3 = Qq + 2 + 1 by omega, hD0] at hD
  have hal : alloc (.hyper N xi D) = HyperEmbW.alloc N xi.K.length (hyperGens xi.K) +
      HyperRelCosetW.alloc N D.2.length + 4 := rfl
  have htm : time (.hyper N xi D) = HyperEmbW.time N xi.K.length (hyperGens xi.K) +
      HyperRelCosetW.time N D.2.length + 40 := rfl
  have f1 : Fits w (Qq + 2) := hfit.of_le (by omega)
  have f2 : Fits w (Qq + 2 + 1) := hfit.of_le (by omega)
  have f3 : Fits w 2 := hfit.of_le (by omega)
  unfold program
  wram_exec [hQq, hX0, hD0, hQ, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HyperEmbW.exec (z₁.comap bkE) (N := N) (f := f) (xi := xi) (π := π)
      (by show z₁.regs eFr = f; subst hz₁; wram_simp [hf])
      (by show HyperInstAt w z₁.mem (z₁.regs ePx) xi f
          have e : z₁.regs ePx = X0 := by subst hz₁; wram_simp
          rw [e, em₁]; exact hxi)
      (by show PermAt w z₁.mem (z₁.regs ePp) π f
          have e : z₁.regs ePp = Q := by subst hz₁; wram_simp [hQ]
          rw [e, em₁]; exact hπ)
      (hfit.of_le (by omega)))
    renamed bkE_injective with u₁ ⟨⟨hE₁, hres₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (4 + 68), r.val < 12 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bkE_ne l r hr
  have hE₁' : HFObjAt w u₁.mem (u₁.regs eRes) (CanonTransporter.relabelObj π (hyperEmb xi))
      (u₁.regs eFr) := hE₁
  have hres₁' : f ≤ u₁.regs eRes := hres₁
  have hfr₁' : u₁.regs eFr ≤ f + HyperEmbW.alloc N xi.K.length (hyperGens xi.K) := hfr₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  obtain ⟨R1, hR1⟩ : ∃ v, u₁.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs eFr = v := ⟨_, rfl⟩
  rw [hR1, hF₁] at hE₁'
  rw [hR1] at hres₁'
  rw [hF₁] at hfr₁'
  have hR1lo : R1 < F₁ := by
    rw [relabelObj_hyperEmb] at hE₁'
    cases hE₁'
    omega
  have u₁pd : u₁.regs pd = D0 := by rw [k₁ pd (by decide)]; subst hz₁; wram_simp
  have u₁pp : u₁.regs obPerm = Q := by rw [k₁ obPerm (by decide)]; subst hz₁; wram_simp [hQ]
  wram_exec [hR1, hF₁, u₁pd, u₁pp]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (HyperRelCosetW.exec (z₂.comap bkC) (N := N) (f := F₁) (C := D) (π := π)
      (by show z₂.regs cFr = F₁; subst hz₂; wram_simp)
      (by show LCosetAt w z₂.mem (z₂.regs cPc) D F₁
          have e : z₂.regs cPc = D0 := by subst hz₂; wram_simp
          rw [e, em₂]; exact (hD.mono_mem u₁low).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs cPp) π F₁
          have e : z₂.regs cPp = Q := by subst hz₂; wram_simp
          rw [e, em₂]; exact (hπ.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkC_injective with u₂ ⟨⟨hC₂, hres₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin (4 + 68), r.val < 12 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun l => bkC_ne l r hr
  have hC₂' : LCosetAt w u₂.mem (u₂.regs cRes) (hyperRelCoset π D) (u₂.regs cFr) := hC₂
  have hres₂' : F₁ ≤ u₂.regs cRes := hres₂
  have hfr₂' : u₂.regs cFr ≤ F₁ + HyperRelCosetW.alloc N D.2.length := hfr₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  obtain ⟨R2, hR2⟩ : ∃ v, u₂.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs cFr = v := ⟨_, rfl⟩
  rw [hR2, hF₂] at hC₂'
  rw [hR2] at hres₂'
  rw [hF₂] at hfr₂'
  have hR2lo := hC₂'.1
  have u₂one : u₂.regs one = 1 := by
    rw [k₂ one (by decide)]; subst hz₂; wram_simp; rw [k₁ one (by decide)]; subst hz₁; wram_simp
  have u₂two : u₂.regs two = 2 := by
    rw [k₂ two (by decide)]; subst hz₂; wram_simp; rw [k₁ two (by decide)]; subst hz₁; wram_simp
  have u₂emb : u₂.regs emb = R1 := by rw [k₂ emb (by decide)]; subst hz₂; wram_simp
  have u₂q : u₂.regs obQ = Qq := by
    rw [k₂ obQ (by decide)]; subst hz₂; wram_simp; rw [k₁ obQ (by decide)]; subst hz₁
    wram_simp [hQq]
  have u₂pp : u₂.regs obPerm = Q := by rw [k₂ obPerm (by decide)]; subst hz₂; wram_simp [u₁pp]
  have f4 : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
  have f6 : Fits w (F₂ + 1 + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (F₂ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hF₂, u₂two, u₂one, u₂emb, hR2]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, by wram_simp [u₂q],
    by wram_simp [u₂pp]⟩
  · wram_simp
    rw [relabelObj_reqObj_hyper]
    refine HFObjAt.tuple _ ?_ ?_ ?_ ?_
    · simp only [List.length_cons, List.length_nil]; omega
    · simp only [Function.update_apply]; split_ifs <;> omega
    · simp only [Function.update_apply, List.length_cons, List.length_nil]; split_ifs <;> omega
    · intro i hi
      have hEu₂ : HFObjAt w u₂.mem R1 (CanonTransporter.relabelObj π (hyperEmb xi)) F₁ :=
        hE₁'.mono_mem u₂low
      rcases i with _ | _ | i
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ R1 (CanonTransporter.relabelObj π (hyperEmb xi)) _
        refine hyperHFObjAt_mono (HFObjAt.mono_mem hEu₂ ?_) ?_
        · intro a ha; sw19co_upd
        · omega
      · rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ R2 (hyperRelCoset π D).obj _
        refine hyperHFObjAt_mono (HFObjAt.mono_mem (lcosetAt_iff_hfObjAt.1 hC₂') ?_) ?_
        · intro a ha; sw19co_upd
        · omega
      · simp at hi
  · wram_simp
    rw [u₂low c (by omega), u₁low c hc]

end HyperObjW

/-- **The builder of the branch loop of CL_Hyper**: the relabeled object `(x, Δρ)^π` of a request
of rank `3`. -/
def hyperObjW : ObjBuilder 3 where
  rk := 68
  code := HyperObjW.program
  time := HyperObjW.time
  alloc := HyperObjW.alloc
  exec := fun {w} x {f} {r} {π} _ hr hf hq hπ hfit => by
    cases r with
    | hyper N xi D => exact HyperObjW.exec_hyper x hf hq hπ hfit
    | point N v D => simp [Req.rank] at hr
    | diag n A D => simp [Req.rank] at hr
    | int N T D => simp [Req.rank] at hr
    | set N x D => simp [Req.rank] at hr
    | obj N X D => simp [Req.rank] at hr

end ShortestVectorLIP.WordRAM.SW19W
