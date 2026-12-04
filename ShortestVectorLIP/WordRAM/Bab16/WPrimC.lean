import ShortestVectorLIP.WordRAM.Bab16.WPrimB

/-!
# [Bab16], route A, stage 2: array primitives and default values

The word-RAM code of the array primitives of graph-iso-lean's cost language
(`docs/notes/Bab16-comp-handoff.md`, §3): `arraySize`, `arrayToList`, `arrayOfList`, `arrayMk`
and `arrayGet`, with the default values `Ty.default` that an out-of-range read returns
(`defaultCode`, allocated by recursion on the type: `dsz a` cells within `dtime a`
instructions). An array is the block `[size, →e₀, …]`. No numbered lemma of the paper corresponds
to this file; it serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- The words `16, …, 30` other than `frontier`, `accR` and the given scratch are outside every
scratch register `t0, …`. -/
theorem lt31_ne {i : Fin R} (hi : i.val < 31) (k : Fin R) (hk : 31 ≤ k.val := by decide) :
    i ≠ k := fun h => by rw [h] at hi; omega

/-- `exists_grows` with the registers `16, …, 30` (other than the frontier and the accumulator)
kept, instead of a syntactic check of the program. -/
theorem exists_grows_lo {w T : ℕ} {c : Code .standard R} {x : Data R} {P : Data R → Prop}
    (h : ∃ y, ExecWithin w c x y T ∧ x.regs frontier ≤ y.regs frontier ∧
      y.regs frontier ≤ x.regs frontier + T ∧ (∀ a < x.regs frontier, y.mem a = x.mem a) ∧
      FrameLo x y ∧ P y) :
    ∃ y, ExecWithin w c x y T ∧ Grows x y T ∧ P y := by
  obtain ⟨y, hy, h1, h2, h3, h4, hP⟩ := h
  have hk : ∀ j ∈ keepRegs, 16 ≤ j.val ∧ j.val < 31 ∧ j ≠ frontier ∧ j ≠ accR := by decide
  exact ⟨y, hy, ⟨h1, h2, h3, fun j hj => h4 j (hk j hj).1 (hk j hj).2.1 (hk j hj).2.2.1
    (hk j hj).2.2.2⟩, hP⟩

/-! ### `arraySize` -/

/-- `arraySize`: the size word of the array at `a0` as a block. -/
def arraySizeP : Code .standard R := ram[ t9 ← *a0; ⟪ofWordC⟫; accR ← t8 ]

theorem arraySizeP_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {a : Ty}
    {arr : Array a.denote} (harr : ValAt w x.mem (x.regs frontier) (.array a) arr (x.regs a0))
    (hfit : Fits w (x.regs frontier + 42)) :
    ∃ y, ExecWithin w arraySizeP x y 42 ∧ Grows x y 42 ∧
      ValAt w y.mem (y.regs frontier) .nat arr.size (y.regs accR) := by
  obtain ⟨hp, hs, -⟩ := harr
  refine exists_grows (by decide) ?_
  unfold arraySizeP
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by
    obtain ⟨hb, ho, hz, hf⟩ := hg
    subst hy₁
    exact ⟨by wram_simp [hb], by wram_simp [ho], by wram_simp [hz], by wram_simp [hf]⟩
  have hf₁ : y₁.regs frontier = x.regs frontier := by subst hy₁; wram_simp
  have hm₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (ofWordC_spec hw hg₁ (v := arr.size) (by subst hy₁; wram_simp [hs])
    (hfit.of_le (by omega)) (by rw [hf₁]; exact hfit.of_le (by omega)))
    with y ⟨h8, hnat, hlt, hle, hmem, hout⟩
  wram_exec [h8]
  rw [hf₁] at h8 hnat hlt hle hmem
  refine ⟨by wfin, by wfin, fun q hq => ?_, ?_⟩
  · wram_simp [hmem q hq, hm₁]
  · wram_simp [h8, hf₁]
    exact hnat

/-! ### `arrayToList` -/

/-- One step of `arrayToList`: cons element `t6 - 1` of the array at `t3` onto the list at
`t4`. -/
def a2lBody : Code .standard R := ram[
  t0 ← t3 + t6; t1 ← *t0; t6 ← t6 - one; t0 ← frontier; *t0 ← one; t2 ← t0 + one; *t2 ← t1;
  t2 ← t2 + one; *t2 ← t4; t4 ← t0; frontier ← t2 + one ]

/-- `arrayToList`: `[]`, then the elements consed from the last. -/
def arrayToListP : Code .standard R := ram[
  t3 ← a0; t6 ← *t3; t0 ← frontier; *t0 ← zero; t4 ← t0; frontier ← t0 + one;
  ⟪.loop (.lt zero t6) a2lBody⟫; accR ← t4 ]

/-- The loop invariant of `arrayToList` after `j` conses. -/
def A2LInv (w f p : ℕ) (x : Data R) (a : Ty) (arr : Array a.denote) (j : ℕ) (y : Data R) :
    Prop :=
  y.regs t3 = p ∧ y.regs t6 = arr.size - j ∧ y.regs frontier = f + 1 + 3 * j ∧
    (∀ q < f, y.mem q = x.mem q) ∧
    ValAt w y.mem (y.regs frontier) (.list a) (arr.toList.drop (arr.size - j)) (y.regs t4) ∧
    FrameLo x y

theorem arrayToListP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {arr : Array a.denote}
    (harr : ValAt w x.mem (x.regs frontier) (.array a) arr (x.regs a0))
    (hfit : Fits w (x.regs frontier + 15 * (arr.size + 1))) :
    ∃ y, ExecWithin w arrayToListP x y (15 * (arr.size + 1)) ∧
      Grows x y (15 * (arr.size + 1)) ∧
      ValAt w y.mem (y.regs frontier) (.list a) arr.toList (y.regs accR) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  obtain ⟨p, hpa⟩ : ∃ p, x.regs a0 = p := ⟨_, rfl⟩
  rw [hf, hpa] at harr
  rw [hf] at hfit
  obtain ⟨hp, hs, hel⟩ := harr
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  refine exists_grows (by decide) ?_
  unfold arrayToListP
  wram_exec [hpa, hs, hf, ho, hz]
  refine WP.name fun y₀ hy₀ => ?_
  have hI₀ : A2LInv w f p x a arr 0 y₀ := by
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, fun q hq => by wram_simp, ?_,
      fun i hi1 hi2 hfr hacc => ?_⟩
    · wram_simp
      rw [List.drop_of_length_le (by simp)]
      exact ⟨by omega, by simp⟩
    · have := lt31_ne hi2 t0
      have := lt31_ne hi2 t3
      have := lt31_ne hi2 t4
      have := lt31_ne hi2 t6
      wram_simp
  obtain ⟨y, hy, hIy⟩ := loop_steps arr.size 11 (A2LInv w f p x a arr) (cond := .lt zero t6)
    (body := a2lBody) (fun y hy => by
      obtain ⟨-, hy6, -, -, -, hyr⟩ := hy
      have hzy : y.regs zero = 0 := by
        rw [hyr zero (by decide) (by decide) (by decide) (by decide), hz]
      simp only [Cond.holds_lt, hzy, hy6]
      omega)
    (fun j hj y hy => by
      obtain ⟨hy3, hy6, hyf, hym, hyl, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
      have hzy : y.regs zero = 0 := by
        rw [hyr zero (by decide) (by decide) (by decide) (by decide), hz]
      refine ⟨by simp only [Cond.holds_lt, hzy, hy6]; omega, ?_⟩
      obtain ⟨g, hg'⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
      rw [hg'] at hyf hyl
      have hi : arr.size - j - 1 < arr.size := by omega
      have hel' := hel _ hi
      have haddr : p + (arr.size - j) = p + 1 + (arr.size - j - 1) := by omega
      have hrd : y.mem (p + 1 + (arr.size - j - 1)) = x.mem (p + 1 + (arr.size - j - 1)) :=
        hym _ (by omega)
      have hfa : Fits w (p + (arr.size - j)) := hfit.of_le (by omega)
      have hfa' : Fits w (p + 1 + (arr.size - j - 1)) := hfit.of_le (by omega)
      have hg1 : Fits w (g + 1) := hfit.of_le (by omega)
      have hg2 : Fits w (g + 1 + 1) := hfit.of_le (by omega)
      have hg3 : Fits w (g + 1 + 1 + 1) := hfit.of_le (by omega)
      have hsj : Fits w (arr.size - j - 1) := hfit.of_le (by omega)
      unfold a2lBody
      wram_exec [hy3, hy6, hyo, hg', haddr, hrd]
      have hm : ∀ q < g, Function.update (Function.update (Function.update y.mem g 1) (g + 1)
          (x.mem (p + 1 + (arr.size - j - 1)))) (g + 1 + 1) (y.regs t4) q = y.mem q :=
        fun q hq => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
      refine ⟨by wram_simp [hy3], by wram_simp; omega, by wram_simp; omega,
        fun q hq => by wram_simp [hym q hq], ?_, fun i hi1 hi2 hfr hacc => ?_⟩
      · wram_simp
        have hd : arr.toList.drop (arr.size - (j + 1)) =
            arr[arr.size - j - 1] :: arr.toList.drop (arr.size - j) := by
          rw [show arr.size - (j + 1) = arr.size - j - 1 by omega,
            List.drop_eq_getElem_cons (by simp; omega)]
          simp only [Array.getElem_toList]
          congr 2
          omega
        rw [hd]
        refine ⟨by omega, by rw [Function.update_of_ne (by omega), Function.update_of_ne
          (by omega), Function.update_self], ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_self]
          refine ValAt.mono (fun q hq => ?_) (by omega) _ _ _ hel'
          rw [hm q (by omega), hym q hq]
        · rw [show g + 2 = g + 1 + 1 by omega, Function.update_self]
          exact ValAt.mono hm (by omega) _ _ _ hyl
      · have := lt31_ne hi2 t0
        have := lt31_ne hi2 t1
        have := lt31_ne hi2 t2
        have := lt31_ne hi2 t4
        have := lt31_ne hi2 t6
        wram_simp [hyr i hi1 hi2 hfr hacc]) hI₀
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, hyf, hym, hyl, -⟩ := hIy
  rw [Nat.sub_self, List.drop_zero] at hyl
  wram_exec
  simp only [hf]
  refine ⟨by wfin [hyf], by wfin [hyf], fun q hq => by wram_simp [hym q hq], ?_⟩
  wram_simp
  exact hyl

/-! ### `arrayOfList` -/

/-- One step of `arrayOfList`: copy the head word of the list at `t3` to `t1`, and move on. -/
def l2aBody : Code .standard R := ram[
  t0 ← t3 + one; t2 ← *t0; *t1 ← t2; t1 ← t1 + one; t9 ← t9 + one; t0 ← t0 + one; t3 ← *t0;
  t5 ← *t3 ]

/-- `arrayOfList`: copy the element words to the cells after the frontier, then the count. -/
def arrayOfListP : Code .standard R := ram[
  t3 ← a0; t9 ← zero; t4 ← frontier; t1 ← t4 + one; t5 ← *t3;
  ⟪.loop (.eq t5 one) l2aBody⟫; *t4 ← t9; accR ← t4; frontier ← t1 ]

/-- The loop invariant of `arrayOfList` after `j` elements. -/
def L2AInv (w f : ℕ) (x : Data R) (a : Ty) (l : List a.denote) (j : ℕ) (y : Data R) : Prop :=
  y.regs t4 = f ∧ y.regs t9 = j ∧ y.regs t1 = f + 1 + j ∧ y.regs frontier = f ∧
    (∀ q < f, y.mem q = x.mem q) ∧ ValAt w x.mem f (.list a) (l.drop j) (y.regs t3) ∧
    y.regs t5 = x.mem (y.regs t3) ∧
    (∀ (i : ℕ) (_ : i < j) (hl : i < l.length), ValAt w x.mem f a l[i] (y.mem (f + 1 + i))) ∧
    FrameLo x y

theorem arrayOfListP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {l : List a.denote}
    (hl : ValAt w x.mem (x.regs frontier) (.list a) l (x.regs a0))
    (hfit : Fits w (x.regs frontier + 15 * (l.length + 1))) :
    ∃ y, ExecWithin w arrayOfListP x y (15 * (l.length + 1)) ∧
      Grows x y (15 * (l.length + 1)) ∧
      ValAt w y.mem (y.regs frontier) (.array a) l.toArray (y.regs accR) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hl hfit
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hpl : x.regs a0 < f := hl.lt
  refine exists_grows (by decide) ?_
  unfold arrayOfListP
  wram_exec [hf, ho, hz]
  refine WP.name fun y₀ hy₀ => ?_
  have hI₀ : L2AInv w f x a l 0 y₀ := by
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf], fun q hq => by wram_simp,
      by wram_simp; exact hl, by wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi1 hi2 hfr hacc => ?_⟩
    have := lt31_ne hi2 t1
    have := lt31_ne hi2 t3
    have := lt31_ne hi2 t4
    have := lt31_ne hi2 t5
    have := lt31_ne hi2 t9
    wram_simp
  obtain ⟨y, hy, hIy⟩ := loop_steps l.length 8 (L2AInv w f x a l) (cond := .eq t5 one)
    (body := l2aBody) (fun y hy => by
      obtain ⟨-, -, -, -, -, hyl, hy5, -, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
      rw [List.drop_length] at hyl
      simp only [Cond.holds_eq, hy5, hyo, hyl.2]
      omega)
    (fun j hj y hy => by
      obtain ⟨hy4, hy9, hy1, hyf, hym, hyl, hy5, hyel, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
      rw [List.drop_eq_getElem_cons hj] at hyl
      obtain ⟨p, hp⟩ : ∃ p, y.regs t3 = p := ⟨_, rfl⟩
      rw [hp] at hyl hy5
      obtain ⟨hp3, hp1, hel, hrest⟩ := hyl
      have hq : x.mem (p + 2) < f := hrest.lt
      have hr1 : y.mem (p + 1) = x.mem (p + 1) := hym _ (by omega)
      have hr2 : y.mem (p + 1 + 1) = x.mem (p + 2) := hym _ (by omega)
      have hfp1 : Fits w (p + 1) := hfit.of_le (by omega)
      have hfp2 : Fits w (p + 1 + 1) := hfit.of_le (by omega)
      have hfj1 : Fits w (f + 1 + j + 1) := hfit.of_le (by omega)
      have hj1 : Fits w (j + 1) := hfit.of_le (by omega)
      refine ⟨by simp only [Cond.holds_eq, hy5, hp1, hyo], ?_⟩
      unfold l2aBody
      wram_exec [hp, hyo, hr1, hr2, hy1, hy9]
      refine ⟨by wram_simp [hy4], by wram_simp, by wram_simp; omega, by wram_simp [hyf],
        fun q hq' => ?_, ?_, ?_, fun i hi hil => ?_, fun i hi1 hi2 hfr hacc => ?_⟩
      · wram_simp [hym q hq']
      · wram_simp
        exact hrest
      · wram_simp
        rw [hym _ hq]
      · rcases (by omega : i < j ∨ i = j) with hij | rfl
        · wram_simp
          exact hyel i hij hil
        · wram_simp
          exact hel
      · have := lt31_ne hi2 t0
        have := lt31_ne hi2 t1
        have := lt31_ne hi2 t2
        have := lt31_ne hi2 t3
        have := lt31_ne hi2 t5
        have := lt31_ne hi2 t9
        wram_simp [hyr i hi1 hi2 hfr hacc]) hI₀
  refine WP.of_execWithin hy ?_
  obtain ⟨hy4, hy9, hy1, hyf, hym, -, -, hyel, -⟩ := hIy
  have hfn : Fits w (f + 1 + l.length) := hfit.of_le (by omega)
  wram_exec [hy4, hy9, hy1]
  simp only [hf]
  have hm : ∀ q < f, Function.update y.mem f l.length q = x.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), hym q hq]
  refine ⟨by wfin, by wfin, fun q hq => by wram_simp [hym q hq], ?_⟩
  wram_simp
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  simp only [List.size_toArray] at hi
  rw [Function.update_of_ne (by omega), List.getElem_toArray]
  exact ValAt.mono (m := x.mem) (fun q hq => hm q hq) (by omega) _ _ _ (by
    have := hyel i hi hi
    exact (ValAt.mono (m := x.mem) (fun q hq => rfl) le_rfl _ _ _ this))

/-! ### `arrayMk` -/

/-- One step of `arrayMk`: write the word of `a1`. -/
def mkBody : Code .standard R := ram[ *t1 ← a1; t1 ← t1 + one; t6 ← t6 + one ]

/-- `arrayMk`: the count as a word `k`, the size cell, and `k` copies of the word of `a1`. -/
def arrayMkP : Code .standard R := ram[
  t9 ← a0; ⟪toWordC⟫; t4 ← frontier; *t4 ← t8; t1 ← t4 + one; t6 ← zero;
  ⟪.loop (.lt t6 t8) mkBody⟫; accR ← t4; frontier ← t1 ]

/-- The loop invariant of `arrayMk` after `j` writes. -/
def MkInv (f k v : ℕ) (x : Data R) (j : ℕ) (y : Data R) : Prop :=
  y.regs t6 = j ∧ y.regs t8 = k ∧ y.regs t4 = f ∧ y.regs t1 = f + 1 + j ∧ y.mem f = k ∧
    (∀ q < f, y.mem q = x.mem q) ∧ (∀ i < j, y.mem (f + 1 + i) = v) ∧ FrameLo x y

theorem arrayMkP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {a : Ty} {k : ℕ}
    {v : a.denote} (hk : ValAt w x.mem (x.regs frontier) .nat k (x.regs a0))
    (hv : ValAt w x.mem (x.regs frontier) a v (x.regs a1)) (hD : digitLen w k ≤ D)
    (hfit : Fits w (x.regs frontier + (5 * k + 7 * D + 20))) :
    ∃ y, ExecWithin w arrayMkP x y (5 * k + 7 * D + 20) ∧ Grows x y (5 * k + 7 * D + 20) ∧
      ValAt w y.mem (y.regs frontier) (.array a) (Array.replicate k v) (y.regs accR) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hk hv hfit
  have hkf : Fits w k := hfit.of_le (by omega)
  have hf0' : Fits w f := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  refine exists_grows (by decide) ?_
  unfold arrayMkP
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by subst hy₁; exact ⟨by wram_simp [hb], by wram_simp [ho],
    by wram_simp [hz], by wram_simp [hf0]⟩
  wram_call (toWordC_spec hw hg₁ (N := k) (by subst hy₁; wram_simp [hf]; exact hk) hkf
    (by subst hy₁; wram_simp [hf]; exact hf0')) with y₂ ⟨h8, hm₂, hr₂⟩
  have hreg : ∀ i : Fin R, 16 ≤ i.val → i.val < 31 → y₂.regs i = x.regs i := by
    intro i hi1 hi2
    rw [hr₂ i (lt31_ne hi2 t5) (lt31_ne hi2 t6) (lt31_ne hi2 t7) (lt31_ne hi2 t8)]
    have := lt31_ne hi2 t9
    subst hy₁
    wram_simp
  have hf₂ : y₂.regs frontier = f := by rw [hreg frontier (by decide) (by decide), hf]
  have hz₂ : y₂.regs zero = 0 := by rw [hreg zero (by decide) (by decide), hz]
  have ho₂ : y₂.regs one = 1 := by rw [hreg one (by decide) (by decide), ho]
  have hm₂' : y₂.mem = x.mem := by rw [hm₂]; subst hy₁; rfl
  wram_exec [h8, hf₂, hz₂, ho₂]
  refine WP.name fun y₀ hy₀ => ?_
  have hI₀ : MkInv f k (x.regs a1) x 0 y₀ := by
    subst hy₀
    refine ⟨by wram_simp, by wram_simp [h8], by wram_simp, by wram_simp, by wram_simp,
      fun q hq => by wram_simp [hm₂'], fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi1 hi2 hfr hacc => ?_⟩
    have := lt31_ne hi2 t1
    have := lt31_ne hi2 t4
    have := lt31_ne hi2 t6
    wram_simp [hreg i hi1 hi2]
  obtain ⟨y, hy, hIy⟩ := loop_steps k 3 (MkInv f k (x.regs a1) x) (cond := .lt t6 t8)
    (body := mkBody) (fun y hy => by
      obtain ⟨hy6, hy8, -⟩ := hy
      simp only [Cond.holds_lt, hy6, hy8]
      omega)
    (fun j hj y hy => by
      obtain ⟨hy6, hy8, hy4, hy1, hyk, hym, hyv, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
      have hya : y.regs a1 = x.regs a1 := hyr a1 (by decide) (by decide) (by decide) (by decide)
      have hfj : Fits w (f + 1 + j + 1) := hfit.of_le (by omega)
      have hj1 : Fits w (j + 1) := hfit.of_le (by omega)
      refine ⟨by simp only [Cond.holds_lt, hy6, hy8]; omega, ?_⟩
      unfold mkBody
      wram_exec [hy1, hyo, hy6, hya]
      refine ⟨by wram_simp, by wram_simp [hy8], by wram_simp [hy4], by wram_simp; omega, ?_,
        fun q hq => ?_, fun i hi => ?_, fun i hi1 hi2 hfr hacc => ?_⟩
      · wram_simp [hyk]
      · wram_simp [hym q hq]
      · rcases (by omega : i < j ∨ i = j) with hij | rfl
        · wram_simp
          exact hyv i hij
        · wram_simp
      · have := lt31_ne hi2 t1
        have := lt31_ne hi2 t6
        wram_simp [hyr i hi1 hi2 hfr hacc]) hI₀
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, hy4, hy1, hyk, hym, hyv, -⟩ := hIy
  wram_exec [hy4, hy1]
  simp only [hf]
  refine ⟨by wfin, by wfin, fun q hq => by wram_simp [hym q hq], ?_⟩
  wram_simp
  refine ⟨by simp, by simp [hyk], fun i hi => ?_⟩
  simp only [Array.size_replicate] at hi
  rw [hyv i hi, Array.getElem_replicate]
  exact ValAt.mono (fun q hq => hym q hq) (by omega) _ _ _ hv

/-! ### Default values -/

/-- The number of cells of the default value of a type, as `defaultCode` allocates it. -/
def dsz : Ty → ℕ
  | .unit => 0
  | .bool => 0
  | .prod a b => dsz a + dsz b + 3
  | _ => 1

/-- The instruction bound of `defaultCode`. -/
def dtime : Ty → ℕ
  | .unit => 1
  | .bool => 1
  | .prod a b => dtime a + dtime b + 13
  | _ => 4

theorem dsz_le_dtime : ∀ a : Ty, dsz a ≤ dtime a
  | .unit => by decide
  | .bool => by decide
  | .nat => by decide
  | .list _ => by simp [dsz, dtime]
  | .array _ => by simp [dsz, dtime]
  | .option _ => by simp [dsz, dtime]
  | .prod a b => by
    have := dsz_le_dtime a
    have := dsz_le_dtime b
    simp only [dsz, dtime]
    omega

/-- **The default value** of a type, allocated at the frontier: the word `0` for `unit` and
`bool`, the cell `[0]` for `nat`, lists, arrays and options, and for a pair the two components,
a cell saving the first, and the pair cell. -/
def defaultCode : Ty → Code .standard R
  | .unit => ram[ accR ← zero ]
  | .bool => ram[ accR ← zero ]
  | .prod a b => ram[
      ⟪defaultCode a⟫; t0 ← frontier; *t0 ← accR; frontier ← t0 + one; ⟪defaultCode b⟫;
      t1 ← #(dsz b + 1); t0 ← frontier; t0 ← t0 - t1; t2 ← *t0; t0 ← frontier; *t0 ← t2;
      t1 ← t0 + one; *t1 ← accR; accR ← t0; frontier ← t1 + one ]
  | _ => noneP

theorem defaultCode_prod (a b : Ty) : defaultCode (.prod a b) = ram[
      ⟪defaultCode a⟫; t0 ← frontier; *t0 ← accR; frontier ← t0 + one; ⟪defaultCode b⟫;
      t1 ← #(dsz b + 1); t0 ← frontier; t0 ← t0 - t1; t2 ← *t0; t0 ← frontier; *t0 ← t2;
      t1 ← t0 + one; *t1 ← accR; accR ← t0; frontier ← t1 + one ] := rfl

/-- The cell `[0]` at the frontier. -/
theorem noneP_cell {w : ℕ} {x : Data R} (hg : Glob w x) (hfit : Fits w (x.regs frontier + 1)) :
    ∃ y, ExecWithin w noneP x y 4 ∧ y.regs frontier = x.regs frontier + 1 ∧
      (∀ q < x.regs frontier, y.mem q = x.mem q) ∧ y.regs accR = x.regs frontier ∧
      y.mem (x.regs frontier) = 0 ∧ FrameLo x y := by
  obtain ⟨-, ho, hz, -⟩ := hg
  unfold noneP
  wram_exec [ho, hz]
  refine ⟨by wram_simp, fun q hq => by wram_simp, by wram_simp, by wram_simp,
    fun i hi1 hi2 hfr hacc => ?_⟩
  have := lt31_ne hi2 t0
  wram_simp

/-- **Default values**: `defaultCode a` allocates exactly `dsz a` cells and leaves the default
value of `a` in `accR`, within `dtime a` instructions. -/
theorem defaultCode_spec {w : ℕ} : ∀ (a : Ty) {x : Data R}, Glob w x →
    Fits w (x.regs frontier + dsz a) →
    ∃ y, ExecWithin w (defaultCode a) x y (dtime a) ∧
      y.regs frontier = x.regs frontier + dsz a ∧ (∀ q < x.regs frontier, y.mem q = x.mem q) ∧
      ValAt w y.mem (y.regs frontier) a a.default (y.regs accR) ∧ FrameLo x y
  | .unit, x, hg, _ => by
    obtain ⟨-, -, hz, -⟩ := hg
    unfold defaultCode
    wram_exec [hz]
    refine ⟨by wram_simp [dsz], fun q _ => by wram_simp, trivial, fun i hi1 hi2 hfr hacc => ?_⟩
    wram_simp
  | .bool, x, hg, _ => by
    obtain ⟨-, -, hz, -⟩ := hg
    unfold defaultCode
    wram_exec [hz]
    refine ⟨by wram_simp [dsz], fun q _ => by wram_simp, by wram_simp; rfl,
      fun i hi1 hi2 hfr hacc => ?_⟩
    wram_simp
  | .nat, x, hg, hfit => by
    obtain ⟨y, hy, h1, h2, h3, h4, h5⟩ := noneP_cell hg (hfit.of_le (by simp [dsz]))
    refine ⟨y, hy, h1, h2, ?_, h5⟩
    rw [h3, h1]
    show NatAt w y.mem (x.regs frontier) 0 (x.regs frontier + 1)
    exact ⟨holds_zero h4, by unfold blockEnd; simp⟩
  | .list a, x, hg, hfit => by
    obtain ⟨y, hy, h1, h2, h3, h4, h5⟩ := noneP_cell hg (hfit.of_le (by simp [dsz]))
    refine ⟨y, hy, h1, h2, ?_, h5⟩
    rw [h3, h1]
    exact ⟨by omega, h4⟩
  | .array a, x, hg, hfit => by
    obtain ⟨y, hy, h1, h2, h3, h4, h5⟩ := noneP_cell hg (hfit.of_le (by simp [dsz]))
    refine ⟨y, hy, h1, h2, ?_, h5⟩
    rw [h3, h1]
    exact ⟨by simp [Ty.default], by simpa [Ty.default] using h4, fun i hi => by
      simp [Ty.default] at hi⟩
  | .option a, x, hg, hfit => by
    obtain ⟨y, hy, h1, h2, h3, h4, h5⟩ := noneP_cell hg (hfit.of_le (by simp [dsz]))
    refine ⟨y, hy, h1, h2, ?_, h5⟩
    rw [h3, h1]
    exact ⟨by omega, h4⟩
  | .prod a b, x, hg, hfit => by
    obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
    rw [hf] at hfit
    simp only [dsz] at hfit
    obtain ⟨hb, ho, hz, hf0⟩ := hg
    rw [defaultCode_prod]
    wram_exec
    wram_call (defaultCode_spec a ⟨hb, ho, hz, hf0⟩ (by rw [hf]; exact hfit.of_le (by omega)))
      with y₁ ⟨hf₁, hm₁, hv₁, hr₁⟩
    rw [hf] at hf₁ hm₁
    have ho₁ : y₁.regs one = 1 := by rw [hr₁ one (by decide) (by decide) (by decide)
      (by decide), ho]
    have hfa : Fits w (f + dsz a + 1) := hfit.of_le (by omega)
    obtain ⟨wa, hwa⟩ : ∃ wa, y₁.regs accR = wa := ⟨_, rfl⟩
    rw [hf₁, hwa] at hv₁
    wram_exec [hf₁, hwa, ho₁]
    refine WP.name fun y₂ hy₂ => ?_
    have hg₂ : Glob w y₂ := by
      subst hy₂
      refine ⟨?_, ?_, ?_, by wram_simp⟩
      · wram_simp [hr₁ beta (by decide) (by decide) (by decide) (by decide), hb]
      · wram_simp [ho₁]
      · wram_simp [hr₁ zero (by decide) (by decide) (by decide) (by decide), hz]
    have hf₂ : y₂.regs frontier = f + dsz a + 1 := by subst hy₂; wram_simp
    wram_call (defaultCode_spec b hg₂ (by rw [hf₂]; exact hfit.of_le (by omega)))
      with y₃ ⟨hf₃, hm₃, hv₃, hr₃⟩
    rw [hf₂] at hf₃ hm₃
    obtain ⟨wb, hwb⟩ : ∃ wb, y₃.regs accR = wb := ⟨_, rfl⟩
    rw [hf₃, hwb] at hv₃
    have ho₃ : y₃.regs one = 1 := by
      rw [hr₃ one (by decide) (by decide) (by decide) (by decide)]; subst hy₂
      wram_simp [ho₁]
    have hsave : y₃.mem (f + dsz a) = wa := by
      rw [hm₃ _ (by omega)]; subst hy₂; wram_simp
    have hc1 : Fits w (dsz b + 1) := hfit.of_le (by omega)
    have hc2 : Fits w (f + dsz a + 1 + dsz b + 1) := hfit.of_le (by omega)
    have hc3 : Fits w (f + dsz a + 1 + dsz b + 1 + 1) := hfit.of_le (by omega)
    have hsub : f + dsz a + 1 + dsz b - (dsz b + 1) = f + dsz a := by omega
    wram_exec [hf₃, hsub, hsave, ho₃, hwb]
    simp only [dsz]
    have hm13 : ∀ q < f + dsz a, y₃.mem q = y₁.mem q := fun q hq => by
      rw [hm₃ q (by omega)]
      subst hy₂
      wram_simp
    refine ⟨by show _ ≤ dtime a + dtime b + 13; omega, by wram_simp [hf]; omega, fun q hq => ?_,
      ?_, fun i hi1 hi2 hfr hacc => ?_⟩
    · wram_simp [hf]
      rw [hm13 q (by omega), hm₁ q (by omega)]
    · wram_simp
      have hmw : ∀ q < f + dsz a + 1 + dsz b, Function.update (Function.update y₃.mem
          (f + dsz a + 1 + dsz b) wa) (f + dsz a + 1 + dsz b + 1) wb q = y₃.mem q :=
        fun q hq => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine ⟨by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact ValAt.mono (m := y₁.mem) (f := f + dsz a)
          (fun q hq => by rw [hmw q (by omega), hm13 q hq]) (by omega) _ _ _ hv₁
      · rw [show f + dsz a + 1 + dsz b + 1 = f + dsz a + 1 + dsz b + 1 from rfl,
          Function.update_self]
        exact ValAt.mono (m := y₃.mem) (f := f + dsz a + 1 + dsz b) hmw (by omega) _ _ _ hv₃
    · have := lt31_ne hi2 t0
      have := lt31_ne hi2 t1
      have := lt31_ne hi2 t2
      wram_simp [hr₃ i hi1 hi2 hfr hacc]
      subst hy₂
      wram_simp [hr₁ i hi1 hi2 hfr hacc]

/-! ### `arrayGet` -/

/-- `arrayGet`: compare the index at `a1` with the size of the array at `a0` (as a fresh block);
in range, read the element; otherwise allocate the default value. -/
def arrayGetP (a : Ty) : Code .standard R := ram[
  t9 ← *a0; ⟪ofWordC⟫; k0 ← a1; k1 ← t8; ⟪cmpC⟫;
  if t8 = zero then [ t9 ← a1; ⟪toWordC⟫; t0 ← a0 + one; t0 ← t0 + t8; accR ← *t0 ]
  else [ ⟪defaultCode a⟫ ] ]

theorem arrayGetP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {a : Ty}
    {arr : Array a.denote} {i : ℕ}
    (harr : ValAt w x.mem (x.regs frontier) (.array a) arr (x.regs a0))
    (hi : ValAt w x.mem (x.regs frontier) .nat i (x.regs a1)) (hD : digitLen w i ≤ D)
    (hfit : Fits w (x.regs frontier + (13 * D + 100 + dtime a))) :
    ∃ y, ExecWithin w (arrayGetP a) x y (13 * D + 100 + dtime a) ∧
      Grows x y (13 * D + 100 + dtime a) ∧
      ValAt w y.mem (y.regs frontier) a (arr.getD i a.default) (y.regs accR) := by
  have hdd := dsz_le_dtime a
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  obtain ⟨p, hpa⟩ : ∃ p, x.regs a0 = p := ⟨_, rfl⟩
  obtain ⟨q, hqa⟩ : ∃ q, x.regs a1 = q := ⟨_, rfl⟩
  rw [hf, hpa] at harr
  rw [hf, hqa] at hi
  rw [hf] at hfit
  obtain ⟨hp, hs, hel⟩ := harr
  change NatAt w x.mem q i f at hi
  have hnf : Fits w arr.size := hfit.of_le (by omega)
  refine exists_grows_lo ?_
  unfold arrayGetP
  wram_exec [hpa, hs]
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by subst hy₁; exact ⟨by wram_simp [hb], by wram_simp [ho],
    by wram_simp [hz], by wram_simp [hf0]⟩
  have hf₁ : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  have hm₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (ofWordC_spec hw hg₁ (v := arr.size) (by subst hy₁; wram_simp) hnf
    (by rw [hf₁]; exact hfit.of_le (by omega))) with y₂ ⟨h8, hS, hlt, hle, hmem₂, hout₂⟩
  rw [hf₁] at h8 hS hlt hle hmem₂
  have hreg₂ : ∀ j : Fin R, 16 ≤ j.val → j.val < 31 → j ≠ frontier → y₂.regs j = x.regs j := by
    intro j hj1 hj2 hfr
    rw [hout₂ j hj1 (lt31_ne hj2 t8) hfr]
    have := lt31_ne hj2 t9
    subst hy₁
    wram_simp
  have ha1₂ : y₂.regs a1 = q := by rw [hreg₂ a1 (by decide) (by decide) (by decide), hqa]
  wram_exec [ha1₂, h8]
  refine WP.name fun y₃ hy₃ => ?_
  have hm₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hf₃ : y₃.regs frontier = y₂.regs frontier := by subst hy₃; wram_simp
  have hS3 : digitLen w arr.size ≤ 3 := digitLen_le_three hw hnf
  wram_call (cmpC_spec hw (x := y₃) (A := i) (B := arr.size)
    (by rw [hm₃, hf₃]; subst hy₃; wram_simp
        exact (hi.mono_mem fun q' hq' => hmem₂ q' hq' ▸ by rw [hm₁]).mono (by omega))
    (by rw [hm₃, hf₃]; subst hy₃; wram_simp; exact hS)
    (by rw [hf₃]; exact hfit.of_le (by omega))) with y₄ ⟨hord, hmem₄, hout₄⟩
  have hreg₄ : ∀ j : Fin R, 16 ≤ j.val → j.val < 31 → j ≠ frontier → y₄.regs j = x.regs j := by
    intro j hj1 hj2 hfr
    rw [hout₄ j hj1 (lt31_ne hj2 t8), ← hreg₂ j hj1 hj2 hfr]
    have := ne_bank hj1 k0
    have := ne_bank hj1 k1
    subst hy₃
    wram_simp
  have hz₄ : y₄.regs zero = 0 := by rw [hreg₄ zero (by decide) (by decide) (by decide), hz]
  have hf₄ : y₄.regs frontier = y₂.regs frontier := by
    rw [hout₄ frontier (by decide) (by decide), hf₃]
  have hm₄ : ∀ q' < f, y₄.mem q' = x.mem q' := fun q' hq' => by
    rw [hmem₄, hm₃, hmem₂ q' hq', hm₁]
  by_cases hin : i < arr.size
  · have h8' : y₄.regs t8 = 0 := by rw [hord]; simp [hin]
    have ha1₄ : y₄.regs a1 = q := by rw [hreg₄ a1 (by decide) (by decide) (by decide), hqa]
    have ha0₄ : y₄.regs a0 = p := by rw [hreg₄ a0 (by decide) (by decide) (by decide), hpa]
    wram_exec [h8', hz₄, ha1₄]
    refine WP.name fun y₅ hy₅ => ?_
    have hg₅ : Glob w y₅ := by
      subst hy₅
      refine ⟨?_, ?_, ?_, ?_⟩
      · wram_simp [hreg₄ beta (by decide) (by decide) (by decide), hb]
      · wram_simp [hreg₄ one (by decide) (by decide) (by decide), ho]
      · wram_simp [hz₄]
      · wram_simp [hf₄]; omega
    have hif : Fits w i := hnf.of_le hin.le
    wram_call (toWordC_spec hw hg₅ (N := i)
      (by subst hy₅; wram_simp [ha1₄, hf₄]
          exact (hi.mono_mem fun q' hq' => hm₄ q' hq').mono (by omega))
      hif (by subst hy₅; wram_simp [hf₄]; exact hfit.of_le (by omega)))
      with y₆ ⟨h8₆, hm₆, hr₆⟩
    have ha0₆ : y₆.regs a0 = p := by
      rw [hr₆ a0 (by decide) (by decide) (by decide) (by decide)]; subst hy₅; wram_simp [ha0₄]
    have ho₆ : y₆.regs one = 1 := by
      rw [hr₆ one (by decide) (by decide) (by decide) (by decide)]; subst hy₅
      wram_simp [hreg₄ one (by decide) (by decide) (by decide), ho]
    have hf₆ : y₆.regs frontier = y₂.regs frontier := by
      rw [hr₆ frontier (by decide) (by decide) (by decide) (by decide)]; subst hy₅
      wram_simp [hf₄]
    have hrd : y₆.mem (p + 1 + i) = x.mem (p + 1 + i) := by
      rw [hm₆]; subst hy₅; wram_simp [hm₄ (p + 1 + i) (by omega)]
    have hp1 : Fits w (p + 1) := hfit.of_le (by omega)
    have hp2 : Fits w (p + 1 + i) := hfit.of_le (by omega)
    wram_exec [ha0₆, ho₆, h8₆, hrd]
    simp only [hf]
    have hm₆' : ∀ q' < f, y₆.mem q' = x.mem q' := fun q' hq' => by
      rw [hm₆]; subst hy₅; wram_simp [hm₄ q' hq']
    refine ⟨by wfin [hf₆], by wfin [hf₆], fun q' hq' => ?_, fun j hj1 hj2 hfr hacc => ?_, ?_⟩
    · wram_simp [hm₆' q' hq']
    · have := lt31_ne hj2 t0
      have := lt31_ne hj2 t9
      wram_simp [hr₆ j (lt31_ne hj2 t5) (lt31_ne hj2 t6) (lt31_ne hj2 t7) (lt31_ne hj2 t8)]
      subst hy₅
      wram_simp [hreg₄ j hj1 hj2 hfr]
    · wram_simp [hf₆]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hin, Option.getD_some]
      exact ValAt.mono hm₆' (by omega) _ _ _ (hel i hin)
  · have h8' : y₄.regs t8 ≠ 0 := by rw [hord]; split_ifs <;> omega
    wram_exec [h8', hz₄]
    have hg₄ : Glob w y₄ := ⟨by rw [hreg₄ beta (by decide) (by decide) (by decide), hb],
      by rw [hreg₄ one (by decide) (by decide) (by decide), ho], hz₄, by rw [hf₄]; omega⟩
    wram_call (defaultCode_spec a hg₄ (by rw [hf₄]; exact hfit.of_le (by omega)))
      with y₅ ⟨hf₅, hm₅, hv₅, hr₅⟩
    simp only [hf]
    refine ⟨by omega, by wfin [hf₅, hf₄], by wfin [hf₅, hf₄], fun q' hq' => by
      rw [hm₅ q' (by omega), hm₄ q' hq'], fun j hj1 hj2 hfr hacc => ?_, ?_⟩
    · rw [hr₅ j hj1 hj2 hfr hacc, hreg₄ j hj1 hj2 hfr]
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
      exact hv₅

end ShortestVectorLIP.WordRAM.Bab16
