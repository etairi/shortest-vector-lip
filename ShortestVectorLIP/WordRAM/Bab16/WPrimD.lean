import ShortestVectorLIP.WordRAM.Bab16.WPrimC

/-!
# [Bab16], route A, stage 2: `arrayUpdate`

The word-RAM code of the primitive `arrayUpdate` of graph-iso-lean's cost language
(`docs/notes/Bab16-comp-handoff.md`, §3): copy the array at `a0` to the frontier, store its size as
a block, and apply the writes of the list at `a1` in order, each index compared (`NatCmp`) with
the size and converted to a word (`toWordC`) when in range. It runs within
`9 n + |ws| (13 D + 62) + 60` instructions for an array of size `n`, writes `ws` and indices of at
most `D` digits. No numbered lemma of the paper corresponds to this file; it serves the removal of
the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

theorem size_applyWrites {a : Ty} : ∀ (ws : List (ℕ × a.denote)) (arr : Array a.denote),
    (Prim.applyWrites arr ws).size = arr.size
  | [], _ => rfl
  | w :: ws, arr => by
    rw [show Prim.applyWrites arr (w :: ws) =
      Prim.applyWrites (arr.setIfInBounds w.1 w.2) ws from rfl, size_applyWrites ws,
      Array.size_setIfInBounds]

theorem applyWrites_take_succ {a : Ty} (arr : Array a.denote) (ws : List (ℕ × a.denote)) {k : ℕ}
    (hk : k < ws.length) : Prim.applyWrites arr (ws.take (k + 1)) =
      (Prim.applyWrites arr (ws.take k)).setIfInBounds ws[k].1 ws[k].2 := by
  unfold Prim.applyWrites
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  rfl

/-! ### The copy -/

/-- Copy element `t6` of the array at `t3` to the array at `t10`. -/
def copyBody : Code .standard R := ram[
  t0 ← t3 + t6; t0 ← t0 + one; t1 ← *t0; t0 ← t10 + t6; t0 ← t0 + one; *t0 ← t1;
  t6 ← t6 + one ]

/-- One write: compare the index of the head pair of the list at `t3` with the size block at
`t11`; in range, store the value word in the array at `t10`; then move to the tail. -/
def updBody : Code .standard R := ram[
  t0 ← t3 + one; t0 ← *t0; t1 ← *t0; t0 ← t0 + one; t2 ← *t0; k0 ← t1; k1 ← t11; ⟪cmpC⟫;
  if t8 = zero then [ t9 ← t1; ⟪toWordC⟫; t0 ← t10 + one; t0 ← t0 + t8; *t0 ← t2 ]
  else [ t0 ← zero ];
  t0 ← t3 + one; t0 ← t0 + one; t3 ← *t0; t4 ← *t3 ]

/-- `arrayUpdate`. -/
def arrayUpdateP : Code .standard R := ram[
  t3 ← a0; t12 ← *t3; t10 ← frontier; *t10 ← t12; t6 ← zero;
  ⟪.loop (.lt t6 t12) copyBody⟫; t0 ← t10 + t12; frontier ← t0 + one; t9 ← t12; ⟪ofWordC⟫;
  t11 ← t8; t3 ← a1; t4 ← *t3; ⟪.loop (.eq t4 one) updBody⟫; accR ← t10 ]

/-- The invariant of the copy after `j` elements. -/
def CopyInv (f p n : ℕ) (x : Data R) (j : ℕ) (y : Data R) : Prop :=
  y.regs t6 = j ∧ y.regs t12 = n ∧ y.regs t3 = p ∧ y.regs t10 = f ∧ y.regs frontier = f ∧
    y.mem f = n ∧ (∀ q < f, y.mem q = x.mem q) ∧
    (∀ i < j, y.mem (f + 1 + i) = x.mem (p + 1 + i)) ∧ FrameLo x y

/-- The invariant of the writes after `k` of them. -/
def UpdInv (w f g S : ℕ) (x : Data R) (a : Ty) (arr : Array a.denote)
    (ws : List (ℕ × a.denote)) (k : ℕ) (y : Data R) : Prop :=
  y.regs t10 = f ∧ y.regs t11 = S ∧ y.regs frontier = g ∧ y.mem f = arr.size ∧
    (∀ q < f, y.mem q = x.mem q) ∧ NatAt w y.mem S arr.size g ∧
    ValAt w x.mem f (.list (.prod .nat a)) (ws.drop k) (y.regs t3) ∧
    y.regs t4 = x.mem (y.regs t3) ∧
    (∀ (i : ℕ) (hi : i < (Prim.applyWrites arr (ws.take k)).size),
      ValAt w x.mem f a (Prim.applyWrites arr (ws.take k))[i] (y.mem (f + 1 + i))) ∧
    FrameLo x y

theorem updBody_step {w D f g : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {a : Ty}
    {arr : Array a.denote} {ws : List (ℕ × a.denote)} (hS : f + 1 + arr.size ≤ g)
    (hfg : f < g) (hfit : Fits w g) (hD : ∀ wr ∈ ws, digitLen w wr.1 ≤ D) {k : ℕ}
    (hk : k < ws.length) {y : Data R}
    (hy : UpdInv w f g (f + 1 + arr.size) x a arr ws k y) :
    (Cond.eq t4 one).Holds y ∧ ∃ z, ExecWithin w updBody y z (13 * D + 60) ∧
      UpdInv w f g (f + 1 + arr.size) x a arr ws (k + 1) z := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨hy10, hy11, hyf, hyn, hym, hyS, hyl, hy4, hyel, hyr⟩ := hy
  have hyo : y.regs one = 1 := by rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
  have hyz : y.regs zero = 0 := by
    rw [hyr zero (by decide) (by decide) (by decide) (by decide), hz]
  rw [List.drop_eq_getElem_cons hk] at hyl
  obtain ⟨c, hc⟩ : ∃ c, y.regs t3 = c := ⟨_, rfl⟩
  rw [hc] at hyl hy4
  obtain ⟨hc3, hc1, hpair, hrest⟩ := hyl
  obtain ⟨pp, hpp⟩ : ∃ pp, x.mem (c + 1) = pp := ⟨_, rfl⟩
  rw [hpp] at hpair
  obtain ⟨hpp2, hidx, hval⟩ := hpair
  obtain ⟨ib, hib⟩ : ∃ ib, x.mem pp = ib := ⟨_, rfl⟩
  obtain ⟨vw, hvw⟩ : ∃ vw, x.mem (pp + 1) = vw := ⟨_, rfl⟩
  rw [hib] at hidx
  rw [hvw] at hval
  change NatAt w x.mem ib ws[k].1 f at hidx
  have hDk : digitLen w ws[k].1 ≤ D := hD _ (List.getElem_mem hk)
  have hsz : (Prim.applyWrites arr (ws.take k)).size = arr.size := size_applyWrites _ _
  have hnfit : Fits w arr.size := hfit.of_le (by omega)
  have hS3 : digitLen w arr.size ≤ 3 := digitLen_le_three hw hnfit
  have hr1 : y.mem (c + 1) = pp := by rw [hym _ (by omega), hpp]
  have hr2 : y.mem pp = ib := by rw [hym _ (by omega), hib]
  have hr3 : y.mem (pp + 1) = vw := by rw [hym _ (by omega), hvw]
  have hr4 : y.mem (c + 1 + 1) = x.mem (c + 2) := hym _ (by omega)
  have hq : x.mem (c + 2) < f := hrest.lt
  have hr5 : y.mem (x.mem (c + 2)) = x.mem (x.mem (c + 2)) := hym _ hq
  have hfc1 : Fits w (c + 1) := hfit.of_le (by omega)
  have hfc2 : Fits w (c + 1 + 1) := hfit.of_le (by omega)
  have hfp1 : Fits w (pp + 1) := hfit.of_le (by omega)
  refine ⟨by simp only [Cond.holds_eq, hy4, hc1, hyo], ?_⟩
  unfold updBody
  wram_exec [hc, hyo, hr1, hr2, hr3, hy11]
  refine WP.name fun y₁ hy₁ => ?_
  have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hf₁ : y₁.regs frontier = g := by subst hy₁; wram_simp [hyf]
  wram_call (cmpC_spec hw (x := y₁) (A := ws[k].1) (B := arr.size)
    (by rw [hm₁, hf₁]; subst hy₁; wram_simp
        exact (hidx.mono_mem fun q hq => hym q hq).mono (by omega))
    (by rw [hm₁, hf₁]; subst hy₁; wram_simp; exact hyS)
    (by rw [hf₁]; exact hfit)) with y₂ ⟨hord, hmem₂, hout₂⟩
  have hreg₂ : ∀ j : Fin R, 16 ≤ j.val → j.val < 31 → y₂.regs j = y.regs j := by
    intro j hj1 hj2
    rw [hout₂ j hj1 (lt31_ne hj2 t8)]
    have := ne_bank hj1 k0
    have := ne_bank hj1 k1
    have := lt31_ne hj2 t0
    have := lt31_ne hj2 t1
    have := lt31_ne hj2 t2
    subst hy₁
    wram_simp
  have hz₂ : y₂.regs zero = 0 := by rw [hreg₂ zero (by decide) (by decide), hyz]
  have ho₂ : y₂.regs one = 1 := by rw [hreg₂ one (by decide) (by decide), hyo]
  have h1₂ : y₂.regs t1 = ib := by rw [hout₂ t1 (by decide) (by decide)]; subst hy₁; wram_simp
  have h2₂ : y₂.regs t2 = vw := by rw [hout₂ t2 (by decide) (by decide)]; subst hy₁; wram_simp
  have h3₂ : y₂.regs t3 = c := by rw [hout₂ t3 (by decide) (by decide)]; subst hy₁; wram_simp [hc]
  have h10₂ : y₂.regs t10 = f := by
    rw [hout₂ t10 (by decide) (by decide)]; subst hy₁; wram_simp [hy10]
  have h11₂ : y₂.regs t11 = f + 1 + arr.size := by
    rw [hout₂ t11 (by decide) (by decide)]; subst hy₁; wram_simp [hy11]
  have hf₂ : y₂.regs frontier = g := by rw [hout₂ frontier (by decide) (by decide), hf₁]
  have hm₂ : y₂.mem = y.mem := by rw [hmem₂, hm₁]
  have hrd4 : y₂.mem (c + 1 + 1) = x.mem (c + 2) := by rw [hm₂, hr4]
  -- the new array content
  have hnew : ∀ (i : ℕ) (hi : i < (Prim.applyWrites arr (ws.take (k + 1))).size),
      (Prim.applyWrites arr (ws.take (k + 1)))[i] = if ws[k].1 = i then ws[k].2 else
        (Prim.applyWrites arr (ws.take k))[i]'(by
          rw [hsz]; rw [size_applyWrites] at hi; exact hi) := by
    intro i hi
    simp only [applyWrites_take_succ arr ws hk]
    rw [Array.getElem_setIfInBounds]
  have hsz' : (Prim.applyWrites arr (ws.take (k + 1))).size = arr.size := size_applyWrites _ _
  by_cases hin : ws[k].1 < arr.size
  · have h8 : y₂.regs t8 = 0 := by rw [hord]; simp [hin]
    have hif : Fits w ws[k].1 := hnfit.of_le hin.le
    wram_exec [h8, hz₂, h1₂]
    refine WP.name fun y₃ hy₃ => ?_
    have hg₃ : Glob w y₃ := by
      subst hy₃
      refine ⟨?_, ?_, ?_, ?_⟩
      · wram_simp [hreg₂ beta (by decide) (by decide),
          hyr beta (by decide) (by decide) (by decide) (by decide), hb]
      · wram_simp [ho₂]
      · wram_simp [hz₂]
      · wram_simp [hf₂]; omega
    wram_call (toWordC_spec hw hg₃ (N := ws[k].1)
      (by subst hy₃; wram_simp [hf₂, hm₂]
          exact (hidx.mono_mem fun q hq => hym q hq).mono (by omega))
      hif (by subst hy₃; wram_simp [hf₂]; exact hfit)) with y₄ ⟨h8₄, hm₄, hr₄⟩
    have hreg₄ : ∀ j : Fin R, j ≠ t5 → j ≠ t6 → j ≠ t7 → j ≠ t8 → j ≠ t9 →
        y₄.regs j = y₂.regs j := by
      intro j h5 h6 h7 h8' h9
      rw [hr₄ j h5 h6 h7 h8']
      subst hy₃
      wram_simp
    have hfa : Fits w (f + 1 + ws[k].1) := hfit.of_le (by omega)
    have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
    have hm₄' : y₄.mem = y.mem := by rw [hm₄]; subst hy₃; wram_simp [hm₂]
    have hrd4' : y₄.mem (c + 1 + 1) = x.mem (c + 2) := by rw [hm₄', hr4]
    wram_exec [h8₄, hreg₄ t10 (by decide) (by decide) (by decide) (by decide) (by decide),
      h10₂, hreg₄ one (by decide) (by decide) (by decide) (by decide) (by decide), ho₂,
      hreg₄ t2 (by decide) (by decide) (by decide) (by decide) (by decide), h2₂,
      hreg₄ t3 (by decide) (by decide) (by decide) (by decide) (by decide), h3₂]
    have hSz : ∀ q, f + 1 + arr.size ≤ q → Function.update y₄.mem (f + 1 + ws[k].1) vw q =
        y.mem q := fun q hq => by rw [Function.update_of_ne (by omega), hm₄']
    refine ⟨by wram_simp [hreg₄ t10 (by decide) (by decide) (by decide) (by decide) (by decide),
        h10₂],
      by wram_simp [hreg₄ t11 (by decide) (by decide) (by decide) (by decide) (by decide), h11₂],
      by wram_simp [hreg₄ frontier (by decide) (by decide) (by decide) (by decide) (by decide),
        hf₂],
      by wram_simp [hm₄', hyn], fun q hq => by wram_simp [hm₄', hym q hq], ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp
      exact ⟨hyS.1.of_eqOn fun q hq _ => hSz q hq, hyS.2⟩
    · wram_simp [hrd4']
      exact hrest
    · wram_simp [hrd4', hm₄', hym _ hq]
    · intro i hi
      rw [hnew i hi]
      split_ifs with heq
      · subst heq
        wram_simp
        exact hval
      · wram_simp [hm₄']
        exact hyel i (by rw [hsz]; rw [hsz'] at hi; exact hi)
    · intro j hj1 hj2 hfr hacc
      have := lt31_ne hj2 t0
      have := lt31_ne hj2 t3
      have := lt31_ne hj2 t4
      wram_simp [hreg₄ j (lt31_ne hj2 t5) (lt31_ne hj2 t6) (lt31_ne hj2 t7) (lt31_ne hj2 t8)
        (lt31_ne hj2 t9), hreg₂ j hj1 hj2, hyr j hj1 hj2 hfr hacc]
  · have h8 : y₂.regs t8 ≠ 0 := by rw [hord]; split_ifs <;> omega
    wram_exec [h8, hz₂, h3₂, ho₂, hrd4]
    refine ⟨by wram_simp [h10₂], by wram_simp [h11₂], by wram_simp [hf₂], by wram_simp [hm₂, hyn],
      fun q hq => by wram_simp [hm₂, hym q hq], ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hm₂]
      exact hyS
    · wram_simp
      exact hrest
    · wram_simp [hm₂, hym _ hq]
    · intro i hi
      rw [hnew i hi]
      split_ifs with heq
      · rw [hsz'] at hi
        omega
      · wram_simp [hm₂]
        exact hyel i (by rw [hsz]; rw [hsz'] at hi; exact hi)
    · intro j hj1 hj2 hfr hacc
      have := lt31_ne hj2 t0
      have := lt31_ne hj2 t3
      have := lt31_ne hj2 t4
      wram_simp [hreg₂ j hj1 hj2, hyr j hj1 hj2 hfr hacc]

theorem arrayUpdateP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {a : Ty}
    {arr : Array a.denote} {ws : List (ℕ × a.denote)}
    (harr : ValAt w x.mem (x.regs frontier) (.array a) arr (x.regs a0))
    (hws : ValAt w x.mem (x.regs frontier) (.list (.prod .nat a)) ws (x.regs a1))
    (hD : ∀ wr ∈ ws, digitLen w wr.1 ≤ D)
    (hfit : Fits w (x.regs frontier + (9 * arr.size + ws.length * (13 * D + 62) + 60))) :
    ∃ y, ExecWithin w arrayUpdateP x y (9 * arr.size + ws.length * (13 * D + 62) + 60) ∧
      Grows x y (9 * arr.size + ws.length * (13 * D + 62) + 60) ∧
      ValAt w y.mem (y.regs frontier) (.array a) (Prim.applyWrites arr ws) (y.regs accR) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  obtain ⟨p, hpa⟩ : ∃ p, x.regs a0 = p := ⟨_, rfl⟩
  rw [hf, hpa] at harr
  rw [hf] at hws hfit
  obtain ⟨hp, hs, hel⟩ := harr
  have hf1 : Fits w (f + 1 + arr.size + 4) := hfit.of_le (by omega)
  refine exists_grows_lo ?_
  unfold arrayUpdateP
  wram_exec [hpa, hs, hf, hz]
  refine WP.name fun y₀ hy₀ => ?_
  have hI₀ : CopyInv f p arr.size x 0 y₀ := by
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf],
      by wram_simp, fun q hq => by wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j hj1 hj2 hfr hacc => ?_⟩
    have := lt31_ne hj2 t3
    have := lt31_ne hj2 t6
    have := lt31_ne hj2 t10
    have := lt31_ne hj2 t12
    wram_simp
  obtain ⟨y₁, hy₁, hI₁⟩ := loop_steps arr.size 7 (CopyInv f p arr.size x)
    (cond := .lt t6 t12) (body := copyBody) (fun y hy => by
      obtain ⟨hy6, hy12, -⟩ := hy
      simp only [Cond.holds_lt, hy6, hy12]
      omega)
    (fun j hj y hy => by
      obtain ⟨hy6, hy12, hy3, hy10, hyf, hyn, hym, hyc, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
      have hrd : y.mem (p + j + 1) = x.mem (p + 1 + j) := by
        rw [show p + j + 1 = p + 1 + j by omega, hym _ (by omega)]
      have h1 : Fits w (p + j) := hfit.of_le (by omega)
      have h2 : Fits w (p + j + 1) := hfit.of_le (by omega)
      have h3 : Fits w (f + j) := hfit.of_le (by omega)
      have h4 : Fits w (f + j + 1) := hfit.of_le (by omega)
      have h5 : Fits w (j + 1) := hfit.of_le (by omega)
      refine ⟨by simp only [Cond.holds_lt, hy6, hy12]; omega, ?_⟩
      unfold copyBody
      wram_exec [hy3, hy6, hyo, hrd, hy10]
      refine ⟨by wram_simp, by wram_simp [hy12], by wram_simp [hy3], by wram_simp [hy10],
        by wram_simp [hyf], by wram_simp [hyn], fun q hq => by wram_simp [hym q hq],
        fun i hi => ?_, fun i hi1 hi2 hfr hacc => ?_⟩
      · rcases (by omega : i < j ∨ i = j) with hij | rfl
        · wram_simp [hyc i hij]
        · wram_simp
      · have := lt31_ne hi2 t0
        have := lt31_ne hi2 t1
        have := lt31_ne hi2 t6
        wram_simp [hyr i hi1 hi2 hfr hacc]) hI₀
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨-, hy12, hy3, hy10, hyf, hyn, hym, hyc, hyr⟩ := hI₁
  have hfn : Fits w (f + arr.size) := hfit.of_le (by omega)
  have hfn1 : Fits w (f + arr.size + 1) := hfit.of_le (by omega)
  have hnf : Fits w arr.size := hfit.of_le (by omega)
  have hyo₁ : y₁.regs one = 1 := by
    rw [hyr one (by decide) (by decide) (by decide) (by decide), ho]
  wram_exec [hy10, hy12, hyo₁]
  refine WP.name fun y₂ hy₂ => ?_
  have hg₂ : Glob w y₂ := by
    subst hy₂
    refine ⟨?_, ?_, ?_, by wram_simp⟩
    · wram_simp [hyr beta (by decide) (by decide) (by decide) (by decide), hb]
    · wram_simp [hyr one (by decide) (by decide) (by decide) (by decide), ho]
    · wram_simp [hyr zero (by decide) (by decide) (by decide) (by decide), hz]
  have hf₂ : y₂.regs frontier = f + arr.size + 1 := by subst hy₂; wram_simp
  wram_call (ofWordC_spec hw hg₂ (v := arr.size) (by subst hy₂; wram_simp [hy12]) hnf
    (by rw [hf₂]; exact hfit.of_le (by omega))) with y₃ ⟨h8₃, hS₃, hlt₃, hle₃, hm₃, hr₃⟩
  rw [hf₂] at h8₃ hS₃ hlt₃ hle₃ hm₃
  obtain ⟨g, hg₃⟩ : ∃ g, y₃.regs frontier = g := ⟨_, rfl⟩
  rw [hg₃] at hS₃ hlt₃ hle₃
  have hreg₃ : ∀ j : Fin R, 16 ≤ j.val → j.val < 31 → j ≠ frontier → j ≠ accR →
      y₃.regs j = x.regs j := by
    intro j hj1 hj2 hfr hacc
    rw [hr₃ j hj1 (lt31_ne hj2 t8) hfr]
    have := lt31_ne hj2 t0
    have := lt31_ne hj2 t9
    subst hy₂
    wram_simp [hyr j hj1 hj2 hfr hacc]
  have ha1₃ : y₃.regs a1 = x.regs a1 := hreg₃ a1 (by decide) (by decide) (by decide) (by decide)
  have h10₃ : y₃.regs t10 = f := by
    rw [hr₃ t10 (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hy10]
  have hm₃' : ∀ q < f + arr.size + 1, y₃.mem q = y₁.mem q := fun q hq => by
    rw [hm₃ q hq]; subst hy₂; rfl
  have hws' : x.regs a1 < f := hws.lt
  wram_exec [h8₃, ha1₃, hm₃' _ (show x.regs a1 < f + arr.size + 1 by omega), hym _ hws']
  refine WP.name fun y₄ hy₄ => ?_
  have hI₄ : UpdInv w f g (f + 1 + arr.size) x a arr ws 0 y₄ := by
    have hmf : y₃.mem f = arr.size := by rw [hm₃' f (by omega), hyn]
    have hmq : ∀ q < f, y₃.mem q = x.mem q := fun q hq => by
      rw [hm₃' q (by omega), hym q hq]
    subst hy₄
    refine ⟨by wram_simp [h10₃], ?_, by wram_simp [hg₃], by wram_simp [hmf],
      fun q hq => by wram_simp [hmq q hq], ?_, ?_, by wram_simp, fun i hi => ?_,
      fun j hj1 hj2 hfr hacc => ?_⟩
    · wram_simp [h8₃]
      omega
    · wram_simp
      rw [show f + 1 + arr.size = f + arr.size + 1 by omega]
      exact hS₃
    · wram_simp
      exact hws
    · simp only [List.take_zero] at hi ⊢
      have hi' : i < arr.size := hi
      have hmi : y₃.mem (f + 1 + i) = y₁.mem (f + 1 + i) := hm₃' _ (by omega)
      wram_simp [hmi]
      rw [hyc i hi']
      exact hel i hi'
    · have := lt31_ne hj2 t3
      have := lt31_ne hj2 t4
      have := lt31_ne hj2 t11
      wram_simp [hreg₃ j hj1 hj2 hfr hacc]
  have hgx : Glob w x := ⟨hb, ho, hz, hf0⟩
  obtain ⟨y, hy, hIy⟩ := loop_steps ws.length (13 * D + 60)
    (UpdInv w f g (f + 1 + arr.size) x a arr ws) (cond := .eq t4 one) (body := updBody)
    (fun y hy => by
      obtain ⟨-, -, -, -, -, -, hyl, hy4, -, hyr'⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr' one (by decide) (by decide) (by decide) (by decide), ho]
      rw [List.drop_length] at hyl
      simp only [Cond.holds_eq, hy4, hyo, hyl.2]
      omega)
    (fun k hk y hy => updBody_step hw hgx (by omega) (by omega)
      (hfit.of_le (by omega)) hD hk hy) hI₄
  refine WP.of_execWithin hy ?_
  obtain ⟨hy10', -, hyf', hyn', hym', -, -, -, hyel', hyr'⟩ := hIy
  rw [List.take_length] at hyel'
  have hTeq : ws.length * (13 * D + 60 + 2) = ws.length * (13 * D + 62) := by ring
  wram_exec [hy10']
  simp only [hf]
  have hsz := size_applyWrites ws arr
  refine ⟨by wfin [hyf'], by wfin [hyf'], fun q hq => by wram_simp [hym' q hq],
    fun j hj1 hj2 hfr hacc => ?_, ?_⟩
  · wram_simp [hyr' j hj1 hj2 hfr hacc]
  · wram_simp [hyf']
    refine ⟨by omega, by rw [hsz, hyn'], fun i hi => ?_⟩
    exact ValAt.mono (fun q hq => hym' q hq) (by omega) _ _ _ (hyel' i hi)

end ShortestVectorLIP.WordRAM.Bab16
