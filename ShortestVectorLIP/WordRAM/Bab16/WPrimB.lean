import ShortestVectorLIP.WordRAM.Bab16.WPrimA

/-!
# [Bab16], route A, stage 2: list primitives

The word-RAM code of the list primitives of graph-iso-lean's cost language that scan a list
(`docs/notes/Bab16-comp-handoff.md`, §3): `reverse` and `append` (both by `revOnto`, which conses
the elements of one list onto another, so `xs ++ ys = (xs.reverse).reverse ++ ys`), `length` and
`range`. Each runs within a constant times its charge `Prim.cost`, plus the digit count of a
multi-word argument. No numbered lemma of the paper corresponds to this file; it serves the
removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- Scratch. -/
abbrev t10 : Fin R := 42
/-- Scratch. -/
abbrev t11 : Fin R := 43
/-- Scratch. -/
abbrev t12 : Fin R := 44

/-! ### Loops with a ghost counter -/

/-- **A loop of `n` iterations**: the invariant `I k` holds after `k` iterations, the condition
holds before each of the first `n` and fails after the last. -/
theorem loop_steps {w : ℕ} {cond : Cond R} {body : Code .standard R} (n T : ℕ)
    (I : ℕ → Data R → Prop) (hexit : ∀ y, I n y → ¬cond.Holds y)
    (hstep : ∀ k < n, ∀ y, I k y → cond.Holds y ∧ ∃ z, ExecWithin w body y z T ∧ I (k + 1) z)
    {x : Data R} (hx : I 0 x) :
    ∃ y, ExecWithin w (.loop cond body) x y (n * (T + 2) + 2) ∧ I n y := by
  have key : ∀ d k, k + d = n → ∀ y, I k y →
      ∃ z, ExecWithin w (.loop cond body) y z (d * (T + 2) + 2) ∧ I n z := by
    intro d
    induction d with
    | zero =>
      intro k hk y hy
      rw [Nat.add_zero] at hk
      subst hk
      exact ⟨y, (ExecWithin.loop_exit (hexit y hy)).mono (by omega), hy⟩
    | succ d ih =>
      intro k hk y hy
      obtain ⟨hc, z, hz, hIz⟩ := hstep k (by omega) y hy
      obtain ⟨u, hu, hIu⟩ := ih (k + 1) (by omega) z hIz
      exact ⟨u, (ExecWithin.loop_iter hc hz hu).mono (by rw [Nat.succ_mul]; omega), hIu⟩
  exact key n 0 (by omega) x hx

/-! ### Lists in memory -/

theorem ListRep.lt {α : Type} {m : ℕ → ℕ} {f : ℕ} {P : α → ℕ → Prop} :
    ∀ {l : List α} {p : ℕ}, ListRep m f P l p → p < f
  | [], _, h => h.1
  | _ :: _, _, h => by have := h.1; omega

/-- The first `k + 1` elements of a list, reversed, are its element `k` before the first `k`
reversed. -/
theorem reverse_take_succ {α : Type} (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp

/-! ### Reversing onto a list -/

/-- One element: cons the head of the list at `t3` onto the list at `t4`, and move `t3` to the
tail. -/
def revBody : Code .standard R := ram[
  t0 ← t3 + one; t1 ← *t0; t0 ← t0 + one; t3 ← *t0;
  t0 ← frontier; *t0 ← one; t2 ← t0 + one; *t2 ← t1; t2 ← t2 + one; *t2 ← t4; t4 ← t0;
  frontier ← t2 + one; t5 ← *t3 ]

/-- Cons the elements of the list at `t3` onto the list at `t4`, in reverse. -/
def revOnto : Code .standard R := .seq ram[ t5 ← *t3 ] (.loop (.eq t5 one) revBody)

/-- The loop invariant of `revOnto` after `k` elements. -/
def RevInv (w f : ℕ) (x : Data R) (a : Ty) (l acc : List a.denote) (k : ℕ) (y : Data R) : Prop :=
  y.regs frontier = f + 3 * k ∧ (∀ q < f, y.mem q = x.mem q) ∧
    ValAt w y.mem (y.regs frontier) (.list a) (l.drop k) (y.regs t3) ∧
    ValAt w y.mem (y.regs frontier) (.list a) ((l.take k).reverse ++ acc) (y.regs t4) ∧
    y.regs t5 = y.mem (y.regs t3) ∧
    ∀ j : Fin R, 16 ≤ j.val → j ≠ t0 → j ≠ t1 → j ≠ t2 → j ≠ t3 → j ≠ t4 → j ≠ t5 →
      j ≠ frontier → y.regs j = x.regs j

theorem revBody_step {w f : ℕ} {x : Data R} (hg : Glob w x) {a : Ty}
    {l acc : List a.denote} (hfit : Fits w (f + 3 * l.length)) {k : ℕ} (hk : k < l.length)
    {y : Data R} (hy : RevInv w f x a l acc k y) :
    (Cond.eq t5 one).Holds y ∧
      ∃ z, ExecWithin w revBody y z 13 ∧ RevInv w f x a l acc (k + 1) z := by
  obtain ⟨hyf, hym, hyl, hya, hy5, hyr⟩ := hy
  obtain ⟨-, ho, -, -⟩ := hg
  have hyo : y.regs one = 1 := by
    rw [hyr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), ho]
  rw [List.drop_eq_getElem_cons hk] at hyl
  obtain ⟨p, hp⟩ : ∃ p, y.regs t3 = p := ⟨_, rfl⟩
  obtain ⟨g, hgf⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, y.regs t4 = r := ⟨_, rfl⟩
  rw [hp, hgf] at hyl
  rw [hgf, hr] at hya
  obtain ⟨hp3, hp1, hel, hrest⟩ := hyl
  obtain ⟨e, he⟩ : ∃ e, y.mem (p + 1) = e := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, y.mem (p + 2) = q := ⟨_, rfl⟩
  rw [he] at hel
  rw [hq] at hrest
  have hqg : q < g := hrest.lt
  have hk3 : 3 * (k + 1) ≤ 3 * l.length := by omega
  have hfg1 : Fits w (g + 1) := hfit.of_le (by omega)
  have hfg2 : Fits w (g + 1 + 1) := hfit.of_le (by omega)
  have hfg3 : Fits w (g + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfp1 : Fits w (p + 1) := hfit.of_le (by omega)
  have hfp2 : Fits w (p + 1 + 1) := hfit.of_le (by omega)
  have he' : y.mem (p + 1 + 1) = q := by rw [← hq]
  refine ⟨by simp only [Cond.holds_eq, hy5, hp, hp1, hyo], ?_⟩
  unfold revBody
  wram_exec [hp, hyo, he, he', hgf, hr]
  have hm : ∀ q' < g, Function.update (Function.update (Function.update y.mem g 1) (g + 1) e)
      (g + 1 + 1) r q' = y.mem q' := fun q' hq' => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨?_, fun q' hq' => ?_, ?_, ?_, ?_, fun j hj h0 h1 h2 h3 h4 h5 hfr => ?_⟩
  · wram_simp
    omega
  · wram_simp
    exact hym q' hq'
  · wram_simp
    exact ValAt.mono hm (by omega) _ _ _ hrest
  · wram_simp
    rw [reverse_take_succ l hk, List.cons_append]
    refine ⟨by omega, by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self], ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact ValAt.mono hm (by omega) _ _ _ hel
    · rw [show g + 2 = g + 1 + 1 by omega, Function.update_self]
      exact ValAt.mono hm (by omega) _ _ _ hya
  · wram_simp
  · wram_simp [hyr j hj h0 h1 h2 h3 h4 h5 hfr]

/-- **Reversing onto a list.** From the list `l` at `t3` and `acc` at `t4`, `revOnto` leaves
`l.reverse ++ acc` at `t4`, allocating `3 |l|` cells, within `15 |l| + 3` instructions. -/
theorem revOnto_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {l acc : List a.denote}
    (hl : ValAt w x.mem (x.regs frontier) (.list a) l (x.regs t3))
    (hacc : ValAt w x.mem (x.regs frontier) (.list a) acc (x.regs t4))
    (hfit : Fits w (x.regs frontier + 3 * l.length)) :
    ∃ y, ExecWithin w revOnto x y (15 * l.length + 3) ∧
      y.regs frontier = x.regs frontier + 3 * l.length ∧
      (∀ q < x.regs frontier, y.mem q = x.mem q) ∧
      ValAt w y.mem (y.regs frontier) (.list a) (l.reverse ++ acc) (y.regs t4) ∧
      ∀ j : Fin R, 16 ≤ j.val → j ≠ t0 → j ≠ t1 → j ≠ t2 → j ≠ t3 → j ≠ t4 → j ≠ t5 →
        j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hl hacc hfit ⊢
  have h₀ : ExecWithin w (ram[ t5 ← *t3 ] : Code .standard R) x
      (x.set t5 (x.mem (x.regs t3))) 1 :=
    ExecWithin.load
  have hI₀ : RevInv w f x a l acc 0 (x.set t5 (x.mem (x.regs t3))) := by
    refine ⟨by wram_simp [hf], fun q _ => rfl, ?_, ?_, by wram_simp, fun j hj h0 h1 h2 h3 h4 h5
      hfr => by wram_simp⟩
    · wram_simp [hf]
      exact hl
    · wram_simp [hf]
      exact hacc
  obtain ⟨y, hy, hIy⟩ := loop_steps l.length 13 (RevInv w f x a l acc) (cond := .eq t5 one)
    (body := revBody) (fun y hy => by
      obtain ⟨hyf, -, hyl, -, hy5, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), hg.2.1]
      rw [List.drop_length] at hyl
      simp only [Cond.holds_eq, hy5, hyo, hyl.2]
      omega)
    (fun k hk y hy => revBody_step hg hfit hk hy) hI₀
  obtain ⟨hyf, hym, -, hya, -, hyr⟩ := hIy
  rw [List.take_length] at hya
  refine ⟨y, (h₀.seq hy).mono (by omega), hyf, hym, hya, fun j hj h0 h1 h2 h3 h4 h5 hfr => ?_⟩
  rw [hyr j hj h0 h1 h2 h3 h4 h5 hfr]

/-! ### `reverse` and `append` -/

/-- `reverse`: the list at `a0` reversed onto a fresh `[]`. -/
def reverseP : Code .standard R := ram[
  t0 ← frontier; *t0 ← zero; t4 ← t0; frontier ← t0 + one; t3 ← a0; ⟪revOnto⟫; accR ← t4 ]

/-- `append`: the list at `a0` reversed onto `[]`, and the result reversed onto the list at
`a1`. -/
def appendP : Code .standard R := ram[
  t0 ← frontier; *t0 ← zero; t4 ← t0; frontier ← t0 + one; t3 ← a0; ⟪revOnto⟫; t3 ← t4;
  t4 ← a1; ⟪revOnto⟫; accR ← t4 ]

/-- The data after allocating `[]` at the frontier `f` into `t4` and loading `a0` into `t3`. -/
theorem nilSetup {w f : ℕ} {x : Data R} (hg : Glob w x) {a : Ty}
    {l : List a.denote} (hl : ValAt w x.mem f (.list a) l (x.regs a0)) :
    let y := ((((x.set t0 f).write f 0).set t4 f).set frontier (f + 1)).set t3 (x.regs a0)
    Glob w y ∧ y.regs frontier = f + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ValAt w y.mem (y.regs frontier) (.list a) l (y.regs t3) ∧
      ValAt w y.mem (y.regs frontier) (.list a) [] (y.regs t4) ∧
      ∀ j : Fin R, 16 ≤ j.val → j ≠ t0 → j ≠ t3 → j ≠ t4 → j ≠ frontier → y.regs j = x.regs j := by
  intro y
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  have hm : ∀ q < f, y.mem q = x.mem q := fun q hq => by
    simp only [y]
    wram_simp
  refine ⟨⟨by simp only [y]; wram_simp [hb], by simp only [y]; wram_simp [ho],
    by simp only [y]; wram_simp [hz], by simp only [y]; wram_simp⟩, by simp only [y]; wram_simp,
    hm, ?_, ?_, fun j hj h0 h3 h4 hfr => ?_⟩
  · simp only [y]
    wram_simp
    exact ValAt.mono (fun q hq => Function.update_of_ne (by omega) _ _) (by omega) _ _ _ hl
  · simp only [y]
    wram_simp
    exact ⟨by omega, by simp⟩
  · simp only [y]
    wram_simp

theorem reverseP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {l : List a.denote}
    (hl : ValAt w x.mem (x.regs frontier) (.list a) l (x.regs a0))
    (hfit : Fits w (x.regs frontier + 15 * (l.length + 1))) :
    ∃ y, ExecWithin w reverseP x y (15 * (l.length + 1)) ∧ Grows x y (15 * (l.length + 1)) ∧
      ValAt w y.mem (y.regs frontier) (.list a) l.reverse (y.regs accR) := by
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hl hfit
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  obtain ⟨hg₁, hf₁, hm₁, hl₁, hn₁, hr₁⟩ := nilSetup hg hl
  refine exists_grows (by decide) ?_
  unfold reverseP
  wram_exec [hf, hg.2.1, hg.2.2.1]
  refine WP.name fun y₁ hy₁ => ?_
  rw [← hy₁] at hg₁ hf₁ hm₁ hl₁ hn₁ hr₁
  wram_call (revOnto_spec hg₁ hl₁ hn₁ (by rw [hf₁]; exact hfit.of_le (by omega)))
    with y ⟨hyf, hym, hya, hyr⟩
  wram_exec
  simp only [hf]
  rw [hf₁] at hyf
  refine ⟨by wfin [hyf], by wfin [hyf], fun q hq => ?_, ?_⟩
  · wram_simp [hym q (by omega), hm₁ q hq]
  · wram_simp
    simpa using hya

theorem appendP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {l l' : List a.denote}
    (hl : ValAt w x.mem (x.regs frontier) (.list a) l (x.regs a0))
    (hl' : ValAt w x.mem (x.regs frontier) (.list a) l' (x.regs a1))
    (hfit : Fits w (x.regs frontier + 30 * (l.length + 1))) :
    ∃ y, ExecWithin w appendP x y (30 * (l.length + 1)) ∧ Grows x y (30 * (l.length + 1)) ∧
      ValAt w y.mem (y.regs frontier) (.list a) (l ++ l') (y.regs accR) := by
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hl hl' hfit
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  obtain ⟨hg₁, hf₁, hm₁, hl₁, hn₁, hr₁⟩ := nilSetup hg hl
  refine exists_grows (by decide) ?_
  unfold appendP
  wram_exec [hf, hg.2.1, hg.2.2.1]
  refine WP.name fun y₁ hy₁ => ?_
  rw [← hy₁] at hg₁ hf₁ hm₁ hl₁ hn₁ hr₁
  wram_call (revOnto_spec hg₁ hl₁ hn₁ (by rw [hf₁]; exact hfit.of_le (by omega)))
    with y₂ ⟨hyf₂, hym₂, hya₂, hyr₂⟩
  rw [hf₁] at hyf₂
  have hg₂ : Glob w y₂ := by
    obtain ⟨hb, ho, hz, -⟩ := hg₁
    refine ⟨?_, ?_, ?_, by omega⟩
    · rw [hyr₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hb]
    · rw [hyr₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), ho]
    · rw [hyr₂ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hz]
  have ha1 : y₂.regs a1 = x.regs a1 := by
    rw [hyr₂ a1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hr₁ a1 (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  have hl'₂ : ValAt w y₂.mem (y₂.regs frontier) (.list a) l' (y₂.regs a1) := by
    rw [ha1]
    refine ValAt.mono (fun q hq => ?_) (by omega) _ _ _ hl'
    rw [hym₂ q (by omega), hm₁ q hq]
  rw [List.append_nil] at hya₂
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hg₃ : Glob w y₃ := by
    obtain ⟨hb, ho, hz, hf0⟩ := hg₂
    subst hy₃
    exact ⟨by wram_simp [hb], by wram_simp [ho], by wram_simp [hz], by wram_simp [hf0]⟩
  have hf₃ : y₃.regs frontier = y₂.regs frontier := by subst hy₃; wram_simp
  have hm₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (revOnto_spec hg₃ (l := l.reverse) (acc := l')
    (by rw [hm₃, hf₃]; subst hy₃; wram_simp; exact hya₂)
    (by rw [hm₃, hf₃]; subst hy₃; wram_simp; exact hl'₂)
    (by rw [hf₃, hyf₂, List.length_reverse]; exact hfit.of_le (by omega)))
    with y ⟨hyf, hym, hya, hyr⟩
  rw [hf₃, hyf₂, List.length_reverse] at hyf
  simp only [List.length_reverse]
  wram_exec
  simp only [hf]
  refine ⟨by wfin [hyf], by wfin [hyf], fun q hq => ?_, ?_⟩
  · wram_simp [hym q (by omega), hm₃, hym₂ q (by omega), hm₁ q hq]
  · wram_simp
    simpa using hya

/-! ### `length` -/

/-- One step of `length`: move to the tail and count. -/
def lenBody : Code .standard R := ram[
  t0 ← t3 + one; t0 ← t0 + one; t3 ← *t0; t9 ← t9 + one; t5 ← *t3 ]

/-- `length`: count the cells of the list at `a0`, then store the count as a block. -/
def lengthP : Code .standard R :=
  .seq ram[ t3 ← a0; t9 ← zero; t5 ← *t3 ]
    (.seq (.loop (.eq t5 one) lenBody) ram[ ⟪ofWordC⟫; accR ← t8 ])

/-- The loop invariant of `length` after `k` cells. -/
def LenInv (w : ℕ) (x : Data R) (a : Ty) (l : List a.denote) (k : ℕ) (y : Data R) : Prop :=
  y.mem = x.mem ∧ y.regs t9 = k ∧
    ValAt w x.mem (x.regs frontier) (.list a) (l.drop k) (y.regs t3) ∧
    y.regs t5 = x.mem (y.regs t3) ∧
    ∀ j : Fin R, 16 ≤ j.val → j ≠ t0 → j ≠ t3 → j ≠ t5 → j ≠ t9 → y.regs j = x.regs j

theorem lengthP_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {a : Ty}
    {l : List a.denote} (hl : ValAt w x.mem (x.regs frontier) (.list a) l (x.regs a0))
    (hfit : Fits w (x.regs frontier + 50 * (l.length + 1))) :
    ∃ y, ExecWithin w lengthP x y (50 * (l.length + 1)) ∧ Grows x y (50 * (l.length + 1)) ∧
      ValAt w y.mem (y.regs frontier) .nat l.length (y.regs accR) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  refine exists_grows (by decide) ?_
  have h₀ : ExecWithin w (ram[ t3 ← a0; t9 ← zero; t5 ← *t3 ] : Code .standard R) x
      (((x.set t3 (x.regs a0)).set t9 0).set t5 (x.mem (x.regs a0))) 3 := by
    wram_exec [hz]
  have hI₀ : LenInv w x a l 0 (((x.set t3 (x.regs a0)).set t9 0).set t5 (x.mem (x.regs a0))) := by
    refine ⟨rfl, by wram_simp, by wram_simp; exact hl, by wram_simp, fun j hj h0 h3 h5 h9 => ?_⟩
    wram_simp
  obtain ⟨y, hy, hIy⟩ := loop_steps l.length 5 (LenInv w x a l) (cond := .eq t5 one)
    (body := lenBody) (fun y hy => by
      obtain ⟨-, -, hyl, hy5, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide) (by decide), ho]
      rw [List.drop_length] at hyl
      simp only [Cond.holds_eq, hy5, hyo, hyl.2]
      omega)
    (fun k hk y hy => by
      obtain ⟨hym, hy9, hyl, hy5, hyr⟩ := hy
      have hyo : y.regs one = 1 := by
        rw [hyr one (by decide) (by decide) (by decide) (by decide) (by decide), ho]
      rw [List.drop_eq_getElem_cons hk] at hyl
      obtain ⟨p, hp⟩ : ∃ p, y.regs t3 = p := ⟨_, rfl⟩
      rw [hp] at hyl hy5
      obtain ⟨hp3, hp1, -, hrest⟩ := hyl
      have hf1 : Fits w (p + 1) := hfit.of_le (by omega)
      have hf2 : Fits w (p + 1 + 1) := hfit.of_le (by omega)
      have hk1 : Fits w (k + 1) := hfit.of_le (by omega)
      have hp2 : x.mem (p + 1 + 1) = x.mem (p + 2) := rfl
      refine ⟨by simp only [Cond.holds_eq, hy5, hp1, hyo], ?_⟩
      unfold lenBody
      wram_exec [hp, hyo, hym, hy9, hp2]
      refine ⟨by wram_simp [hym], by wram_simp, by wram_simp; exact hrest, by wram_simp,
        fun j hj h0 h3 h5 h9 => ?_⟩
      wram_simp [hyr j hj h0 h3 h5 h9]) hI₀
  obtain ⟨hym, hy9, -, -, hyr⟩ := hIy
  have hreg : ∀ j : Fin R, 16 ≤ j.val → j ≠ t0 → j ≠ t3 → j ≠ t5 → j ≠ t9 →
      y.regs j = x.regs j := hyr
  have hyf : y.regs frontier = f := by
    rw [hreg frontier (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  have hgy : Glob w y := by
    refine ⟨?_, ?_, ?_, by omega⟩
    · rw [hreg beta (by decide) (by decide) (by decide) (by decide) (by decide), hb]
    · rw [hreg one (by decide) (by decide) (by decide) (by decide) (by decide), ho]
    · rw [hreg zero (by decide) (by decide) (by decide) (by decide) (by decide), hz]
  obtain ⟨z, hz, hz8, hzn, hzlt, hzle, hzm, hzr⟩ := ofWordC_spec hw hgy hy9
    (hfit.of_le (by omega)) (by rw [hyf, ← hf]; exact hfit.of_le (by omega))
  rw [hyf] at hz8 hzn hzlt hzle hzm
  have hacc : ExecWithin w (ram[ accR ← t8 ] : Code .standard R) z (z.set accR (z.regs t8)) 1 :=
    ExecWithin.copy
  refine ⟨_, (h₀.seq (hy.seq (hz.seq hacc))).mono (by omega), ?_, ?_, fun q hq => ?_, ?_⟩
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (by decide), hf]
    omega
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (by decide), hf]
    omega
  · simp only [Data.set_mem]
    rw [hzm q (by omega), hym]
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne (by decide), Function.update_self, hz8]
    exact hzn

/-! ### `range` -/

/-- One step of `range`: cons the block of `t6 - 1` onto the list at `t4`. -/
def rangeBody : Code .standard R := ram[
  t6 ← t6 - one; t9 ← t6; ⟪ofWordC⟫; t0 ← frontier; *t0 ← one; t2 ← t0 + one; *t2 ← t8;
  t2 ← t2 + one; *t2 ← t4; t4 ← t0; frontier ← t2 + one ]

/-- The loop of `range`, from `t6 = k` down to `0`. -/
def rangeLoop : Code .standard R := .loop (.lt zero t6) rangeBody

/-- `range`: the block at `a0` as a word `k`, then `[]` and `k` conses. -/
def rangeP : Code .standard R := ram[
  t9 ← a0; ⟪toWordC⟫; t6 ← t8; t0 ← frontier; *t0 ← zero; t4 ← t0; frontier ← t0 + one;
  ⟪rangeLoop⟫; accR ← t4 ]

/-- The registers `16, …, 30` other than the frontier and the accumulator keep their values. -/
def FrameLo (x y : Data R) : Prop :=
  ∀ j : Fin R, 16 ≤ j.val → j.val < 31 → j ≠ frontier → j ≠ accR → y.regs j = x.regs j

theorem FrameLo.glob {w : ℕ} {x y : Data R} (h : FrameLo x y) (hx : Glob w x)
    (hf : x.regs frontier ≤ y.regs frontier) : Glob w y := by
  obtain ⟨hb, ho, hz, hf0⟩ := hx
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [h beta (by decide) (by decide) (by decide) (by decide), hb]
  · rw [h one (by decide) (by decide) (by decide) (by decide), ho]
  · rw [h zero (by decide) (by decide) (by decide) (by decide), hz]

/-- The loop invariant of `range` after `j` conses. -/
def RangeInv (w k f : ℕ) (x : Data R) (j : ℕ) (y : Data R) : Prop :=
  y.regs t6 = k - j ∧ f < y.regs frontier ∧ y.regs frontier ≤ f + 1 + 7 * j ∧
    (∀ q < f, y.mem q = x.mem q) ∧
    ValAt w y.mem (y.regs frontier) (.list .nat) (List.range' (k - j) j) (y.regs t4) ∧
    FrameLo x y

theorem rangeBody_step {w k f : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x)
    (hf : x.regs frontier = f) (hfit : Fits w (f + 1 + 7 * k)) {j : ℕ} (hj : j < k) {y : Data R}
    (hy : RangeInv w k f x j y) :
    (Cond.lt zero t6).Holds y ∧
      ∃ z, ExecWithin w rangeBody y z 51 ∧ RangeInv w k f x (j + 1) z := by
  obtain ⟨hy6, hyf, hyf', hym, hyl, hyr⟩ := hy
  have hgy : Glob w y := hyr.glob hg (by omega)
  obtain ⟨hb, ho, hz, -⟩ := hgy
  refine ⟨by simp only [Cond.holds_lt, hz, hy6]; omega, ?_⟩
  obtain ⟨g, hg'⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hg'] at hyf hyf' hyl
  have hk1 : Fits w (k - j - 1) := hfit.of_le (by omega)
  unfold rangeBody
  wram_exec [hy6, ho]
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by subst hy₁; exact ⟨by wram_simp [hb], by wram_simp [ho],
    by wram_simp [hz], by wram_simp [hg']; omega⟩
  have hf₁ : y₁.regs frontier = g := by subst hy₁; wram_simp [hg']
  wram_call (ofWordC_spec hw hg₁ (v := k - j - 1) (by subst hy₁; wram_simp) hk1
    (by rw [hf₁]; exact hfit.of_le (by omega))) with y₂ ⟨h8, hnat, hlt, hle, hmem, hout⟩
  rw [hf₁] at h8 hnat hlt hle hmem
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, y₂.regs frontier = g₂ := ⟨_, rfl⟩
  rw [hg₂] at hnat hlt hle
  have ho₂ : y₂.regs one = 1 := by
    rw [hout one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [ho]
  have h4₂ : y₂.regs t4 = y.regs t4 := by
    rw [hout t4 (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have hf21 : Fits w (g₂ + 1) := hfit.of_le (by omega)
  have hf22 : Fits w (g₂ + 1 + 1) := hfit.of_le (by omega)
  have hf23 : Fits w (g₂ + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hg₂, ho₂, h8, h4₂]
  have hm : ∀ q < g₂, Function.update (Function.update (Function.update y₂.mem g₂ 1) (g₂ + 1) g)
      (g₂ + 1 + 1) (y.regs t4) q = y₂.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
  refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_, fun i hi1 hi2 hfr hacc => ?_⟩
  · wram_simp
    have h6₂ : y₂.regs t6 = k - j - 1 := by
      rw [hout t6 (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
    rw [h6₂]
    omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp [hmem q (by omega), hm₁, hym q hq]
  · wram_simp
    have hr : List.range' (k - (j + 1)) (j + 1) = (k - j - 1) :: List.range' (k - j) j := by
      have e1 : k - (j + 1) = k - j - 1 := by omega
      have e2 : k - j = k - j - 1 + 1 := by omega
      rw [e1, List.range'_succ, ← e2]
    rw [hr]
    refine ⟨by omega, by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self], ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact ValAt.mono hm (by omega) _ _ _ hnat
    · rw [show g₂ + 2 = g₂ + 1 + 1 by omega, Function.update_self]
      refine ValAt.mono hm (by omega) _ _ _ (ValAt.mono (fun q hq => ?_) (by omega) _ _ _ hyl)
      rw [hmem q hq, hm₁]
  · have e6 : i ≠ t6 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
    have e9 : i ≠ t9 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
    have e0 : i ≠ t0 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
    have e2 : i ≠ t2 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
    have e4 : i ≠ t4 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
    have e8 : i ≠ t8 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
    wram_simp
    rw [hout i hi1 e8 hfr, ← hyr i hi1 hi2 hfr hacc]
    subst hy₁
    wram_simp

theorem rangeP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {k : ℕ}
    (hk : ValAt w x.mem (x.regs frontier) .nat k (x.regs a0)) (hD : digitLen w k ≤ D)
    (hfit : Fits w (x.regs frontier + (53 * k + 7 * D + 20))) :
    ∃ y, ExecWithin w rangeP x y (53 * k + 7 * D + 20) ∧ Grows x y (53 * k + 7 * D + 20) ∧
      ValAt w y.mem (y.regs frontier) (.list .nat) (List.range k) (y.regs accR) := by
  obtain ⟨hb, ho, hz, hf0⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hk hfit
  have hkf : Fits w k := hfit.of_le (by omega)
  have hf0' : Fits w f := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  refine exists_grows (by decide) ?_
  unfold rangeP
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by subst hy₁; exact ⟨by wram_simp [hb], by wram_simp [ho],
    by wram_simp [hz], by wram_simp [hf0]⟩
  wram_call (toWordC_spec hw hg₁ (N := k) (by subst hy₁; wram_simp [hf]; exact hk) hkf
    (by subst hy₁; wram_simp [hf]; exact hf0')) with y₂ ⟨h8, hm₂, hr₂⟩
  have hf₂ : y₂.regs frontier = f := by
    rw [hr₂ frontier (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  have hz₂ : y₂.regs zero = 0 := by
    rw [hr₂ zero (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hz]
  have ho₂ : y₂.regs one = 1 := by
    rw [hr₂ one (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [ho]
  wram_exec [h8, hf₂, hz₂, ho₂]
  refine WP.name fun y₃ hy₃ => ?_
  have hI₀ : RangeInv w k f x 0 y₃ := by
    subst hy₃
    refine ⟨by wfin, by wfin, by wfin, fun q hq => ?_, ?_,
      fun i hi1 hi2 hfr hacc => ?_⟩
    · wram_simp [hm₂]
      subst hy₁
      rfl
    · wram_simp
      exact ⟨by omega, by simp⟩
    · have e6 : i ≠ t6 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e0 : i ≠ t0 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e4 : i ≠ t4 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e5 : i ≠ t5 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e7 : i ≠ t7 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e8 : i ≠ t8 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e9 : i ≠ t9 := fun h => by rw [h] at hi2; exact absurd hi2 (by decide)
      have e6' : i ≠ t6 := e6
      wram_simp
      rw [hr₂ i e5 e6' e7 e8]
      subst hy₁
      wram_simp
  obtain ⟨y, hy, hIy⟩ := loop_steps k 51 (RangeInv w k f x) (cond := .lt zero t6)
    (body := rangeBody) (fun y hy => by
      obtain ⟨hy6, -, -, -, -, hyr⟩ := hy
      have hzy : y.regs zero = 0 := by
        rw [hyr zero (by decide) (by decide) (by decide) (by decide), hz]
      simp only [Cond.holds_lt, hzy, hy6]
      omega)
    (fun j hj y hy => rangeBody_step hw ⟨hb, ho, hz, hf0⟩ hf (hfit.of_le (by omega)) hj hy) hI₀
  unfold rangeLoop
  refine WP.of_execWithin hy ?_
  obtain ⟨-, hyf, hyf', hym, hyl, -⟩ := hIy
  rw [Nat.sub_self, ← List.range_eq_range'] at hyl
  wram_exec
  simp only [hf]
  refine ⟨by wfin, by wfin, fun q hq => by wram_simp [hym q hq], ?_⟩
  wram_simp
  exact hyl

end ShortestVectorLIP.WordRAM.Bab16
