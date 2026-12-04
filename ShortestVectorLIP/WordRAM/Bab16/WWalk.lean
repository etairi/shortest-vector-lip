import ShortestVectorLIP.WordRAM.Bab16.WRepr

/-!
# [Bab16], route A, stage 2: walking the environment

Reading the environment entry at index `i` (`docs/notes/Bab16-comp-handoff.md`, §3): `walkN n`
follows `n` parent pointers from `envR`, stopping at the null pointer, so that afterwards `t0`
represents `env.drop n` (`walkN_spec`); `loadArg i d` then loads the value word of `env[i]` into
`d` (`loadArg_spec`), and `loadArgs` the arguments of a primitive into `a0`, `a1`
(`loadArgs_spec`). The walk is guarded by the null pointer, so `walkN` also implements the drop
`env.drop n` of the instruction `pop` for every `n`. No numbered lemma of the paper corresponds to
this file; it serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### The walk -/

/-- One guarded step: follow the parent pointer in `t0` unless it is null. -/
def walkStep : Code .standard R := ram[
  if zero < t0 then [ t1 ← t0 + one; t0 ← *t1 ] else [ t1 ← zero ] ]

/-- Follow `n` parent pointers from `envR`, into `t0`. -/
def walkN : ℕ → Code .standard R
  | 0 => ram[ t0 ← envR ]
  | n + 1 => .seq (walkN n) walkStep

/-- The value word of the environment entry `i`, into `d`. -/
def loadArg (i : ℕ) (d : Fin R) : Code .standard R := .seq (walkN i) ram[ d ← *t0 ]

/-- One step of the walk. -/
theorem walkStep_spec {w : ℕ} {x : Data R} {env : List AMVal} (hg : Glob w x)
    (hfit : Fits w (x.regs frontier))
    (he : EnvRep w x.mem (x.regs frontier) env (x.regs t0)) :
    ∃ y, ExecWithin w walkStep x y 3 ∧ y.mem = x.mem ∧
      EnvRep w x.mem (x.regs frontier) env.tail (y.regs t0) ∧
      ∀ j, j ≠ t0 → j ≠ t1 → y.regs j = x.regs j := by
  obtain ⟨-, ho, hz, -⟩ := hg
  obtain ⟨p, hp⟩ : ∃ p, x.regs t0 = p := ⟨_, rfl⟩
  rw [hp] at he
  unfold walkStep
  rcases env with _ | ⟨v, vs⟩
  · change p = 0 at he
    subst he
    wram_exec [hp, hz]
    refine ⟨rfl, ?_, fun j h0 h1 => ?_⟩
    · wram_simp [hp]
      rfl
    · wram_simp
  · obtain ⟨h0, hpf, -, hvs⟩ := he
    have hf1 : Fits w (p + 1) := hfit.of_le (by omega)
    wram_exec [hp, hz, ho]
    refine ⟨rfl, ?_, fun j h0 h1 => ?_⟩
    · wram_simp
      exact hvs
    · wram_simp

/-- **The walk**: after `walkN n`, the register `t0` represents `env.drop n`. -/
theorem walkN_spec {w : ℕ} {x : Data R} {env : List AMVal} (hg : Glob w x)
    (hfit : Fits w (x.regs frontier))
    (he : EnvRep w x.mem (x.regs frontier) env (x.regs envR)) : ∀ n : ℕ,
    ∃ y, ExecWithin w (walkN n) x y (3 * n + 1) ∧ y.mem = x.mem ∧
      EnvRep w x.mem (x.regs frontier) (env.drop n) (y.regs t0) ∧
      ∀ j, j ≠ t0 → j ≠ t1 → y.regs j = x.regs j
  | 0 => by
    unfold walkN
    wram_exec
    refine ⟨rfl, ?_, fun j h0 _ => ?_⟩
    · wram_simp
      exact he
    · wram_simp
  | n + 1 => by
    obtain ⟨y, hy, hym, hye, hyr⟩ := walkN_spec hg hfit he n
    have hgy : Glob w y := by
      obtain ⟨hb, ho, hz, hf⟩ := hg
      exact ⟨by rw [hyr _ (by decide) (by decide), hb], by rw [hyr _ (by decide) (by decide), ho],
        by rw [hyr _ (by decide) (by decide), hz], by rw [hyr _ (by decide) (by decide)]; exact hf⟩
    have hfr : y.regs frontier = x.regs frontier := hyr _ (by decide) (by decide)
    rw [← hfr, ← hym] at hye
    obtain ⟨z, hz, hzm, hze, hzr⟩ := walkStep_spec hgy (by rw [hfr]; exact hfit) hye
    refine ⟨z, (hy.seq hz).mono (by omega), by rw [hzm, hym], ?_, fun j h0 h1 => ?_⟩
    · rw [hfr, hym, List.tail_drop] at hze
      exact hze
    · rw [hzr j h0 h1, hyr j h0 h1]

/-- **Loading an argument**: the value word of `env[i]` into `d`. -/
theorem loadArg_spec {w : ℕ} {x : Data R} {env : List AMVal} {i : ℕ} {v : AMVal} {d : Fin R}
    (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    (he : EnvRep w x.mem (x.regs frontier) env (x.regs envR)) (hv : env[i]? = some v) :
    ∃ y, ExecWithin w (loadArg i d) x y (3 * i + 2) ∧ y.mem = x.mem ∧
      ValAt w x.mem (x.regs frontier) v.1 v.2 (y.regs d) ∧
      ∀ j, j ≠ t0 → j ≠ t1 → j ≠ d → y.regs j = x.regs j := by
  obtain ⟨y, hy, hym, hye, hyr⟩ := walkN_spec hg hfit he i
  obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.1 hv
  rw [List.drop_eq_getElem_cons hi, hvi] at hye
  obtain ⟨-, -, hval, -⟩ := hye
  obtain ⟨q, hq⟩ : ∃ q, y.regs t0 = q := ⟨_, rfl⟩
  rw [hq] at hval
  refine ⟨_, (hy.seq (ExecWithin.load (d := d) (a := t0))), ?_, ?_, fun j h0 h1 h2 => ?_⟩
  · rw [Data.set_mem, hym]
  · rw [Data.set_regs, Function.update_self, hq, hym]
    exact hval
  · rw [Data.set_regs, Function.update_of_ne h2, hyr j h0 h1]

/-! ### Arguments of primitives -/

/-- The arguments of a primitive in the words `p` (the first) and `q` (the second). -/
def ArgsRep (w : ℕ) (m : ℕ → ℕ) (f : ℕ) (p q : ℕ) : {ts : List Ty} → Args Ty.denote ts → Prop
  | _, .nil => True
  | _, .cons x .nil => ValAt w m f _ x p
  | _, .cons x (.cons y _) => ValAt w m f _ x p ∧ ValAt w m f _ y q

/-- Load the arguments at the environment indices `is` into `a0` and `a1`. -/
def loadArgs : List ℕ → Code .standard R
  | [] => ram[ t1 ← zero ]
  | [i] => loadArg i a0
  | i :: j :: _ => .seq (loadArg i a0) (loadArg j a1)

/-- **Loading the arguments** of a primitive, at indices at most `K`. -/
theorem loadArgs_spec {w : ℕ} {x : Data R} {env : List AMVal} {ts : List Ty} {is : List ℕ}
    {xs : Args Ty.denote ts} {K : ℕ} (hg : Glob w x) (hfit : Fits w (x.regs frontier))
    (he : EnvRep w x.mem (x.regs frontier) env (x.regs envR)) (ha : ArgsAt env is xs)
    (hK : is.foldr max 0 ≤ K) :
    ∃ y, ExecWithin w (loadArgs is) x y (6 * K + 4) ∧ y.mem = x.mem ∧
      ArgsRep w x.mem (x.regs frontier) (y.regs a0) (y.regs a1) xs ∧
      ∀ j, j ≠ t0 → j ≠ t1 → j ≠ a0 → j ≠ a1 → y.regs j = x.regs j := by
  cases ha with
  | nil =>
    unfold loadArgs
    obtain ⟨-, -, hz, -⟩ := hg
    wram_exec [hz]
    refine ⟨rfl, trivial, fun j h0 h1 _ _ => ?_⟩
    wram_simp
  | cons hx ha' =>
    cases ha' with
    | nil =>
      have hi : _ ≤ K := le_trans (Nat.le_max_left _ _) hK
      obtain ⟨y, hy, hym, hyv, hyr⟩ := loadArg_spec (d := a0) hg hfit he hx
      exact ⟨y, hy.mono (by omega), hym, hyv, fun j h0 h1 h2 _ => hyr j h0 h1 h2⟩
    | cons hy₀ ha'' =>
      simp only [List.foldr_cons] at hK
      have hi : _ ≤ K := le_trans (Nat.le_max_left _ _) hK
      have hj : _ ≤ K := le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hK
      obtain ⟨y, hy, hym, hyv, hyr⟩ := loadArg_spec (d := a0) hg hfit he hx
      have hfr : y.regs frontier = x.regs frontier := hyr _ (by decide) (by decide) (by decide)
      have hgy : Glob w y := by
        obtain ⟨hb, ho, hz, hf⟩ := hg
        exact ⟨by rw [hyr beta (by decide) (by decide) (by decide), hb],
          by rw [hyr one (by decide) (by decide) (by decide), ho],
          by rw [hyr zero (by decide) (by decide) (by decide), hz], by rw [hfr]; exact hf⟩
      have he' : EnvRep w y.mem (y.regs frontier) env (y.regs envR) := by
        rw [hfr, hym, hyr envR (by decide) (by decide) (by decide)]
        exact he
      obtain ⟨z, hz, hzm, hzv, hzr⟩ := loadArg_spec (d := a1) hgy
        (by rw [hfr]; exact hfit) he' hy₀
      refine ⟨z, (hy.seq hz).mono (by omega), by rw [hzm, hym], ?_, fun j h0 h1 h2 h3 => ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [hzr a0 (by decide) (by decide) (by decide)]
          exact hyv
        · rw [hfr, hym] at hzv
          exact hzv
      · rw [hzr j h0 h1 h3, hyr j h0 h1 h2]

end ShortestVectorLIP.WordRAM.Bab16
