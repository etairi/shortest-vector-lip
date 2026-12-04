import ShortestVectorLIP.WordRAM.Bab16.WLoop

/-!
# [Bab16], route A, stage 2: loops of the input conversion

Three pieces of the conversion of two vertex-colored graphs (`WordRAM.ColoredGraphAt`) into the
input `Bab16.babInput Γ Δ` of the abstract machine (`docs/notes/Bab16-color-handoff.md`):

* `gCopy`: copy `n` words from `s` to `d` (the colors of both graphs into one table);
* `gScan`: the index of the first occurrence of the word in `t4` in the table at `t10`, by
  equality comparisons only (`gScan_spec`; this computes `List.idxOf`, hence the color keys
  `Bab16.colorKey`);
* `BlocksAt`: `k` cells holding pointers to blocks of given values, with its frame lemma.

No numbered lemma of the paper corresponds to this file; it serves the removal of the cited
algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- Scratch. -/
abbrev t13 : Fin R := 45
/-- Scratch. -/
abbrev t14 : Fin R := 46
/-- Scratch. -/
abbrev t15 : Fin R := 47

/-! ### Copying words -/

/-- Copy word `t6` of the table at `t3` to the table at `t4`. -/
def gCopyBody : Code .standard R := ram[
  t13 ← t3 + t6; t13 ← *t13; t14 ← t4 + t6; *t14 ← t13; t6 ← t6 + one ]

/-- Copy `t5` words from `t3` to `t4`. -/
def gCopy : Code .standard R := .seq ram[ t6 ← zero ] (.loop (.lt t6 t5) gCopyBody)

/-- The invariant of `gCopy` after `k` words. -/
def GCopyInv (s d : ℕ) (x : Data R) (k : ℕ) (y : Data R) : Prop :=
  y.regs t6 = k ∧ (∀ i < k, y.mem (d + i) = x.mem (s + i)) ∧
    (∀ a, (a < d ∨ d + k ≤ a) → y.mem a = x.mem a) ∧
    ∀ j : Fin R, j ≠ t6 → j ≠ t13 → j ≠ t14 → y.regs j = x.regs j

theorem gCopyBody_step {w : ℕ} {x : Data R} (hg : Glob w x) {s d n : ℕ} (h3 : x.regs t3 = s)
    (h4 : x.regs t4 = d) (h5 : x.regs t5 = n) (hsd : s + n ≤ d) (hfit : Fits w (d + n))
    {k : ℕ} (hk : k < n) {y : Data R} (hy : GCopyInv s d x k y) :
    (Cond.lt t6 t5).Holds y ∧ ∃ z, ExecWithin w gCopyBody y z 5 ∧ GCopyInv s d x (k + 1) z := by
  obtain ⟨hy6, hyc, hym, hyr⟩ := hy
  have hy3 : y.regs t3 = s := by rw [hyr t3 (by decide) (by decide) (by decide), h3]
  have hy4 : y.regs t4 = d := by rw [hyr t4 (by decide) (by decide) (by decide), h4]
  have hy5 : y.regs t5 = n := by rw [hyr t5 (by decide) (by decide) (by decide), h5]
  have hyo : y.regs one = 1 := by rw [hyr one (by decide) (by decide) (by decide), hg.2.1]
  have hs : y.mem (s + k) = x.mem (s + k) := hym _ (Or.inl (by omega))
  have hf1 : Fits w (s + k) := hfit.of_le (by omega)
  have hf2 : Fits w (d + k) := hfit.of_le (by omega)
  have hf3 : Fits w (k + 1) := hfit.of_le (by omega)
  refine ⟨by rw [Cond.holds_lt, hy6, hy5]; exact hk, ?_⟩
  unfold gCopyBody
  wram_exec [hy3, hy4, hy6, hyo, hs]
  refine ⟨by wram_simp, fun i hi => ?_, fun a ha => ?_, fun j h6 h13 h14 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · wram_simp
      exact hyc i hi
    · wram_simp
  · have ha' : d + k ≠ a := by omega
    wram_simp
    exact hym a (by omega)
  · wram_simp [hyr j h6 h13 h14]

/-- **Copying words.** `gCopy` copies the `n` words at `s` (register `t3`) to `d` (register `t4`),
`n` in `t5`, for `s + n ≤ d`, within `7 n + 3` instructions, writing only `[d, d + n)` and the
registers `t6`, `t13`, `t14`. -/
theorem gCopy_spec {w : ℕ} {x : Data R} (hg : Glob w x) {s d n : ℕ} (h3 : x.regs t3 = s)
    (h4 : x.regs t4 = d) (h5 : x.regs t5 = n) (hsd : s + n ≤ d) (hfit : Fits w (d + n)) :
    ∃ y, ExecWithin w gCopy x y (7 * n + 3) ∧ (∀ i < n, y.mem (d + i) = x.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + n ≤ a) → y.mem a = x.mem a) ∧
      ∀ j : Fin R, j ≠ t6 → j ≠ t13 → j ≠ t14 → y.regs j = x.regs j := by
  have h₀ : ExecWithin w (ram[ t6 ← zero ] : Code .standard R) x (x.set t6 (x.regs zero)) 1 :=
    ExecWithin.copy
  have hx₀ : x.set t6 (x.regs zero) = x.set t6 0 := by rw [hg.2.2.1]
  rw [hx₀] at h₀
  have hI₀ : GCopyInv s d x 0 (x.set t6 0) :=
    ⟨by wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _), fun a _ => rfl,
      fun j h6 _ _ => by wram_simp⟩
  obtain ⟨y, hy, hIy⟩ := loop_steps n 5 (GCopyInv s d x) (cond := .lt t6 t5) (body := gCopyBody)
    (fun y hy => by
      obtain ⟨hy6, -, -, hyr⟩ := hy
      rw [Cond.holds_lt, hy6, hyr t5 (by decide) (by decide) (by decide), h5]
      exact Nat.lt_irrefl _)
    (fun k hk y hy => gCopyBody_step hg h3 h4 h5 hsd hfit hk hy) hI₀
  obtain ⟨-, hyc, hym, hyr⟩ := hIy
  exact ⟨y, (h₀.seq hy).mono (by omega), hyc, hym, hyr⟩

/-! ### Scanning for the first occurrence -/

/-- Elements before the first occurrence differ from it. -/
theorem getElem_eq_iff_of_le_idxOf {l : List ℕ} {c k : ℕ} (hc : c ∈ l) (hk : k ≤ l.idxOf c)
    (hkl : k < l.length) : l[k] = c ↔ k = l.idxOf c := by
  constructor
  · intro he
    by_contra hne
    have hlt : k < List.findIdx (· == c) l := lt_of_le_of_ne hk hne
    have h := List.not_of_lt_findIdx hlt
    simp [he] at h
  · rintro rfl
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)

/-- Compare word `t5` of the table at `t10` with `t4`: `t6` is `1` if they are equal, else `0`. -/
def gTest : Code .standard R := ram[
  t13 ← t10 + t5; t13 ← *t13; if t13 = t4 then [ t6 ← one ] else [ t6 ← zero ] ]

theorem gTest_spec {w : ℕ} {y : Data R} (hg : Glob w y) {C k : ℕ} (h10 : y.regs t10 = C)
    (h5 : y.regs t5 = k) (hfit : Fits w (C + k)) :
    ∃ z, ExecWithin w gTest y z 5 ∧ z.mem = y.mem ∧
      z.regs t6 = (if y.mem (C + k) = y.regs t4 then 1 else 0) ∧
      ∀ j : Fin R, j ≠ t6 → j ≠ t13 → z.regs j = y.regs j := by
  obtain ⟨-, ho, hz, -⟩ := hg
  by_cases he : y.mem (C + k) = y.regs t4
  · unfold gTest
    wram_exec [h10, h5, he, ho]
    refine ⟨by wram_simp, by wram_simp [he], fun j h6 h13 => by wram_simp⟩
  · unfold gTest
    wram_exec [h10, h5, he, hz]
    refine ⟨by wram_simp, by wram_simp [he], fun j h6 h13 => by wram_simp⟩

/-- The first occurrence of `t4` in the table at `t10`, in `t5`. -/
def gScan : Code .standard R :=
  .seq (.seq ram[ t5 ← zero ] gTest) (.loop (.eq t6 zero) (.seq ram[ t5 ← t5 + one ] gTest))

/-- The invariant of `gScan` at position `k`. -/
def GScanInv (c : ℕ) (l : List ℕ) (x : Data R) (k : ℕ) (y : Data R) : Prop :=
  y.regs t5 = k ∧ y.regs t6 = (if k = l.idxOf c then 1 else 0) ∧ y.mem = x.mem ∧
    ∀ j : Fin R, j ≠ t5 → j ≠ t6 → j ≠ t13 → y.regs j = x.regs j

theorem gScanInv_of_test {w : ℕ} {x : Data R} (hg : Glob w x) {C c : ℕ} {l : List ℕ}
    (h10 : x.regs t10 = C) (h4 : x.regs t4 = c)
    (hl : ∀ (i : ℕ) (hi : i < l.length), x.mem (C + i) = l[i]) (hc : c ∈ l)
    (hfit : Fits w (C + l.length)) {k : ℕ} (hk : k ≤ l.idxOf c) {y : Data R}
    (hy5 : y.regs t5 = k) (hym : y.mem = x.mem)
    (hyr : ∀ j : Fin R, j ≠ t5 → j ≠ t6 → j ≠ t13 → y.regs j = x.regs j) :
    ∃ z, ExecWithin w gTest y z 5 ∧ GScanInv c l x k z := by
  have hkl : k < l.length := lt_of_le_of_lt hk (List.idxOf_lt_length_of_mem hc)
  have hgy : Glob w y := by
    obtain ⟨hb, ho, hz, hf⟩ := hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hyr beta (by decide) (by decide) (by decide), hb]
    · rw [hyr one (by decide) (by decide) (by decide), ho]
    · rw [hyr zero (by decide) (by decide) (by decide), hz]
    · rw [hyr frontier (by decide) (by decide) (by decide)]; exact hf
  obtain ⟨z, hz, hzm, hz6, hzr⟩ := gTest_spec hgy (C := C) (k := k)
    (by rw [hyr t10 (by decide) (by decide) (by decide), h10]) hy5 (hfit.of_le (by omega))
  refine ⟨z, hz, ?_, ?_, hzm.trans hym, fun j h5 h6 h13 => ?_⟩
  · rw [hzr t5 (by decide) (by decide), hy5]
  · rw [hz6, hym, hl k hkl, hyr t4 (by decide) (by decide) (by decide), h4]
    by_cases he : l[k] = c
    · rw [ite_eq_left he, ite_eq_left ((getElem_eq_iff_of_le_idxOf hc hk hkl).1 he)]
    · rw [ite_eq_right he, ite_eq_right (fun h => he ((getElem_eq_iff_of_le_idxOf hc hk hkl).2 h))]
  · rw [hzr j h6 h13, hyr j h5 h6 h13]

/-- **The first occurrence.** For a list `l` stored at `C` (register `t10`) and a word `c ∈ l` in
`t4`, `gScan` leaves `l.idxOf c` in `t5`, within `8 (l.idxOf c) + 8` instructions, writing only
the registers `t5`, `t6`, `t13`. Only equality comparisons of the words are used. -/
theorem gScan_spec {w : ℕ} {x : Data R} (hg : Glob w x) {C c : ℕ} {l : List ℕ}
    (h10 : x.regs t10 = C) (h4 : x.regs t4 = c)
    (hl : ∀ (i : ℕ) (hi : i < l.length), x.mem (C + i) = l[i]) (hc : c ∈ l)
    (hfit : Fits w (C + l.length)) :
    ∃ y, ExecWithin w gScan x y (8 * l.idxOf c + 8) ∧ y.regs t5 = l.idxOf c ∧ y.mem = x.mem ∧
      ∀ j : Fin R, j ≠ t5 → j ≠ t6 → j ≠ t13 → y.regs j = x.regs j := by
  have hidx := List.idxOf_lt_length_of_mem hc
  have h₀ : ExecWithin w (ram[ t5 ← zero ] : Code .standard R) x (x.set t5 (x.regs zero)) 1 :=
    ExecWithin.copy
  obtain ⟨y₀, hy₀, hI₀⟩ := gScanInv_of_test hg h10 h4 hl hc hfit (Nat.zero_le _)
    (y := x.set t5 (x.regs zero)) (by wram_simp [hg.2.2.1]) rfl
    (fun j h5 _ _ => by wram_simp)
  obtain ⟨y, hy, hIy⟩ := loop_steps (l.idxOf c) 6 (GScanInv c l x) (cond := .eq t6 zero)
    (body := .seq ram[ t5 ← t5 + one ] gTest)
    (fun y hy => by
      obtain ⟨-, hy6, -, hyr⟩ := hy
      rw [Cond.holds_eq, hy6, ite_eq_left rfl, hyr zero (by decide) (by decide) (by decide),
        hg.2.2.1]
      exact Nat.one_ne_zero)
    (fun k hk y hy => by
      obtain ⟨hy5, hy6, hym, hyr⟩ := hy
      have hyo : y.regs one = 1 := by rw [hyr one (by decide) (by decide) (by decide), hg.2.1]
      have hyz : y.regs zero = 0 := by
        rw [hyr zero (by decide) (by decide) (by decide), hg.2.2.1]
      refine ⟨by rw [Cond.holds_eq, hy6, ite_eq_right (by omega), hyz], ?_⟩
      have hf : Fits w (k + 1) := hfit.of_le (by omega)
      have h₁ : ExecWithin w (ram[ t5 ← t5 + one ] : Code .standard R) y
          (y.set t5 (k + 1)) 1 := by
        wram_exec [hy5, hyo]
      obtain ⟨z, hz, hIz⟩ := gScanInv_of_test hg h10 h4 hl hc hfit (k := k + 1) (by omega)
        (y := y.set t5 (k + 1)) (by wram_simp) (by wram_simp [hym])
        (fun j h5 h6 h13 => by wram_simp [hyr j h5 h6 h13])
      exact ⟨z, h₁.seq hz, hIz⟩) hI₀
  obtain ⟨hy5, -, hym, hyr⟩ := hIy
  exact ⟨y, ((h₀.seq hy₀).seq hy).mono (by omega), hy5, hym, hyr⟩

/-! ### Cells of pointers to blocks -/

/-- `k` cells `A, …, A + k - 1` holding pointers, at or above `lo`, to blocks below `f` of the
values `v 0, …, v (k - 1)`. -/
def BlocksAt (w : ℕ) (m : ℕ → ℕ) (A lo k : ℕ) (v : ℕ → ℕ) (f : ℕ) : Prop :=
  ∀ u < k, lo ≤ m (A + u) ∧ NatAt w m (m (A + u)) (v u) f

/-- **Frame** for cells of pointers to blocks: the cells and the memory in `[lo, f)` are
unchanged. -/
theorem BlocksAt.frame {w : ℕ} {m m' : ℕ → ℕ} {A lo k f f' : ℕ} {v : ℕ → ℕ}
    (h : BlocksAt w m A lo k v f) (hA : ∀ u < k, m' (A + u) = m (A + u))
    (hm : ∀ a, lo ≤ a → a < f → m' a = m a) (hf : f ≤ f') : BlocksAt w m' A lo k v f' := by
  intro u hu
  obtain ⟨hlo, hH, hend⟩ := h u hu
  rw [hA u hu]
  exact ⟨hlo, Holds.of_eqOn hH fun a ha1 ha2 => hm a (by omega) (by omega), by omega⟩

/-- One more cell. -/
theorem BlocksAt.snoc {w : ℕ} {m : ℕ → ℕ} {A lo k f : ℕ} {v : ℕ → ℕ}
    (h : BlocksAt w m A lo k v f) (hlo : lo ≤ m (A + k)) (hk : NatAt w m (m (A + k)) (v k) f) :
    BlocksAt w m A lo (k + 1) v f := by
  intro u hu
  rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
  · exact h u hu
  · exact ⟨hlo, hk⟩

theorem BlocksAt.zero (w : ℕ) (m : ℕ → ℕ) (A lo : ℕ) (v : ℕ → ℕ) (f : ℕ) :
    BlocksAt w m A lo 0 v f :=
  fun _ hu => absurd hu (Nat.not_lt_zero _)

end ShortestVectorLIP.WordRAM.Bab16
