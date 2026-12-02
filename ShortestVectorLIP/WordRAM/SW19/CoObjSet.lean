import ShortestVectorLIP.WordRAM.SW19.CoObjSetF
import ShortestVectorLIP.WordRAM.SW19.CoRelabelCost
import ShortestVectorLIP.WordRAM.SW19.CoSetClasses3
import ShortestVectorLIP.WordRAM.SW19.CoObjW

/-!
# [SW19, Theorem 17] on the word RAM: chains of word pairs (M9, W6)

A helper of the set case of CL_Object after its entries (`ObjSetFin`). The loops of that step call
oracle code (`SerW`), so they collect their results in chains written at the frontier (no region is
reserved while an oracle runs); afterwards a chain becomes arrays. It proves no numbered statement
of [SW19] or of the paper.

* `ObjSetChainAt m p vs f`: a chain of word pairs, most recent first: the record
  `[v.1, v.2, →next]` of the head at `p`.
* `ObjSetRevW` (16 registers; `pc 0` the chain, `pn 1` its length, `frontier 2`, `res 3`): the
  arrays `[n, (vs.reverse)[0].1, …]` at `f` and `[n, (vs.reverse)[0].2, …]` right after it, so
  that the oldest entry comes first. `time n = 12 n + 16`, `alloc n = 2 n + 2`.
* `ObjSetFillW` (12 registers; `pn 0` the length `N`, `pv 1` the value, `frontier 2`, `res 3`): the
  array `[N, v, …, v]` at `f`; with `v = 1` it is the set `univ`, with `v = 0` the set `∅`
  (`VSetAt`, `vsetAt_univ_of_fill`, `vsetAt_empty_of_fill`). `time N = 5 N + 10`,
  `alloc N = N + 1`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

/-! ### Chains of word pairs -/

/-- **A chain of word pairs** at `p`, most recent first: the record `[v.1, v.2, →next]` of the head
at `p`, all below `f`. -/
def ObjSetChainAt (m : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | _, [], _ => True
  | p, v :: vs, f => p + 2 < f ∧ m p = v.1 ∧ m (p + 1) = v.2 ∧ ObjSetChainAt m (m (p + 2)) vs f

/-- **Frame.** A chain below `f` stays valid when memory below `f` is unchanged. -/
theorem ObjSetChainAt.mono_mem {m m' : ℕ → ℕ} {f : ℕ} (hm : ∀ a < f, m' a = m a) :
    ∀ {p : ℕ} {vs : List (ℕ × ℕ)}, ObjSetChainAt m p vs f → ObjSetChainAt m' p vs f := by
  intro p vs h
  induction vs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨hp, h1, h2, h⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h1], by rw [hm (p + 1) (by omega), h2],
      by rw [hm (p + 2) hp]; exact ih h⟩

/-- Raising the bound keeps a chain valid. -/
theorem ObjSetChainAt.mono {m : ℕ → ℕ} {f f' : ℕ} (hf : f ≤ f') :
    ∀ {p : ℕ} {vs : List (ℕ × ℕ)}, ObjSetChainAt m p vs f → ObjSetChainAt m p vs f' := by
  intro p vs h
  induction vs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨hp, h1, h2, h⟩ := h
    exact ⟨by omega, h1, h2, ih h⟩

/-- A new head on a chain. -/
theorem ObjSetChainAt.cons {m : ℕ → ℕ} {p q f : ℕ} {v : ℕ × ℕ} {vs : List (ℕ × ℕ)}
    (hq : q + 2 < f) (h1 : m q = v.1) (h2 : m (q + 1) = v.2) (h3 : m (q + 2) = p)
    (h : ObjSetChainAt m p vs f) : ObjSetChainAt m q (v :: vs) f :=
  ⟨hq, h1, h2, by rw [h3]; exact h⟩

/-! ### `ObjSetRevW`: a chain into two arrays -/

namespace ObjSetRevW

/-- Input: the head of the chain (kept). -/
abbrev pc : Fin 16 := 0
/-- Input: the length of the chain (kept). -/
abbrev pn : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: the array of the first words; the array of the second words follows it. -/
abbrev res : Fin 16 := 3
/-- Constant one. -/
abbrev one : Fin 16 := 4
/-- The loop counter. -/
abbrev k : Fin 16 := 5
/-- The last slot of the first array. -/
abbrev u1 : Fin 16 := 6
/-- The last slot of the second array. -/
abbrev u2 : Fin 16 := 7
/-- Address scratch. -/
abbrev t : Fin 16 := 8
/-- Value scratch. -/
abbrev v : Fin 16 := 9
/-- The current record of the chain. -/
abbrev ch : Fin 16 := 10
/-- Address scratch. -/
abbrev a : Fin 16 := 11

/-- One record of the chain into the slots `u1 - k` and `u2 - k`. -/
def body : Code .standard 16 := ram[
  t ← u1 - k; v ← *ch; *t ← v;
  t ← u2 - k; a ← ch + one; v ← *a; *t ← v;
  a ← a + one; ch ← *a; k ← k + one ]

/-- All records of the chain. -/
def loop : Code .standard 16 := .loop (.lt k pn) body

/-- **The chain into two arrays.** -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; *res ← pn; u1 ← res + pn; t ← u1 + one; *t ← pn; u2 ← t + pn;
  ch ← pc; k ← #0; ⟪loop⟫; t ← u2 + one; frontier ← t ]

/-- The instruction bound for a chain of length `n`. -/
def time (n : ℕ) : ℕ := 12 * n + 16

/-- The cells written for a chain of length `n`. -/
def alloc (n : ℕ) : ℕ := 2 * n + 2

/-- The invariant of the loop after `j` records (`z` the data before the loop, `F` the frontier
before the program, `U1`, `U2` the last slots of the arrays). -/
def RInv (z : Data 16) (vs : List (ℕ × ℕ)) (F U1 U2 : ℕ) (j : ℕ) (y : Data 16) : Prop :=
  ObjSetChainAt z.mem (y.regs ch) (vs.drop j) F ∧
    (∀ i (hi : i < j) (hin : i < vs.length),
      y.mem (U1 - i) = vs[i].1 ∧ y.mem (U2 - i) = vs[i].2) ∧
    (∀ c, (c + j ≤ U1 ∨ U1 < c) → (c + j ≤ U2 ∨ U2 < c) → y.mem c = z.mem c) ∧
    ∀ r : Fin 16, r ≠ t → r ≠ v → r ≠ a → r ≠ ch → r ≠ k → y.regs r = z.regs r

set_option maxHeartbeats 4000000 in
theorem rev_step {w F : ℕ} {vs : List (ℕ × ℕ)} {z : Data 16}
    (hu1 : z.regs u1 = F + vs.length) (hu2 : z.regs u2 = F + vs.length + 1 + vs.length)
    (hone : z.regs one = 1) (hfit : Fits w (F + vs.length + 1 + vs.length + 1)) (y : Data 16)
    (hy : RInv z vs F (F + vs.length) (F + vs.length + 1 + vs.length) (y.regs k) y)
    (hlt : y.regs k < vs.length) :
    ∃ y', ExecWithin w body y y' 10 ∧
      RInv z vs F (F + vs.length) (F + vs.length + 1 + vs.length) (y.regs k + 1) y' ∧
      y'.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hch, hslots, hrest, hregs⟩ := hy
  obtain ⟨CH, hCH⟩ : ∃ p, y.regs ch = p := ⟨_, rfl⟩
  rw [hCH] at hch
  rw [List.drop_eq_getElem_cons hlt] at hch
  obtain ⟨hCHF, hhead1, hhead2, htail⟩ := hch
  have yu1 : y.regs u1 = F + vs.length := by
    rw [hregs u1 (by decide) (by decide) (by decide) (by decide) (by decide), hu1]
  have yu2 : y.regs u2 = F + vs.length + 1 + vs.length := by
    rw [hregs u2 (by decide) (by decide) (by decide) (by decide) (by decide), hu2]
  have yone : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hm0 : y.mem CH = z.mem CH := hrest CH (Or.inl (by omega)) (Or.inl (by omega))
  have hm1 : y.mem (CH + 1) = z.mem (CH + 1) := hrest (CH + 1) (Or.inl (by omega)) (Or.inl (by omega))
  have hm2 : y.mem (CH + 1 + 1) = z.mem (CH + 2) :=
    hrest (CH + 1 + 1) (Or.inl (by omega)) (Or.inl (by omega))
  have f1 : Fits w (F + vs.length - j) := hfit.of_le (by omega)
  have f1' : Fits w (F + vs.length + 1 + vs.length - j) := hfit.of_le (by omega)
  have f2 : Fits w (CH + 1) := hfit.of_le (by omega)
  have f2' : Fits w (CH + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  have hne1 : CH + 1 ≠ F + vs.length - j := by omega
  have hne2 : CH + 1 + 1 ≠ F + vs.length - j := by omega
  have hne3 : CH + 1 + 1 ≠ F + vs.length + 1 + vs.length - j := by omega
  unfold body
  wram_exec [hj, yu1, yu2, yone, hCH, hm0, hm1, hm2, hhead1, hhead2, hne1, hne2, hne3]
  refine ⟨⟨?_, fun i hi hin => ?_, fun c hc1 hc2 => ?_, fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩,
    by wram_simp⟩
  · wram_simp
    exact htail
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne : F + vs.length - i ≠ F + vs.length - j := by omega
      have hne' : F + vs.length - i ≠ F + vs.length + 1 + vs.length - j := by omega
      have hne'' : F + vs.length + 1 + vs.length - i ≠ F + vs.length + 1 + vs.length - j := by
        omega
      wram_simp
      exact hslots i hi hin
    · have hne : F + vs.length - i ≠ F + vs.length + 1 + vs.length - i := by omega
      wram_simp
  · have hne : c ≠ F + vs.length - j := by omega
    have hne' : c ≠ F + vs.length + 1 + vs.length - j := by omega
    wram_simp
    exact hrest c (by omega) (by omega)
  · wram_simp
    exact hregs r h₁ h₂ h₃ h₄ h₅

set_option maxHeartbeats 8000000 in
/-- **The chain into two arrays on the word RAM.** With a chain `vs` at `pc` (`ObjSetChainAt`,
below the frontier `f`) and its length at `pn`, the program writes at `f` the array
`[n, (vs.reverse)[0].1, …, (vs.reverse)[n-1].1]` and at `f + 1 + n` the array
`[n, (vs.reverse)[0].2, …]`, leaves `f` in `res` and `f + alloc n` in `frontier`, within `time n`
instructions; memory below `f` and `pc`, `pn` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {vs : List (ℕ × ℕ)} {f : ℕ} (hf : x.regs frontier = f)
    (hn : x.regs pn = vs.length) (hc : ObjSetChainAt x.mem (x.regs pc) vs f)
    (hfit : Fits w (f + alloc vs.length)) :
    ∃ y, ExecWithin w program x y (time vs.length) ∧ y.regs res = f ∧
      y.regs frontier = f + alloc vs.length ∧ y.mem f = vs.length ∧
      (∀ i (hi : i < vs.length), y.mem (f + 1 + i) = (vs[vs.length - 1 - i]'(by omega)).1) ∧
      y.mem (f + 1 + vs.length) = vs.length ∧
      (∀ i (hi : i < vs.length),
        y.mem (f + 1 + vs.length + 1 + i) = (vs[vs.length - 1 - i]'(by omega)).2) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pc = x.regs pc ∧ y.regs pn = x.regs pn := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hP] at hc
  set n := vs.length with hndef
  have hal : alloc n = 2 * n + 2 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (f + n) := hfit.of_le (by omega)
  have f3 : Fits w (f + n + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + n + 1 + n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn, hP]
  refine WP.name fun z hz => ?_
  have zu1 : z.regs u1 = f + n := by subst hz; wram_simp
  have zu2 : z.regs u2 = f + n + 1 + n := by subst hz; wram_simp
  have zone : z.regs one = 1 := by subst hz; wram_simp
  have zk : z.regs k = 0 := by subst hz; wram_simp
  have zpn : z.regs pn = n := by subst hz; wram_simp [hn]
  have zpc : z.regs pc = P := by subst hz; wram_simp [hP]
  have zres : z.regs res = f := by subst hz; wram_simp [hf]
  have zch : z.regs ch = P := by subst hz; wram_simp [hP]
  have zlow : ∀ c < f, z.mem c = x.mem c := fun c hc => by subst hz; wram_simp
  have zF : z.mem f = n := by subst hz; wram_simp
  have zF' : z.mem (f + n + 1) = n := by subst hz; wram_simp
  have hI₀ : RInv z vs f (f + n) (f + n + 1 + n) (z.regs k) z := by
    rw [zk]
    refine ⟨?_, fun i hi => absurd hi (by omega), fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    rw [zch, List.drop_zero]
    exact hc.mono_mem zlow
  obtain ⟨y, hy, ⟨hych, hyslots, hyrest, hyregs⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := pn) (N := n) (T := 10) (body := body)
    (RInv z vs f (f + n) (f + n + 1 + n))
    (fun y hy => by
      rw [hy.2.2.2 pn (by decide) (by decide) (by decide) (by decide) (by decide), zpn])
    (fun y hy hlt => rev_step zu1 zu2 zone (hfit.of_le (by omega)) y hy hlt) (by omega) hI₀
  rw [zk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  have yu2 : y.regs u2 = f + n + 1 + n := by
    rw [hyregs u2 (by decide) (by decide) (by decide) (by decide) (by decide), zu2]
  have yone : y.regs one = 1 := by
    rw [hyregs one (by decide) (by decide) (by decide) (by decide) (by decide), zone]
  have f5 : Fits w (f + n + 1 + n + 1) := hfit.of_le (by omega)
  wram_exec [yu2, yone]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time; omega
  · wram_simp
    rw [hyregs res (by decide) (by decide) (by decide) (by decide) (by decide), zres]
  · wram_simp; rw [← hndef, hal]; omega
  · wram_simp
    rw [hyrest f (Or.inl (by omega)) (Or.inl (by omega)), zF]
  · intro i hi
    wram_simp
    have h := (hyslots (n - 1 - i) (by omega) (by omega)).1
    rwa [show f + n - (n - 1 - i) = f + 1 + i by omega] at h
  · wram_simp
    rw [show f + 1 + n = f + n + 1 by omega, hyrest (f + n + 1) (Or.inr (by omega))
      (Or.inl (by omega)), zF']
  · intro i hi
    wram_simp
    have h := (hyslots (n - 1 - i) (by omega) (by omega)).2
    rwa [show f + n + 1 + n - (n - 1 - i) = f + 1 + n + 1 + i by omega] at h
  · intro c hc
    wram_simp
    rw [hyrest c (Or.inl (by omega)) (Or.inl (by omega)), zlow c hc]
  · wram_simp
    rw [hyregs pc (by decide) (by decide) (by decide) (by decide) (by decide), zpc, hP]
  · wram_simp
    rw [hyregs pn (by decide) (by decide) (by decide) (by decide) (by decide), zpn, hn]

/-- `ObjSetRevW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {vs : List (ℕ × ℕ)} {f : ℕ} (hf : x.regs (g frontier) = f) (hn : x.regs (g pn) = vs.length)
    (hc : ObjSetChainAt x.mem (x.regs (g pc)) vs f) (hfit : Fits w (f + alloc vs.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time vs.length) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + alloc vs.length ∧ y.mem f = vs.length ∧
      (∀ i (hi : i < vs.length), y.mem (f + 1 + i) = (vs[vs.length - 1 - i]'(by omega)).1) ∧
      y.mem (f + 1 + vs.length) = vs.length ∧
      (∀ i (hi : i < vs.length),
        y.mem (f + 1 + vs.length + 1 + i) = (vs[vs.length - 1 - i]'(by omega)).2) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pc) = x.regs (g pc) ∧
      y.regs (g pn) = x.regs (g pn) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hc hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ObjSetRevW

/-! ### `ObjSetFillW`: an array of one value -/

namespace ObjSetFillW

/-- Input: the length `N` (kept). -/
abbrev pn : Fin 12 := 0
/-- Input: the value (kept). -/
abbrev pv : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- Output: the array. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- The loop counter. -/
abbrev k : Fin 12 := 5
/-- Address scratch. -/
abbrev t : Fin 12 := 6
/-- The first cell after the length. -/
abbrev d : Fin 12 := 7

/-- One cell. -/
def body : Code .standard 12 := ram[ t ← d + k; *t ← pv; k ← k + one ]

/-- All cells. -/
def loop : Code .standard 12 := .loop (.lt k pn) body

/-- **The array `[N, v, …, v]`.** -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; *res ← pn; d ← res + one; k ← #0; ⟪loop⟫; t ← d + pn; frontier ← t ]

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := 5 * N + 10

/-- The cells written. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The invariant of the loop after `j` cells. -/
def FInv (z : Data 12) (D v : ℕ) (j : ℕ) (y : Data 12) : Prop :=
  (∀ i < j, y.mem (D + i) = v) ∧ (∀ c, (c < D ∨ D + j ≤ c) → y.mem c = z.mem c) ∧
    ∀ r : Fin 12, r ≠ t → r ≠ k → y.regs r = z.regs r

theorem fill_step {w D v N : ℕ} {z : Data 12} (hd : z.regs d = D) (hv : z.regs pv = v)
    (hone : z.regs one = 1) (hfit : Fits w (D + N)) (y : Data 12) (hy : FInv z D v (y.regs k) y)
    (hlt : y.regs k < N) :
    ∃ y', ExecWithin w body y y' 3 ∧ FInv z D v (y.regs k + 1) y' ∧ y'.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hw, hrest, hregs⟩ := hy
  have yd : y.regs d = D := by rw [hregs d (by decide) (by decide), hd]
  have yv : y.regs pv = v := by rw [hregs pv (by decide) (by decide), hv]
  have yone : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have f1 : Fits w (D + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hj, yd, yv, yone]
  refine ⟨⟨fun i hi => ?_, fun c hc => ?_, fun r h₁ h₂ => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne : D + i ≠ D + j := by omega
      wram_simp
      exact hw i hi
    · wram_simp
  · have hne : c ≠ D + j := by omega
    wram_simp
    exact hrest c (by omega)
  · wram_simp
    exact hregs r h₁ h₂

set_option maxHeartbeats 4000000 in
/-- **The array of one value on the word RAM.** With `N` at `pn` and `v` at `pv`, the program
writes `[N, v, …, v]` (`N` copies) at the frontier `f`, leaves `f` in `res` and `f + N + 1` in
`frontier`, within `time N` instructions; memory below `f` and `pn`, `pv` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N v f : ℕ} (hf : x.regs frontier = f) (hN : x.regs pn = N)
    (hv : x.regs pv = v) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧ y.regs frontier = f + alloc N ∧
      y.mem f = N ∧ (∀ i < N, y.mem (f + 1 + i) = v) ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pn = x.regs pn ∧ y.regs pv = x.regs pv := by
  have hal : alloc N = N + 1 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hN]
  refine WP.name fun z hz => ?_
  have zd : z.regs d = f + 1 := by subst hz; wram_simp
  have zv : z.regs pv = v := by subst hz; wram_simp [hv]
  have zone : z.regs one = 1 := by subst hz; wram_simp
  have zk : z.regs k = 0 := by subst hz; wram_simp
  have zpn : z.regs pn = N := by subst hz; wram_simp [hN]
  have zres : z.regs res = f := by subst hz; wram_simp [hf]
  have zlow : ∀ c < f, z.mem c = x.mem c := fun c hc => by subst hz; wram_simp
  have zF : z.mem f = N := by subst hz; wram_simp
  have hI₀ : FInv z (f + 1) v (z.regs k) z := by
    rw [zk]
    exact ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨y, hy, ⟨hyw, hyrest, hyregs⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := pn) (N := N) (T := 3) (body := body) (FInv z (f + 1) v)
    (fun y hy => by rw [hy.2.2 pn (by decide) (by decide), zpn])
    (fun y hy hlt => fill_step zd zv zone (hfit.of_le (by omega)) y hy hlt) (by omega) hI₀
  rw [zk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  have yd : y.regs d = f + 1 := by rw [hyregs d (by decide) (by decide), zd]
  have ypn : y.regs pn = N := by rw [hyregs pn (by decide) (by decide), zpn]
  have f3 : Fits w (f + 1 + N) := hfit.of_le (by omega)
  wram_exec [yd, ypn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time; omega
  · wram_simp
    rw [hyregs res (by decide) (by decide), zres]
  · wram_simp; rw [hal]; omega
  · wram_simp
    rw [hyrest f (Or.inl (by omega)), zF]
  · intro i hi
    wram_simp
    exact hyw i hi
  · intro c hc
    wram_simp
    rw [hyrest c (Or.inl (by omega)), zlow c hc]
  · wram_simp
    rw [ypn, hN]
  · wram_simp
    rw [hyregs pv (by decide) (by decide), zv, hv]

/-- `ObjSetFillW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {N v f : ℕ}
    (hf : x.regs (g frontier) = f) (hN : x.regs (g pn) = N) (hv : x.regs (g pv) = v)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + alloc N ∧ y.mem f = N ∧ (∀ i < N, y.mem (f + 1 + i) = v) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pn) = x.regs (g pn) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hN hv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- An array of ones is the set of all vertices. -/
theorem vsetAt_univ_of_fill {w N p F : ℕ} {m : ℕ → ℕ} (hp : p + N < F) (h0 : m p = N)
    (h1 : ∀ i < N, m (p + 1 + i) = 1) : VSetAt w m p (Finset.univ : Finset (Fin N)) F :=
  ⟨hp, h0, fun i => by rw [h1 i i.2, ite_eq_left (Finset.mem_univ i)]⟩

/-- An array of zeros is the empty set of vertices. -/
theorem vsetAt_empty_of_fill {w N p F : ℕ} {m : ℕ → ℕ} (hp : p + N < F) (h0 : m p = N)
    (h1 : ∀ i < N, m (p + 1 + i) = 0) : VSetAt w m p (∅ : Finset (Fin N)) F :=
  ⟨hp, h0, fun i => by rw [h1 i i.2, ite_eq_right (Finset.notMem_empty i)]⟩

end ObjSetFillW

end ShortestVectorLIP.WordRAM.SW19W
