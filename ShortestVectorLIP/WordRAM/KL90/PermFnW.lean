import ShortestVectorLIP.WordRAM.KL90.PairW

/-!
# [KL90] stages W2–W3 on the word RAM: permutations from functions

Word-RAM (Level W) refinement of `permOfFn` of `Algorithm/KL90/Basic.lean`: the permutation with
underlying function `g : Fin m → Fin m` when `g` is injective, and the identity otherwise. Luks's
induced actions (the conjugation action `χ` of Luk93, Prop. 7.3, the action of Lemma 9.5 on the
orbits of an abelian normal subgroup, and the actions on blocks and representatives) are defined
pointwise and made into permutations by `permOfFn`. No result of the paper is proved here.

## Level F

* `permFnCond_iff`: the defining condition of `permOfFn` (`searchInv g (g x) = x` for all `x`) is
  injectivity;
* `permOfFn_apply_ite`: `permOfFn g i = if Injective g then g i else i`;
* `InjUpTo g j` (injective on the points below `j`), `injUpTo_succ_iff`, `injUpTo_iff`.

## The program `PermFnW` (16 registers: `pg 0, frontier 2, res 3, …`)

From a function array `g` at `pg` (the layout of `PermAt` without bijectivity: cell `pg` = `m`, cell
`pg + 1 + i` = `g i`), it writes `permOfFn g` (`PermAt`) at `res = f`: the header `m` at `f`, a mark
array of `m` cells at `f + 1 + m` (zeroed, then one pass marking the values and raising a flag at the
first repeated value), then the entries `g i` (no repetition) or `i` (otherwise) at `f + 1 + i`.
`time m = 35 m + 20`, `alloc m = 2 m + 1` (exactly).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable {m : ℕ}

/-- The condition in the definition of `permOfFn` is injectivity. -/
theorem permFnCond_iff (g : Fin m → Fin m) :
    (∀ x, searchInv g (g x) = x) ↔ Function.Injective g := by
  constructor
  · intro h a b e
    rw [← h a, ← h b, e]
  · intro h x
    exact searchInv_apply h x

/-- **`permOfFn` pointwise**: `g` where it is injective, the identity otherwise. -/
theorem permOfFn_apply_ite (g : Fin m → Fin m) (i : Fin m) :
    permOfFn g i = if Function.Injective g then g i else i := by
  by_cases h : Function.Injective g
  · rw [ite_eq_left h, permOfFn_apply h]
  · rw [ite_eq_right h]
    have e : permOfFn g = 1 := by
      unfold permOfFn
      rw [dite_eq_right fun h' => h ((permFnCond_iff g).1 h')]
    rw [e]
    rfl

/-- `g` is injective on the points below `j`. -/
def InjUpTo (g : Fin m → Fin m) (j : ℕ) : Prop :=
  ∀ a b : Fin m, a.val < j → b.val < j → g a = g b → a = b

instance (g : Fin m → Fin m) (j : ℕ) : Decidable (InjUpTo g j) := by
  unfold InjUpTo; infer_instance

/-- Injectivity on the points below `0`. -/
theorem injUpTo_zero (g : Fin m → Fin m) : InjUpTo g 0 :=
  fun _ _ ha => absurd ha (Nat.not_lt_zero _)

/-- One more point: injective below `j + 1` iff injective below `j` and the value at `j` is new. -/
theorem injUpTo_succ_iff (g : Fin m → Fin m) {j : ℕ} (hj : j < m) :
    InjUpTo g (j + 1) ↔ InjUpTo g j ∧ ∀ a : Fin m, a.val < j → g a ≠ g ⟨j, hj⟩ := by
  constructor
  · intro h
    refine ⟨fun a b ha hb e => h a b (by omega) (by omega) e, fun a ha e => ?_⟩
    have := congrArg Fin.val (h a ⟨j, hj⟩ (by omega) (by simp) e)
    simp at this
    omega
  · rintro ⟨h, hnew⟩ a b ha hb e
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · exact h a b ha hb e
    · have hb' : b = ⟨j, hj⟩ := Fin.ext hb
      subst hb'
      exact absurd e (hnew a ha)
    · have ha' : a = ⟨j, hj⟩ := Fin.ext ha
      subst ha'
      exact absurd e.symm (hnew b hb)
    · exact Fin.ext (ha.trans hb.symm)

/-- Injective below `m` is injective. -/
theorem injUpTo_iff (g : Fin m → Fin m) : InjUpTo g m ↔ Function.Injective g :=
  ⟨fun h a b e => h a b a.2 b.2 e, fun h _ _ _ _ e => h e⟩

end LevelF

/-! ### The program -/

namespace PermFnW

/-- Input: the function array `g` (preserved). -/
abbrev pg : Fin 16 := 0
/-- The degree `m` (read from the array). -/
abbrev mm : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: the address of `permOfFn g`, the initial frontier. -/
abbrev res : Fin 16 := 3
/-- `0` while no value repeats. -/
abbrev bad : Fin 16 := 4
/-- Loop index. -/
abbrev kk : Fin 16 := 5
/-- Value scratch. -/
abbrev t : Fin 16 := 6
/-- Address scratch. -/
abbrev u : Fin 16 := 7
/-- Address scratch. -/
abbrev p : Fin 16 := 8
/-- Constant one. -/
abbrev one : Fin 16 := 9
/-- Constant zero. -/
abbrev zero : Fin 16 := 10
/-- The base of the mark array. -/
abbrev mk : Fin 16 := 11

/-- Clear one mark. -/
def zbody : Code .standard 16 := ram[ p ← mk + kk; *p ← zero; kk ← kk + one ]

/-- Clear all marks. -/
def zloop : Code .standard 16 := .loop (.lt kk mm) zbody

/-- Mark the value at `kk`; raise the flag if it was marked already. -/
def cbody : Code .standard 16 := ram[
  p ← pg + one; p ← p + kk; t ← *p; u ← mk + t; t ← *u;
  if t = zero then [ *u ← one ] else [ bad ← one ]; kk ← kk + one ]

/-- Mark all values. -/
def cloop : Code .standard 16 := .loop (.lt kk mm) cbody

/-- Write the entry at `kk`: the value (no repetition) or the point. -/
def wbody : Code .standard 16 := ram[
  p ← pg + one; p ← p + kk; t ← *p; if bad = zero then [ t ← t ] else [ t ← kk ];
  u ← res + one; u ← u + kk; *u ← t; kk ← kk + one ]

/-- Write all entries. -/
def wloop : Code .standard 16 := .loop (.lt kk mm) wbody

/-- **`permOfFn g`** at the frontier. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; mm ← *pg; res ← frontier; *res ← mm; mk ← res + one; mk ← mk + mm;
  kk ← #0; ⟪zloop⟫; bad ← #0; kk ← #0; ⟪cloop⟫; kk ← #0; ⟪wloop⟫; frontier ← mk + mm ]

/-- The instruction bound for degree `m`. -/
def time (m : ℕ) : ℕ := 35 * m + 20

/-- The cells allocated for degree `m`. -/
def alloc (m : ℕ) : ℕ := 2 * m + 1

/-- The registers kept by the loops. -/
structure Keep (P m f : ℕ) (y : Data 16) : Prop where
  pg_eq : y.regs pg = P
  mm_eq : y.regs mm = m
  res_eq : y.regs res = f
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  mk_eq : y.regs mk = f + 1 + m

/-- The invariant of the clearing loop after `j` marks. -/
def ZInv (P m f : ℕ) (M : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  Keep P m f y ∧ (∀ a < f + 1 + m, y.mem a = M a) ∧ ∀ v < j, y.mem (f + 1 + m + v) = 0

theorem zbody_step {w P m f : ℕ} {M : ℕ → ℕ} (hfit : Fits w (f + 1 + m + m)) (y : Data 16)
    (hy : ZInv P m f M (y.regs kk) y) (hlt : y.regs kk < m) :
    ∃ z, ExecWithin w zbody y z 3 ∧ ZInv P m f M (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hlo, hz⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hlt hz ⊢
  have f1 : Fits w (f + 1 + m + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold zbody
  wram_exec [h5, hj, h4, h3]
  refine ⟨⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
    by wram_simp [h4], by wram_simp [h5]⟩, fun a ha => ?_, fun v hv => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hlo a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · wram_simp
      exact hz v hv
    · wram_simp

/-- The marks after the values at the points below `j`. -/
def markVal {m : ℕ} (g : Fin m → Fin m) (j v : ℕ) : ℕ :=
  if ∃ a : Fin m, a.val < j ∧ (g a : ℕ) = v then 1 else 0

/-- The invariant of the marking loop after `j` points. -/
def CInv {m : ℕ} (g : Fin m → Fin m) (P f : ℕ) (M : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  Keep P m f y ∧ (∀ a < f + 1 + m, y.mem a = M a) ∧
    (∀ v < m, y.mem (f + 1 + m + v) = markVal g j v) ∧
    y.regs bad = if InjUpTo g j then 0 else 1

theorem cbody_step {w P f : ℕ} {m : ℕ} {g : Fin m → Fin m} {M : ℕ → ℕ}
    (hP : P + 1 + m ≤ f) (hg : ∀ i : Fin m, M (P + 1 + i) = g i)
    (hfit : Fits w (f + 1 + m + m)) (y : Data 16)
    (hy : CInv g P f M (y.regs kk) y) (hlt : y.regs kk < m) :
    ∃ z, ExecWithin w cbody y z 12 ∧ CInv g P f M (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hlo, hmk, hbad⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hlt hmk hbad ⊢
  have hgj : y.mem (P + 1 + j) = (g ⟨j, hlt⟩ : ℕ) := by
    rw [hlo _ (by omega)]; exact hg ⟨j, hlt⟩
  have hgl : (g ⟨j, hlt⟩ : ℕ) < m := (g ⟨j, hlt⟩).2
  have hmj := hmk _ hgl
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + m + (g ⟨j, hlt⟩ : ℕ)) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  have hsucc := injUpTo_succ_iff g hlt
  by_cases hE : ∃ a : Fin m, a.val < j ∧ (g a : ℕ) = (g ⟨j, hlt⟩ : ℕ)
  · -- a repeated value: raise the flag
    have hm1 : y.mem (f + 1 + m + (g ⟨j, hlt⟩ : ℕ)) = 1 := by
      rw [hmj]; unfold markVal; rw [ite_eq_left hE]
    unfold cbody
    wram_exec [h0, h1, h3, h4, h5, hj, hgj, hm1]
    refine ⟨⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5]⟩, fun a ha => ?_, fun v hv => ?_, ?_⟩, by wram_simp⟩
    · wram_simp; exact hlo a ha
    · wram_simp
      rw [hmk v hv]
      unfold markVal
      by_cases hv' : v = (g ⟨j, hlt⟩ : ℕ)
      · subst hv'
        rw [ite_eq_left hE, ite_eq_left ⟨⟨j, hlt⟩, by simp, rfl⟩]
      · congr 1
        refine propext ⟨fun ⟨a, ha, e⟩ => ⟨a, by omega, e⟩, fun ⟨a, ha, e⟩ => ⟨a, ?_, e⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
        · exact ha
        · exact absurd (by rw [← e]; congr 2; exact Fin.ext ha) hv'
    · wram_simp [h3]
      obtain ⟨a, ha, e⟩ := hE
      rw [ite_eq_right fun h => (hsucc.1 h).2 a ha (Fin.ext e)]
  · -- a new value: mark it
    have hm0 : y.mem (f + 1 + m + (g ⟨j, hlt⟩ : ℕ)) = 0 := by
      rw [hmj]; unfold markVal; rw [ite_eq_right hE]
    unfold cbody
    wram_exec [h0, h1, h3, h4, h5, hj, hgj, hm0]
    refine ⟨⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5]⟩, fun a ha => ?_, fun v hv => ?_, ?_⟩, by wram_simp⟩
    · wram_simp
      exact hlo a ha
    · by_cases hv' : v = (g ⟨j, hlt⟩ : ℕ)
      · subst hv'
        wram_simp
        unfold markVal
        rw [ite_eq_left ⟨⟨j, hlt⟩, by simp, rfl⟩]
      · wram_simp
        rw [hmk v hv]
        unfold markVal
        congr 1
        refine propext ⟨fun ⟨a, ha, e⟩ => ⟨a, by omega, e⟩, fun ⟨a, ha, e⟩ => ⟨a, ?_, e⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
        · exact ha
        · exact absurd (by rw [← e]; congr 2; exact Fin.ext ha) hv'
    · wram_simp [hbad]
      have hnew : ∀ a : Fin m, a.val < j → g a ≠ g ⟨j, hlt⟩ :=
        fun a ha e => hE ⟨a, ha, congrArg Fin.val e⟩
      by_cases hI : InjUpTo g j
      · rw [ite_eq_left hI, ite_eq_left (hsucc.2 ⟨hI, hnew⟩)]
      · rw [ite_eq_right hI, ite_eq_right fun h => hI (hsucc.1 h).1]

/-- The entries written below `j`. -/
def entryVal {m : ℕ} (g : Fin m → Fin m) (B k : ℕ) : ℕ :=
  if h : k < m then (if B = 0 then (g ⟨k, h⟩ : ℕ) else k) else 0

/-- The invariant of the writing loop after `j` entries. -/
def WInv {m : ℕ} (g : Fin m → Fin m) (P f B : ℕ) (M : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  Keep P m f y ∧ y.regs bad = B ∧ (∀ a < f + 1, y.mem a = M a) ∧
    ∀ k < j, y.mem (f + 1 + k) = entryVal g B k

theorem wbody_step {w P f B : ℕ} {m : ℕ} {g : Fin m → Fin m} {M : ℕ → ℕ}
    (hP : P + 1 + m ≤ f) (hg : ∀ i : Fin m, M (P + 1 + i) = g i)
    (hfit : Fits w (f + 1 + m + m)) (y : Data 16)
    (hy : WInv g P f B M (y.regs kk) y) (hlt : y.regs kk < m) :
    ∃ z, ExecWithin w wbody y z 12 ∧ WInv g P f B M (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hb, hlo, hw⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hlt hw ⊢
  have hgj : y.mem (P + 1 + j) = (g ⟨j, hlt⟩ : ℕ) := by
    rw [hlo _ (by omega)]; exact hg ⟨j, hlt⟩
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have hgl : (g ⟨j, hlt⟩ : ℕ) < m := (g ⟨j, hlt⟩).2
  have f6 : Fits w (g ⟨j, hlt⟩ : ℕ) := hfit.of_le (by omega)
  have f7 : Fits w j := hfit.of_le (by omega)
  by_cases hB : B = 0
  · subst hB
    unfold wbody
    wram_exec [h0, h2, h3, h4, hj, hgj, hb]
    refine ⟨⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5]⟩, by wram_simp [hb], fun a ha => ?_, fun k hk => ?_⟩,
      by wram_simp⟩
    · wram_simp
      exact hlo a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · wram_simp
        exact hw k hk
      · wram_simp
        unfold entryVal
        rw [dite_eq_left hlt]
        rfl
  · unfold wbody
    wram_exec [h0, h2, h3, h4, hj, hgj, hb]
    refine ⟨⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5]⟩, by wram_simp [hb], fun a ha => ?_, fun k hk => ?_⟩,
      by wram_simp⟩
    · wram_simp
      exact hlo a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · wram_simp
        exact hw k hk
      · wram_simp
        unfold entryVal
        rw [dite_eq_left hlt, ite_eq_right hB]

set_option maxHeartbeats 2000000 in
/-- **Permutations from functions.** For a function array `g : Fin m → Fin m` at `pg` (cell
`pg` = `m`, cell `pg + 1 + i` = `g i`, below the frontier `f`) and `f + alloc m` fitting a word, the
program writes `permOfFn g` (`PermAt`) at `res = f`, within `time m` instructions; the final
frontier is `f + alloc m`, memory below `f` and `pg` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {m f : ℕ} {g : Fin m → Fin m} (hf : x.regs frontier = f)
    (hg : x.regs pg + 1 + m ≤ f ∧ x.mem (x.regs pg) = m ∧
      ∀ i : Fin m, x.mem (x.regs pg + 1 + i) = g i)
    (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w program x y (time m) ∧ y.regs res = f ∧
      PermAt w y.mem f (permOfFn g) (y.regs frontier) ∧ y.regs frontier = f + alloc m ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pg = x.regs pg := by
  obtain ⟨hP, hm, hgv⟩ := hg
  obtain ⟨P, hPx⟩ : ∃ P, x.regs pg = P := ⟨_, rfl⟩
  rw [hPx] at hP hm hgv
  unfold alloc at hfit
  have hfit' : Fits w (f + 1 + m + m) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + m) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + m + m) := hfit.of_le (by omega)
  have fm : Fits w m := hfit.of_le (by omega)
  unfold program time
  wram_exec [hPx, hm, hf]
  refine WP.name fun y₀ hy₀ => ?_
  -- the memory after the header
  set M : ℕ → ℕ := Function.update x.mem f m with hM
  have hMlo : ∀ a < f, M a = x.mem a := fun a ha => by
    rw [hM, Function.update_of_ne (by omega)]
  have hMf : M f = m := by rw [hM, Function.update_self]
  have hMg : ∀ i : Fin m, M (P + 1 + i) = g i := fun i => by
    rw [hMlo _ (by omega)]; exact hgv i
  have hK₀ : Keep P m f y₀ := by
    subst hy₀
    exact ⟨by wram_simp [hPx], by wram_simp [hPx, hm], by wram_simp [hf], by wram_simp,
      by wram_simp, by wram_simp [hf, hPx, hm]⟩
  have hm₀ : y₀.mem = M := by subst hy₀; wram_simp [hf, hPx, hm]; exact hM.symm
  have hk₀ : y₀.regs kk = 0 := by subst hy₀; wram_simp
  -- clear the marks
  obtain ⟨y₁, hz₁, ⟨hK₁, hlo₁, hz₁v⟩, hk₁⟩ :=
    ExecWithin.loop_count (index := kk) (limit := mm) (body := zbody) (w := w)
      (ZInv P m f M) (fun y hy => hy.1.mm_eq) (zbody_step hfit') (by omega)
      (show ZInv P m f M (y₀.regs kk) y₀ from
        ⟨hK₀, fun a _ => by rw [hm₀], fun v hv => by rw [hk₀] at hv; omega⟩)
  rw [hk₀, Nat.sub_zero] at hz₁
  refine WP.of_execWithin hz₁ ?_
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hK₁
  wram_exec [g0, g1, g2, g3, g4, g5]
  refine WP.name fun y₂ hy₂ => ?_
  have hC₂ : CInv g P f M (y₂.regs kk) y₂ := by
    subst hy₂
    refine ⟨⟨by wram_simp [g0], by wram_simp [g1], by wram_simp [g2], by wram_simp [g3],
      by wram_simp [g4], by wram_simp [g5]⟩, fun a ha => by wram_simp; exact hlo₁ a ha,
      fun v hv => ?_, ?_⟩
    · wram_simp
      rw [hz₁v v hv]
      unfold markVal
      rw [ite_eq_right fun ⟨a, ha, _⟩ => absurd ha (Nat.not_lt_zero _)]
    · wram_simp
      rw [ite_eq_left (injUpTo_zero g)]
  have hk₂ : y₂.regs kk = 0 := by subst hy₂; wram_simp
  -- mark the values
  obtain ⟨y₃, hz₃, ⟨hK₃, hlo₃, -, hbad₃⟩, hk₃⟩ :=
    ExecWithin.loop_count (index := kk) (limit := mm) (body := cbody) (w := w)
      (CInv g P f M) (fun y hy => hy.1.mm_eq) (cbody_step (by omega) hMg hfit') (by omega) hC₂
  rw [hk₂, Nat.sub_zero] at hz₃
  refine WP.of_execWithin hz₃ ?_
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hK₃
  wram_exec [c0, c1, c2, c3, c4, c5]
  refine WP.name fun y₄ hy₄ => ?_
  set B := if InjUpTo g m then 0 else 1 with hB
  have hW₄ : WInv g P f B M (y₄.regs kk) y₄ := by
    subst hy₄
    refine ⟨⟨by wram_simp [c0], by wram_simp [c1], by wram_simp [c2], by wram_simp [c3],
      by wram_simp [c4], by wram_simp [c5]⟩, by wram_simp [hbad₃], fun a ha => by
        wram_simp; exact hlo₃ a (by omega), fun k hk => ?_⟩
    wram_simp at hk
  have hk₄ : y₄.regs kk = 0 := by subst hy₄; wram_simp
  -- write the entries
  obtain ⟨y₅, hz₅, ⟨hK₅, -, hlo₅, hw₅⟩, hk₅⟩ :=
    ExecWithin.loop_count (index := kk) (limit := mm) (body := wbody) (w := w)
      (WInv g P f B M) (fun y hy => hy.1.mm_eq) (wbody_step (by omega) hMg hfit') (by omega) hW₄
  rw [hk₄, Nat.sub_zero] at hz₅
  refine WP.of_execWithin hz₅ ?_
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hK₅
  wram_exec [e0, e1, e2, e5]
  refine ⟨by wram_simp [e2], ⟨?_, ?_, fun i => ?_⟩, by wram_simp [e5]; unfold alloc; omega,
    fun a ha => ?_, by wram_simp [e0, hPx]⟩
  · wram_simp [e5]; omega
  · wram_simp
    rw [hlo₅ f (by omega), hMf]
  · wram_simp
    rw [hw₅ i i.2, permOfFn_apply_ite]
    unfold entryVal
    rw [dite_eq_left i.2]
    by_cases hi : Function.Injective g
    · rw [ite_eq_left hi, hB, ite_eq_left ((injUpTo_iff g).2 hi), ite_eq_left rfl]
    · rw [ite_eq_right hi, hB, ite_eq_right fun h => hi ((injUpTo_iff g).1 h),
        ite_eq_right one_ne_zero]
  · wram_simp
    rw [hlo₅ a (by omega), hMlo a ha]

/-- **Permutations from functions on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {m f : ℕ} {g : Fin m → Fin m} (hf : x.regs (gr frontier) = f)
    (hg : x.regs (gr pg) + 1 + m ≤ f ∧ x.mem (x.regs (gr pg)) = m ∧
      ∀ i : Fin m, x.mem (x.regs (gr pg) + 1 + i) = g i)
    (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time m) ∧ y.regs (gr res) = f ∧
      PermAt w y.mem f (permOfFn g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + alloc m ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hg hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- `time` is monotone. -/
theorem time_mono {m m' : ℕ} (h : m ≤ m') : time m ≤ time m' := by unfold time; omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' : ℕ} (h : m ≤ m') : alloc m ≤ alloc m' := by unfold alloc; omega

end PermFnW

end ShortestVectorLIP.WordRAM.KL90W
