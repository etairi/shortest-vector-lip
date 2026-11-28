import SingleExponentialLIP.WordRAM.Linear.HalvingTools

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 2: conjugation and symbol sets

Continuation of `WordRAM/Linear/HalvingTools.lean`: word-RAM (Level W) routines refining exactly
the actions `conjAct` and `finsetAct` of `Algorithm/HalvingTools.lean` (Lemma 16 of the paper, the
objects acted on by the orbit searches of `stabF`), and the equality test of symbol sets. Every
routine follows the allocation discipline of `docs/BIGNUM_BRIEF.md` and has `exec` and
`exec_rename` with explicit `time` and `alloc`. No numbered statement of the paper is proved here.

## Representation

* `FinsetAt m p s f`: a set `s ⊆ Fin M` at `p`: the cell `p` holds `M`, the cell `p + 1 + i` the
  flag `1` if `i ∈ s` and `0` otherwise, all below `f` (`mono_mem`, `mono`).

## Programs

* `IntFlatW` (14 registers): the rational matrix `ratMat M` of a `d × d` integer table, flattened
  (`VecAt` of `flatEquiv d (ratMat M)`; the rationals point to the integers of the table and to a
  shared `1`); `time d = 15 d² + 25`, `alloc d = 3 d² + 3`.
* `ConjActW` (124 registers; `IntFlatW`, `IsoMatMulW`): `conjAct g Xs` from the tables of `g` and
  `g⁻¹` and the list `Xs` (`MatListAt`), each conjugate `rm g * X * rm g⁻¹` by two products, above
  its call frontier (`VecAbove`), into the pointer cells of the list reserved before them (no cited
  call is made); `time d n β ℓ = 2 IntFlatW.time d + n (IsoMatMulW.time d β ℓ +
  IsoMatMulW.time d β₁ β₁ + 26) + 30` with `β₁ = conjBits d β = 4 β (d + 1) + 3`; the conjugates
  have entries of at most `conjBits d β₁` bits (`ratBits_conj_le`).
* `FinsetActW` (12 registers): the image `s.image σ` of a set of symbols under a permutation
  (`PermAt`), so `finsetAct sym g s` for `σ = sym g`; `time M = 9 M + 12`, `alloc M = M + 1`.
* `FinsetEqW` (11 registers): the flag of `a = b` for two sets of symbols (the test of
  `stabF … (finsetAct sym) (fun a b => decide (a = b))`); `time M = 12 M + 10`, no cells.
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF
open scoped Matrix

/-! ### The rational image of an integer matrix, flattened -/

namespace IntFlatW

/-- The address of the integer table (`IntMatTableAt`; preserved). -/
abbrev pu : Fin 14 := 0
/-- The frontier. -/
abbrev frontier : Fin 14 := 1
/-- The result: the address of the flattened matrix, the initial frontier. -/
abbrev res : Fin 14 := 2
/-- Constant one. -/
abbrev one : Fin 14 := 3
/-- Constant two. -/
abbrev two : Fin 14 := 4
/-- The dimension `d`. -/
abbrev dd : Fin 14 := 5
/-- The number `d²` of entries. -/
abbrev len : Fin 14 := 6
/-- The first pointer cell of the table. -/
abbrev ubase : Fin 14 := 7
/-- The address of the shared natural number `1`. -/
abbrev pone : Fin 14 := 8
/-- The address of the rational records. -/
abbrev cdat : Fin 14 := 9
/-- The entry index. -/
abbrev e : Fin 14 := 10
/-- Scratch. -/
abbrev t : Fin 14 := 11
/-- Scratch. -/
abbrev s : Fin 14 := 12
/-- Scratch. -/
abbrev u : Fin 14 := 13

/-- Entry `e`: the rational record at `cdat + 2 e` (pointers to the integer of the table and to the
shared `1`), and its address in the pointer cell `res + 1 + e`. -/
def body : Code .standard 14 := ram[
  t ← ubase + e; t ← *t;
  s ← e + e; s ← cdat + s; *s ← t; s ← s + one; *s ← pone;
  s ← e + e; s ← cdat + s; u ← res + one; u ← u + e; *u ← s;
  e ← e + one ]

/-- **The flattened rational image of an integer table**: the length cell `d²` and `d²` pointer
cells at the frontier, the shared `1`, then the records of the entries. -/
def program : Code .standard 14 := ram[
  one ← #1; two ← #2; dd ← *pu; len ← dd * dd; ubase ← pu + two;
  res ← frontier; *res ← len;
  pone ← res + one; pone ← pone + len; *pone ← one; t ← pone + one; *t ← one;
  cdat ← pone + two; e ← #0;
  while e < len do [ ⟪body⟫ ];
  t ← len + len; frontier ← cdat + t ]

/-- The instruction bound for a `d × d` table. -/
def time (d : ℕ) : ℕ := 15 * (d * d) + 25

/-- The cells allocated: the vector, the shared `1` and the records. -/
def alloc (d : ℕ) : ℕ := 3 * (d * d) + 3

/-- The invariant after `e₀` entries. -/
def Inv (x : Data 14) (pU d f : ℕ) (e₀ : ℕ) (y : Data 14) : Prop :=
  y.regs pu = pU ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = d * d ∧
    y.regs ubase = pU + 2 ∧ y.regs pone = f + 1 + d * d ∧ y.regs cdat = f + 1 + d * d + 2 ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = d * d ∧ y.mem (f + 1 + d * d) = 1 ∧
    y.mem (f + 1 + d * d + 1) = 1 ∧
    ∀ e' < e₀, y.mem (f + 1 + d * d + 2 + (e' + e')) = x.mem (pU + 2 + e') ∧
      y.mem (f + 1 + d * d + 2 + (e' + e') + 1) = f + 1 + d * d ∧
      y.mem (f + 1 + e') = f + 1 + d * d + 2 + (e' + e')

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 14} {pU d f : ℕ} (hpU : pU + 2 + d * d ≤ f)
    (hfit : Fits w (f + alloc d)) (y : Data 14) (hy : Inv x pU d f (y.regs e) y)
    (hlt : y.regs e < d * d) :
    ∃ z, ExecWithin w body y z 13 ∧ Inv x pU d f (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hpu, hres, hone, hlen, hub, hpone, hcdat, hmem, hm0, hm1, hm2, hcells⟩ := hy
  have hal : alloc d = 3 * (d * d) + 3 := rfl
  have hf1 : Fits w (pU + 2 + e₀) := hfit.of_le (by omega)
  have hf2 : Fits w (e₀ + e₀) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + d * d + 2 + (e₀ + e₀)) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 1 + d * d + 2 + (e₀ + e₀) + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf6 : Fits w (f + 1 + e₀) := hfit.of_le (by omega)
  have hf7 : Fits w (e₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pU + 2 + e₀) = x.mem (pU + 2 + e₀) := hmem _ (by omega)
  unfold body
  wram_exec [hub, he, hrd, hcdat, hone, hpone, hres]
  refine ⟨⟨by wram_simp [hpu], by wram_simp [hres], by wram_simp [hone], by wram_simp [hlen],
    by wram_simp [hub], by wram_simp [hpone], by wram_simp [hcdat], fun c hc => ?_, ?_, ?_, ?_,
    fun e' he' => ?_⟩, by wram_simp⟩
  · wram_simp; exact hmem c hc
  · wram_simp; exact hm0
  · wram_simp; exact hm1
  · wram_simp; exact hm2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · obtain ⟨h₁, h₂, h₃⟩ := hcells e' he''
      refine ⟨?_, ?_, ?_⟩
      · wram_simp; exact h₁
      · wram_simp; exact h₂
      · wram_simp; exact h₃
    · subst he''
      refine ⟨?_, ?_, ?_⟩
      · wram_simp
      · wram_simp
      · wram_simp

/-- **The flattened rational image of an integer table.** For `w ≥ 2` and the table of a `d × d`
integer matrix `M` at `pu` (`IntMatTableAt`) below the frontier `f`, with `f + alloc d` fitting a
word, the program writes at `f` the flattened rational matrix `ratMat M` (`VecAt` of
`flatEquiv d (ratMat M)`; each rational points to the integer of the table and to a shared `1`),
leaves `f` in `res` and sets the frontier to `f + alloc d`, within `time d` instructions. Memory
below `f` and `pu` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 14) {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {f : ℕ}
    (hf : x.regs frontier = f) (hpu : IntMatTableAt w x.mem (x.regs pu) M f)
    (hfit : Fits w (f + alloc d)) :
    ∃ y, ExecWithin w program x y (time d) ∧ y.regs res = f ∧
      VecAt w y.mem f (flatEquiv d (ratMat M)) (y.regs frontier) ∧
      y.regs frontier = f + alloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pu = x.regs pu := by
  obtain ⟨pU, hpU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  have hpu' := hpu
  rw [hpU] at hpu'
  obtain ⟨hUsz, hUr, hUc, hUe⟩ := intMatTableAt_iff.1 hpu'
  have hal : alloc d = 3 * (d * d) + 3 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hdd : Fits w (d * d) := hfit.of_le (by omega)
  have hpu2 : Fits w (pU + 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + d * d) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + d * d + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 1 + d * d + 2) := hfit.of_le (by omega)
  have hf5 : Fits w (d * d + d * d) := hfit.of_le (by omega)
  have hf6 : Fits w (f + 1 + d * d + 2 + (d * d + d * d)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpU, hUr, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x pU d f (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp [hpU], by wram_simp [hf], by wram_simp, by wram_simp, by wram_simp [hpU],
      by wram_simp [hf], by wram_simp [hf], fun c hc => ?_, ?_, ?_, ?_,
      fun e' he' => absurd he' (by omega)⟩
    · wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf]
  obtain ⟨y₂, hy₂, ⟨hpu₂, hres₂, -, hlen₂, -, -, hcdat₂, hmem₂, hm0, hm1, hm2, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := e) (limit := len) (body := body) (Inv x pU d f)
      (fun y hy => hy.2.2.2.1) (body_step (by omega) hfit)
      (by rw [he₁]; exact Nat.zero_le _) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hlen₂, hcdat₂]
  refine ⟨by unfold time; omega, by wram_simp [hres₂], ?_, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem₂ a ha, by wram_simp [hpu₂, hpU]⟩
  wram_simp
  refine ⟨by omega, hm0, fun i => ?_⟩
  obtain ⟨c₁, c₂, c₃⟩ := hcells₂ i i.2
  rw [c₃]
  have hi : (i : ℕ) = (i.divNat : ℕ) * d + i.modNat := by
    rw [Fin.coe_divNat, Fin.coe_modNat]
    exact (Nat.div_add_mod' _ _).symm
  have hIt := hUe i.divNat i.modNat
  rw [← hi] at hIt
  rw [IsoMat.flat_apply',
    show ratMat M i.divNat i.modNat = ((M i.divNat i.modNat : ℤ) : ℚ) from rfl]
  refine CosetOps.ratAt_intCast hw (by omega) ?_ (by rw [c₂]; exact hm1) (by rw [c₂]; exact hm2)
    (by rw [c₂]; omega)
  rw [c₁]
  exact (hIt.mono_mem fun a ha => hmem₂ a ha).mono (by omega)

/-- **The flattened rational image on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpu : IntMatTableAt w x.mem (x.regs (g pu)) M f) (hfit : Fits w (f + alloc d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d) ∧ y.regs (g res) = f ∧
      VecAt w y.mem f (flatEquiv d (ratMat M)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pu) = x.regs (g pu) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpu hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IntFlatW

/-! ### Conjugation of a list of matrices (`conjAct`) -/

section ConjF

/-- The bit bound of a product of two matrices with entries of at most `β` bits. -/
def conjBits (d β : ℕ) : ℕ := 4 * β * (d + 1) + 3

/-- `β ≤ conjBits d β`. -/
theorem le_conjBits (d β : ℕ) : β ≤ conjBits d β := by
  unfold conjBits; nlinarith

/-- **Heights of the conjugates**: `rm g * X * rm g⁻¹` has entries of at most
`conjBits d (conjBits d β)` bits for `X`, `g`, `g⁻¹` with entries of at most `β` bits. -/
theorem ratBits_conj_le {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {g : GL (Fin d) ℤ} {X : Mat d} {β : ℕ}
    (hX : ∀ i j, ratBits (X i j) ≤ β) (hg : ∀ i j, ratBits (rm g i j) ≤ β)
    (hgi : ∀ i j, ratBits (rm g⁻¹ i j) ≤ β) (i j : Fin d) :
    ratBits ((rm g * X * rm g⁻¹) i j) ≤ conjBits d (conjBits d β) := by
  have h₁ : ∀ i j, ratBits ((rm g * X) i j) ≤ conjBits d β := fun i j =>
    ConjW.ratBits_mul_le hw hg hX i j
  exact ConjW.ratBits_mul_le hw h₁ (fun i j => (hgi i j).trans (le_conjBits d β)) i j

/-- The flattened entry `k` of `conjAct g Xs`. -/
theorem conjAct_map_get {d : ℕ} (g : GL (Fin d) ℤ) (Xs : List (Mat d))
    (k : Fin ((conjAct g Xs).map (flatEquiv d)).length) :
    ((conjAct g Xs).map (flatEquiv d)).get k =
      flatEquiv d (rm g * Xs[(k : ℕ)]'(by have := k.2; simp [conjAct] at this; exact this) *
        rm g⁻¹) := by
  rw [List.get_eq_getElem]
  simp only [conjAct, List.getElem_map]

/-- The length of `conjAct g Xs`. -/
theorem length_conjAct_map {d : ℕ} (g : GL (Fin d) ℤ) (Xs : List (Mat d)) :
    ((conjAct g Xs).map (flatEquiv d)).length = Xs.length := by
  simp [conjAct]

end ConjF

namespace ConjActW

/-- `IntFlatW.pu` in the bank. -/
abbrev ifPu : Fin 124 := 0
/-- `IntFlatW.frontier` in the bank. -/
abbrev ifFrontier : Fin 124 := 1
/-- `IntFlatW.res` in the bank. -/
abbrev ifRes : Fin 124 := 2
/-- `IsoMatMulW.pa` in the bank. -/
abbrev mmPa : Fin 124 := 90
/-- `IsoMatMulW.pb` in the bank. -/
abbrev mmPb : Fin 124 := 91
/-- `IsoMatMulW.dd` in the bank. -/
abbrev mmDd : Fin 124 := 92
/-- `IsoMatMulW.beta` in the bank. -/
abbrev mmBeta : Fin 124 := 93
/-- `IsoMatMulW.half` in the bank. -/
abbrev mmHalf : Fin 124 := 94
/-- `IsoMatMulW.frontier` in the bank. -/
abbrev mmFrontier : Fin 124 := 95
/-- `IsoMatMulW.res` in the bank. -/
abbrev mmRes : Fin 124 := 96
/-- The table of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 124 := 107
/-- The table of `g⁻¹` (`IntMatTableAt`; preserved). -/
abbrev pgi : Fin 124 := 108
/-- The list `Xs` (`MatListAt`; preserved). -/
abbrev px : Fin 124 := 109
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 124 := 110
/-- The radix (preserved). -/
abbrev beta : Fin 124 := 111
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 124 := 112
/-- The frontier. -/
abbrev frontier : Fin 124 := 113
/-- The result: the address of the list of conjugates. -/
abbrev res : Fin 124 := 114
/-- The flattened `rm g`. -/
abbrev fa : Fin 124 := 115
/-- The flattened `rm g⁻¹`. -/
abbrev fb : Fin 124 := 116
/-- The loop index. -/
abbrev ii : Fin 124 := 117
/-- The length of `Xs`. -/
abbrev nx : Fin 124 := 118
/-- Scratch. -/
abbrev t : Fin 124 := 119
/-- Constant one. -/
abbrev one : Fin 124 := 120
/-- Constant two. -/
abbrev two : Fin 124 := 121
/-- The pointer cell of the next conjugate. -/
abbrev out : Fin 124 := 122
/-- The number `d²` of entries. -/
abbrev len : Fin 124 := 123

/-- One matrix `X`: the products `rm g * X` and `(rm g * X) * rm g⁻¹` (`IsoMatMulW`), the address
of the second into the next pointer cell of the list. -/
def body : Code .standard 124 := ram[
  t ← px + two; t ← t + ii; t ← *t;
  mmPa ← fa; mmPb ← t; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  t ← mmRes; frontier ← mmFrontier;
  mmPa ← t; mmPb ← fb; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  t ← mmRes; frontier ← mmFrontier;
  *out ← t; out ← out + one; ii ← ii + one ]

/-- **The conjugates `rm g * X * rm g⁻¹`** (`conjAct g Xs`): the flattened rational images of `g`
and `g⁻¹` (`IntFlatW`), the header of the list at the frontier, then the conjugates. -/
def program : Code .standard 124 := ram[
  one ← #1; two ← #2;
  ifPu ← pg; ifFrontier ← frontier;
  ⟪IntFlatW.program.rename (natBank (by norm_num))⟫;
  fa ← ifRes; frontier ← ifFrontier;
  ifPu ← pgi; ifFrontier ← frontier;
  ⟪IntFlatW.program.rename (natBank (by norm_num))⟫;
  fb ← ifRes; frontier ← ifFrontier;
  nx ← *px; len ← dd * dd;
  res ← frontier; *res ← nx; t ← res + one; *t ← len; t ← nx + two; frontier ← frontier + t;
  out ← res + two; ii ← #0;
  while ii < nx do [ ⟪body⟫ ] ]

/-- The instruction bound of one conjugate. -/
def bodyTime (d β ℓ : ℕ) : ℕ :=
  IsoMatMulW.time d β ℓ + IsoMatMulW.time d (conjBits d β) (conjBits d β) + 24

/-- The cells of one conjugate. -/
def bodyAlloc (d β ℓ : ℕ) : ℕ :=
  IsoMatMulW.alloc d β ℓ + IsoMatMulW.alloc d (conjBits d β) (conjBits d β)

/-- The instruction bound, for `n` matrices of dimension `d`, entries of at most `β` bits and `ℓ`
digits. -/
def time (d n β ℓ : ℕ) : ℕ := 2 * IntFlatW.time d + n * (bodyTime d β ℓ + 2) + 30

/-- The cells allocated. -/
def alloc (d n β ℓ : ℕ) : ℕ := 2 * IntFlatW.alloc d + n + 2 + n * bodyAlloc d β ℓ

/-- The invariant of the loop after `i` conjugates, with the flattened `rm g` at `f`, `rm g⁻¹` at
`f + IntFlatW.alloc d`, the list at `F₀`, the memory `m₀` below `F₀`, and the cells `A` of one
conjugate. -/
def LInv (w : ℕ) (x : Data 124) {d : ℕ} (g : GL (Fin d) ℤ) (Xs : List (Mat d)) (m₀ : ℕ → ℕ)
    (f F₀ A i : ℕ) (y : Data 124) : Prop :=
  y.regs px = x.regs px ∧ y.regs pg = x.regs pg ∧ y.regs pgi = x.regs pgi ∧ y.regs dd = d ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = F₀ ∧ y.regs fa = f ∧
    y.regs fb = f + IntFlatW.alloc d ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs nx = Xs.length ∧ y.regs out = F₀ + 2 + i ∧
    F₀ + 2 + Xs.length ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + 2 + Xs.length + i * A ∧
    y.mem F₀ = Xs.length ∧ y.mem (F₀ + 1) = d * d ∧
    (∀ k (hk : k < Xs.length), k < i →
      VecAbove w y.mem (y.mem (F₀ + 2 + k)) (flatEquiv d (rm g * Xs[k] * rm g⁻¹))
        (F₀ + 2 + Xs.length) (y.regs frontier)) ∧
    ∀ a < F₀, y.mem a = m₀ a

set_option maxHeartbeats 16000000 in
/-- **One conjugate.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 124) {d : ℕ} {g : GL (Fin d) ℤ}
    {Xs : List (Mat d)} {m₀ : ℕ → ℕ} {f F₀ β ℓ : ℕ}
    (hF₀ : f + 2 * IntFlatW.alloc d = F₀)
    (hXs : IsoMat.MatListAt w m₀ (x.regs px) Xs f)
    (hA : VecAt w m₀ f (flatEquiv d (rm g)) F₀)
    (hB : VecAt w m₀ (f + IntFlatW.alloc d) (flatEquiv d (rm g⁻¹)) F₀)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hgb : ∀ i j, ratBits (rm g i j) ≤ β) (hgd : ∀ i j, ratDigits w (rm g i j) ≤ ℓ)
    (hgib : ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    (hfit : Fits w (F₀ + Xs.length + 2 + Xs.length * bodyAlloc d β ℓ)) (y : Data 124)
    (hy : LInv w x g Xs m₀ f F₀ (bodyAlloc d β ℓ) (y.regs ii) y) (hlt : y.regs ii < Xs.length) :
    ∃ z, ExecWithin w body y z (bodyTime d β ℓ) ∧
      LInv w x g Xs m₀ f F₀ (bodyAlloc d β ℓ) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_px, g_pg, g_pgi, g_dd, g_beta, g_half, g_res, g_fa, g_fb, g_one, g_two, g_nx, g_out,
    hF0, hF, hk0, hk1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpX] at hXs g_px
  have hX₁ := matListAt_length hXs
  have hiA : (i + 1) * bodyAlloc d β ℓ ≤ Xs.length * bodyAlloc d β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (i + 1) * bodyAlloc d β ℓ = i * bodyAlloc d β ℓ + bodyAlloc d β ℓ := Nat.succ_mul _ _
  have hbA : bodyAlloc d β ℓ = IsoMatMulW.alloc d β ℓ +
      IsoMatMulW.alloc d (conjBits d β) (conjBits d β) := rfl
  have hbT : bodyTime d β ℓ = IsoMatMulW.time d β ℓ +
      IsoMatMulW.time d (conjBits d β) (conjBits d β) + 24 := rfl
  have hfX : Fits w (pX + 2 + i) := hfit.of_le (by omega)
  have hfX2 : Fits w (pX + 2) := hfit.of_le (by omega)
  have hmF : ∀ a < f, y.mem a = m₀ a := fun a ha => hmem a (by omega)
  have hXi : VecAt w y.mem (y.mem (pX + 2 + i)) (flatEquiv d Xs[i]) F :=
    RatVec.vecAt_mono (matListAt_entry (hXs.mono_mem hmF) hlt) (by omega)
  have hAy : VecAt w y.mem f (flatEquiv d (rm g)) F :=
    RatVec.vecAt_mono (hA.mono_mem hmem) (by omega)
  have hBy : VecAt w y.mem (f + IntFlatW.alloc d) (flatEquiv d (rm g⁻¹)) F :=
    RatVec.vecAt_mono (hB.mono_mem hmem) (by omega)
  -- the first product
  unfold body
  wram_exec [g_px, g_two, hi, g_fa, g_dd, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IsoMatMulW.exec hw (x₁.comap (natBank (k := 107) (n := 124) (by norm_num)))
    (A := rm g) (B := Xs[i]) (f := F) (β := β) (ℓ := ℓ)
    (by show x₁.regs mmBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs mmHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs mmFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs mmDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs mmPa) _ F; rw [em₁]; subst hx₁; wram_simp; exact hAy)
    (by show VecAt w x₁.mem (x₁.regs mmPb) _ F; rw [em₁]; subst hx₁; wram_simp; exact hXi)
    hgb hgd (hXb _ (List.getElem_mem _)) (hXd _ (List.getElem_mem _)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hP₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mmRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mmFrontier = F' := ⟨_, rfl⟩
  have hP₁' : VecAbove w y₁.mem F (flatEquiv d (rm g * Xs[i])) F F₁ := hF₁ ▸ hP₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + IsoMatMulW.alloc d β ℓ := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 124, 107 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 124, 107 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    have n₁ : q ≠ mmPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mmPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mmDd := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mmBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mmHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ mmFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [g₁ q hq]; subst hx₁; wram_simp
  have y₁fb : y₁.regs fb = f + IntFlatW.alloc d := by rw [k₁ fb (by decide) (by decide), g_fb]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide) (by decide), g_dd]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), g_half]
  have hB₁ : VecAt w y₁.mem (f + IntFlatW.alloc d) (flatEquiv d (rm g⁻¹)) F₁ :=
    RatVec.vecAt_mono (hBy.mono_mem hm₁) hlo₁'
  have hP₁b : ∀ a b, ratBits ((rm g * Xs[i]) a b) ≤ conjBits d β := fun a b =>
    ConjW.ratBits_mul_le hw hgb (hXb _ (List.getElem_mem _)) a b
  have hP₁d : ∀ a b, ratDigits w ((rm g * Xs[i]) a b) ≤ conjBits d β := fun a b =>
    (CosetOps.ratDigits_le_ratBits hw _).trans (hP₁b a b)
  -- the second product
  wram_exec [hres₁', hF₁, y₁fb, y₁dd, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoMatMulW.exec hw (x₂.comap (natBank (k := 107) (n := 124) (by norm_num)))
    (A := rm g * Xs[i]) (B := rm g⁻¹) (f := F₁) (β := conjBits d β) (ℓ := conjBits d β)
    (by show x₂.regs mmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mmFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs mmDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs mmPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact hP₁'.2.1)
    (by show VecAt w x₂.mem (x₂.regs mmPb) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hB₁)
    hP₁b hP₁d (fun a b => (hgib a b).trans (le_conjBits d β))
    (fun a b => (CosetOps.ratDigits_le_ratBits hw _).trans ((hgib a b).trans (le_conjBits d β)))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mmRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mmFrontier = F' := ⟨_, rfl⟩
  have hP₂' : VecAbove w y₂.mem F₁ (flatEquiv d (rm g * Xs[i] * rm g⁻¹)) F₁ F₂ := hF₂ ▸ hP₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoMatMulW.alloc d (conjBits d β) (conjBits d β) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 124, 107 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 124, 107 ≤ q.val → q ≠ t → q ≠ frontier → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ => by
      have n₁ : q ≠ mmPa := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ mmPb := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ mmDd := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ mmBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ mmHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q ≠ mmFrontier := RatVec.fin_ne_of_lt hq (by decide)
      rw [g₂ q hq]; subst hx₂; wram_simp
  have K : ∀ q : Fin 124, 107 ≤ q.val → q ≠ t → q ≠ frontier → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by rw [k₂ q hq h₁ h₂, k₁ q hq h₁]
  have y₂out : y₂.regs out = F₀ + 2 + i := by
    rw [K out (by decide) (by decide) (by decide), g_out]
  have y₂one : y₂.regs one = 1 := by rw [K one (by decide) (by decide) (by decide), g_one]
  have y₂ii : y₂.regs ii = i := by rw [K ii (by decide) (by decide) (by decide), hi]
  have hfo : Fits w (F₀ + 2 + i + 1) := hfit.of_le (by omega)
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', hF₂, y₂out, y₂one, y₂ii]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k hk hki => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [K px (by decide) (by decide) (by decide), g_px, hpX]
  · wram_simp; rw [K pg (by decide) (by decide) (by decide), g_pg]
  · wram_simp; rw [K pgi (by decide) (by decide) (by decide), g_pgi]
  · wram_simp; rw [K dd (by decide) (by decide) (by decide), g_dd]
  · wram_simp; rw [K beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [K half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [K res (by decide) (by decide) (by decide), g_res]
  · wram_simp; rw [K fa (by decide) (by decide) (by decide), g_fa]
  · wram_simp; rw [K fb (by decide) (by decide) (by decide), g_fb]
  · wram_simp; exact y₂one
  · wram_simp; rw [K two (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [K nx (by decide) (by decide) (by decide), g_nx]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₂ F₀ (by omega), hm₁ F₀ (by omega), hk0]
  · wram_simp; rw [hm₂ (F₀ + 1) (by omega), hm₁ (F₀ + 1) (by omega), hk1]
  · by_cases hki' : k = i
    · subst hki'
      wram_simp
      exact (hP₂'.anti (by omega)).update_of_lt (by omega)
    · have hk' : k < i := by omega
      have r₀ : y₂.mem (F₀ + 2 + k) = y.mem (F₀ + 2 + k) := by
        rw [hm₂ _ (by omega), hm₁ _ (by omega)]
      have hold := ((((hent k hk hk').mono_mem fun a ha => hm₁ a ha).mono hlo₁').mono_mem
        fun a ha => hm₂ a ha).mono hlo₂'
      have hne : F₀ + 2 + k ≠ F₀ + 2 + i := by omega
      wram_simp [r₀, hne]
      exact hold.update_of_lt (by omega)
  · wram_simp
    rw [hm₂ a (by omega), hm₁ a (by omega), hmem a ha]

set_option maxHeartbeats 4000000 in
/-- **Conjugation of a list of matrices on the word RAM** (refines `conjAct`). For `w ≥ 2`, the
tables of `g ∈ GL_d(ℤ)` and of `g⁻¹` at `pg` and `pgi` (`IntMatTableAt`) and a list `Xs` of
`d × d` matrices at `px` (`MatListAt`, flattened), below the frontier `f`, `d` in `dd`, the radix in
`beta`, `w / 2` in `half`, the entries of `Xs`, `rm g` and `rm g⁻¹` of at most `β` bits and `ℓ`
digits, and `f + alloc d |Xs| β ℓ` fitting a word, the program writes the list `conjAct g Xs`
(`MatListAt`; every conjugate above its call frontier) at the address in `res`, within
`time d |Xs| β ℓ` instructions. Memory below `f` and the input registers are unchanged. The
conjugates have entries of at most `conjBits d (conjBits d β)` bits (`ratBits_conj_le`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 124) {d : ℕ} {g : GL (Fin d) ℤ} {Xs : List (Mat d)}
    {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hgi : IntMatTableAt w x.mem (x.regs pgi) g⁻¹.1 f)
    (hXs : IsoMat.MatListAt w x.mem (x.regs px) Xs f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hgb : ∀ i j, ratBits (rm g i j) ≤ β) (hgd : ∀ i j, ratDigits w (rm g i j) ≤ ℓ)
    (hgib : ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    (hfit : Fits w (f + alloc d Xs.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time d Xs.length β ℓ) ∧ f ≤ y.regs res ∧
      IsoMat.MatListAt w y.mem (y.regs res) (conjAct g Xs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d Xs.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pg = x.regs pg ∧ y.regs pgi = x.regs pgi ∧ y.regs px = x.regs px ∧
      y.regs dd = d := by
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpX] at hXs ⊢
  have hX₁ := matListAt_length hXs
  have hal : alloc d Xs.length β ℓ =
      2 * IntFlatW.alloc d + Xs.length + 2 + Xs.length * bodyAlloc d β ℓ := rfl
  have hIA : IntFlatW.alloc d = 3 * (d * d) + 3 := rfl
  have hT : time d Xs.length β ℓ = 2 * IntFlatW.time d + Xs.length * (bodyTime d β ℓ + 2) + 30 :=
    rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  -- the flattened `rm g`
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntFlatW.exec hw (x₁.comap (natBank (k := 14) (n := 124) (by norm_num)))
    (M := g.1) (f := f)
    (by show x₁.regs ifFrontier = f; subst hx₁; wram_simp [hf])
    (by show IntMatTableAt w x₁.mem (x₁.regs ifPu) _ f; rw [em₁]; subst hx₁; wram_simp
        exact hg)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hA₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs ifRes = f := hres₁
  have hfr₁' : y₁.regs ifFrontier = f + IntFlatW.alloc d := hfr₁
  have hA₁' : VecAt w y₁.mem f (flatEquiv d (rm g)) (f + IntFlatW.alloc d) := hfr₁ ▸ hA₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 124, 107 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 124, 107 ≤ q.val → q ≠ one → q ≠ two → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      have n₁ : q ≠ ifPu := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ ifFrontier := RatVec.fin_ne_of_lt hq (by decide)
      rw [g₁ q hq]; subst hx₁; wram_simp
  have y₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp
  have y₁two : y₁.regs two = 2 := by rw [g₁ two (by decide)]; subst hx₁; wram_simp
  have y₁pgi : y₁.regs pgi = x.regs pgi := k₁ pgi (by decide) (by decide) (by decide)
  -- the flattened `rm g⁻¹`
  wram_exec [hres₁', hfr₁', y₁pgi]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntFlatW.exec hw (x₂.comap (natBank (k := 14) (n := 124) (by norm_num)))
    (M := g⁻¹.1) (f := f + IntFlatW.alloc d)
    (by show x₂.regs ifFrontier = _; subst hx₂; wram_simp)
    (by show IntMatTableAt w x₂.mem (x₂.regs ifPu) _ _; rw [em₂]; subst hx₂; wram_simp
        exact (hgi.mono_mem hm₁).mono (by omega))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hB₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs ifRes = f + IntFlatW.alloc d := hres₂
  have hfr₂' : y₂.regs ifFrontier = f + IntFlatW.alloc d + IntFlatW.alloc d := hfr₂
  have hB₂' : VecAt w y₂.mem (f + IntFlatW.alloc d) (flatEquiv d (rm g⁻¹))
      (f + IntFlatW.alloc d + IntFlatW.alloc d) := hfr₂ ▸ hB₂
  have hm₂ : ∀ a < f + IntFlatW.alloc d, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have hA₂ : VecAt w y₂.mem f (flatEquiv d (rm g)) (f + IntFlatW.alloc d + IntFlatW.alloc d) :=
    RatVec.vecAt_mono (hA₁'.mono_mem hm₂) (by omega)
  have g₂ : ∀ q : Fin 124, 107 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 124, 107 ≤ q.val → q ≠ fa → q ≠ frontier → q ≠ one → q ≠ two →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    have n₁ : q ≠ ifPu := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ ifFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [g₂ q hq]; subst hx₂; wram_simp
    exact k₁ q hq h₃ h₄
  have y₂one : y₂.regs one = 1 := by rw [g₂ one (by decide)]; subst hx₂; wram_simp [y₁one]
  have y₂two : y₂.regs two = 2 := by rw [g₂ two (by decide)]; subst hx₂; wram_simp [y₁two]
  have y₂px : y₂.regs px = pX := by
    rw [k₂ px (by decide) (by decide) (by decide) (by decide) (by decide), hpX]
  have y₂dd : y₂.regs dd = d := by
    rw [k₂ dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  have y₂fa : y₂.regs fa = f := by rw [g₂ fa (by decide)]; subst hx₂; wram_simp [hres₁']
  have hmall : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁ a ha]
  have hrdX : y₂.mem pX = Xs.length := by rw [hmall _ (by omega), hX₁.1]
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hF0f : Fits w (f + IntFlatW.alloc d + IntFlatW.alloc d + (Xs.length + 2)) :=
    hfit.of_le (by omega)
  have hn2 : Fits w (Xs.length + 2) := hfit.of_le (by omega)
  have hF01 : Fits w (f + IntFlatW.alloc d + IntFlatW.alloc d + 1) := hfit.of_le (by omega)
  have hF02 : Fits w (f + IntFlatW.alloc d + IntFlatW.alloc d + 2) := hfit.of_le (by omega)
  -- the header and the loop
  wram_exec [hres₂', hfr₂', y₂px, hrdX, y₂dd, y₂one, y₂two]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have em₀ : ∀ a < f + IntFlatW.alloc d + IntFlatW.alloc d, x₀.mem a = y₂.mem a := by
    intro a ha
    have e₁ : a ≠ f + IntFlatW.alloc d + IntFlatW.alloc d := by omega
    have e₂ : a ≠ f + IntFlatW.alloc d + IntFlatW.alloc d + 1 := by omega
    subst hx₀; wram_simp [e₁, e₂]
  have hI₀ : LInv w x g Xs y₂.mem f (f + IntFlatW.alloc d + IntFlatW.alloc d)
      (bodyAlloc d β ℓ) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold LInv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun k hk hk0 => absurd hk0 (Nat.not_lt_zero _), em₀⟩
    · subst hx₀; wram_simp
      rw [k₂ px (by decide) (by decide) (by decide) (by decide) (by decide)]
    · subst hx₀; wram_simp
      rw [k₂ pg (by decide) (by decide) (by decide) (by decide) (by decide)]
    · subst hx₀; wram_simp
      rw [k₂ pgi (by decide) (by decide) (by decide) (by decide) (by decide)]
    · subst hx₀; wram_simp [y₂dd]
    · subst hx₀; wram_simp
      rw [k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    · subst hx₀; wram_simp
      rw [k₂ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
    · subst hx₀; wram_simp [hfr₂']
    · subst hx₀; wram_simp [y₂fa]
    · subst hx₀; wram_simp [hres₂']
    · subst hx₀; wram_simp [y₂one]
    · subst hx₀; wram_simp [y₂two]
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp [hfr₂']
    · subst hx₀; wram_simp [hfr₂']; omega
    · subst hx₀; wram_simp [hfr₂']; omega
    · subst hx₀; wram_simp [hfr₂']
    · subst hx₀; wram_simp [hfr₂']
  obtain ⟨y, hy, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := nx)
    (N := Xs.length) (body := body) (T := bodyTime d β ℓ)
    (LInv w x g Xs y₂.mem f (f + IntFlatW.alloc d + IntFlatW.alloc d) (bodyAlloc d β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun y hy hlt => body_step hw x (by ring) (by rw [hpX]; exact hXs.mono_mem hmall) hA₂ hB₂'
      hXb hXd hgb hgd hgib (hfit.of_le (by omega)) y hy hlt)
    (by rw [hx₀i]; exact Nat.zero_le _) hI₀
  rw [hx₀i, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨g_px, g_pg, g_pgi, g_dd, g_beta, g_half, g_res, -, -, -, -, -, -, hF0, hF, hk0, hk1,
    hent, hmem⟩ := hPy
  refine ⟨by omega, by rw [g_res]; omega, ?_, by omega, by omega, fun a ha => ?_, g_beta, g_half,
    g_pg, g_pgi, by rw [g_px, hpX], g_dd⟩
  · rw [g_res]
    refine ⟨by rw [length_conjAct_map]; omega, by rw [hk0, length_conjAct_map], hk1, fun k => ?_⟩
    have hk : (k : ℕ) < Xs.length := lt_of_lt_of_eq k.2 (length_conjAct_map g Xs)
    rw [conjAct_map_get]
    exact (hent k hk hk).2.1
  · rw [hmem a (by omega), hmall a ha]

/-- **Conjugation of a list of matrices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 124 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {g : GL (Fin d) ℤ} {Xs : List (Mat d)} {f β ℓ : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hdd : x.regs (gr dd) = d)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hgi : IntMatTableAt w x.mem (x.regs (gr pgi)) g⁻¹.1 f)
    (hXs : IsoMat.MatListAt w x.mem (x.regs (gr px)) Xs f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hgb : ∀ i j, ratBits (rm g i j) ≤ β) (hgd : ∀ i j, ratDigits w (rm g i j) ≤ ℓ)
    (hgib : ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    (hfit : Fits w (f + alloc d Xs.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time d Xs.length β ℓ) ∧ f ≤ y.regs (gr res) ∧
      IsoMat.MatListAt w y.mem (y.regs (gr res)) (conjAct g Xs) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc d Xs.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr pgi) = x.regs (gr pgi) ∧
      y.regs (gr px) = x.regs (gr px) ∧ y.regs (gr dd) = d ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec hw (x.comap gr) hbeta hhalf hf hdd hg hgi hXs hXb hXd hgb hgd hgib hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end ConjActW

/-! ### Sets of symbols (`finsetAct`) -/

/-- A set `s ⊆ Fin M` of symbols at `p`: the cell `p` holds `M`, and the cell `p + 1 + i` the flag
`1` if `i ∈ s` and `0` otherwise, all below `f`. -/
def FinsetAt (m : ℕ → ℕ) (p : ℕ) {M : ℕ} (s : Finset (Fin M)) (f : ℕ) : Prop :=
  p + M < f ∧ m p = M ∧ ∀ i : Fin M, m (p + 1 + i) = if i ∈ s then 1 else 0

/-- **Frame.** A set of symbols below `f` stays valid when memory below `f` is unchanged. -/
theorem FinsetAt.mono_mem {m m' : ℕ → ℕ} {p M f : ℕ} {s : Finset (Fin M)}
    (h : FinsetAt m p s f) (hm : ∀ a < f, m' a = m a) : FinsetAt m' p s f := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, by rw [hm p (by omega), h₂], fun i => ?_⟩
  rw [hm _ (by have := i.2; omega), h₃ i]

/-- Raising the bound keeps a set of symbols valid. -/
theorem FinsetAt.mono {m : ℕ → ℕ} {p M f f' : ℕ} {s : Finset (Fin M)} (h : FinsetAt m p s f)
    (hf : f ≤ f') : FinsetAt m p s f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- **The representation determines the set.** -/
theorem FinsetAt.unique {m : ℕ → ℕ} {p M f f' : ℕ} {s s' : Finset (Fin M)}
    (h : FinsetAt m p s f) (h' : FinsetAt m p s' f') : s = s' := by
  ext i
  have e := (h.2.2 i).symm.trans (h'.2.2 i)
  by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp_all

/-- Membership in the image under a permutation. -/
theorem mem_image_perm_iff {M : ℕ} (σ : Equiv.Perm (Fin M)) (s : Finset (Fin M)) (j : Fin M) :
    j ∈ s.image σ ↔ σ.symm j ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨σ.symm j, h, by simp⟩

namespace FinsetActW

/-- The permutation `σ` (`PermAt`; preserved). -/
abbrev pg : Fin 12 := 0
/-- The set `s` (`FinsetAt`; preserved). -/
abbrev ps : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of `s.image σ`, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- The number `M` of symbols. -/
abbrev n : Fin 12 := 5
/-- The symbol index. -/
abbrev i : Fin 12 := 6
/-- `ps + 1`. -/
abbrev sa : Fin 12 := 7
/-- `pg + 1`. -/
abbrev ga : Fin 12 := 8
/-- `res + 1`. -/
abbrev dst : Fin 12 := 9
/-- Scratch. -/
abbrev t : Fin 12 := 10
/-- Scratch. -/
abbrev u : Fin 12 := 11

/-- Symbol `i`: the flag of `i` written at the place of `σ i`. -/
def body : Code .standard 12 := ram[
  t ← sa + i; t ← *t; u ← ga + i; u ← *u; u ← dst + u; *u ← t; i ← i + one ]

/-- **The image `s.image σ`** (`finsetAct sym g s` for `σ = sym g`): the length cell at the
frontier, then the flag of every symbol `i` at the place `σ i`. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; n ← *ps; *res ← n; dst ← res + one; t ← dst + n; frontier ← t;
  sa ← ps + one; ga ← pg + one; i ← #0;
  while i < n do [ ⟪body⟫ ] ]

/-- The instruction bound for `M` symbols. -/
def time (M : ℕ) : ℕ := 9 * M + 12

/-- The cells allocated. -/
def alloc (M : ℕ) : ℕ := M + 1

/-- The invariant after `i₀` symbols. -/
def Inv (x : Data 12) {M : ℕ} (σ : Equiv.Perm (Fin M)) (s : Finset (Fin M)) (pG pS f : ℕ)
    (i₀ : ℕ) (y : Data 12) : Prop :=
  y.regs pg = pG ∧ y.regs ps = pS ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs n = M ∧
    y.regs sa = pS + 1 ∧ y.regs ga = pG + 1 ∧ y.regs dst = f + 1 ∧
    y.regs frontier = f + 1 + M ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = M ∧
    ∀ k : Fin M, (k : ℕ) < i₀ → y.mem (f + 1 + σ k) = if k ∈ s then 1 else 0

/-- **One symbol.** -/
theorem body_step {w : ℕ} {x : Data 12} {M : ℕ} {σ : Equiv.Perm (Fin M)} {s : Finset (Fin M)}
    {pG pS f : ℕ} (hσ : PermAt w x.mem pG σ f) (hs : FinsetAt x.mem pS s f)
    (hfit : Fits w (f + alloc M)) (y : Data 12) (hy : Inv x σ s pG pS f (y.regs i) y)
    (hlt : y.regs i < M) :
    ∃ z, ExecWithin w body y z 7 ∧ Inv x σ s pG pS f (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hpg, hps, hres, hone, hn, hsa, hga, hdst, hfr, hmem, hm0, hcells⟩ := hy
  have hσf := hσ.1
  have hsf := hs.1
  have hal : alloc M = M + 1 := rfl
  have hrs : y.mem (pS + 1 + i₀) = if (⟨i₀, hlt⟩ : Fin M) ∈ s then 1 else 0 := by
    rw [hmem _ (by omega)]; exact hs.2.2 ⟨i₀, hlt⟩
  have hrg : y.mem (pG + 1 + i₀) = (σ ⟨i₀, hlt⟩ : ℕ) := by
    rw [hmem _ (by omega)]; exact hσ.2.2 ⟨i₀, hlt⟩
  have hσlt := (σ ⟨i₀, hlt⟩).2
  have hf1 : Fits w (pS + 1 + i₀) := hfit.of_le (by omega)
  have hf2 : Fits w (pG + 1 + i₀) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + (σ ⟨i₀, hlt⟩ : ℕ)) := hfit.of_le (by omega)
  have hf4 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hsa, hi, hrs, hga, hrg, hdst, hone]
  refine ⟨⟨by wram_simp [hpg], by wram_simp [hps], by wram_simp [hres], by wram_simp [hone],
    by wram_simp [hn], by wram_simp [hsa], by wram_simp [hga], by wram_simp [hdst],
    by wram_simp [hfr], fun c hc => ?_, ?_, fun k hk => ?_⟩, by wram_simp⟩
  · have hne : c ≠ f + 1 + (σ ⟨i₀, hlt⟩ : ℕ) := by omega
    wram_simp [hne]; exact hmem c hc
  · have hne : f ≠ f + 1 + (σ ⟨i₀, hlt⟩ : ℕ) := by omega
    wram_simp [hne]; exact hm0
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
    · have hne : f + 1 + (σ k : ℕ) ≠ f + 1 + (σ ⟨i₀, hlt⟩ : ℕ) := by
        intro e
        have e' : σ k = σ ⟨i₀, hlt⟩ := Fin.ext (by omega)
        have := σ.injective e'
        rw [Fin.ext_iff] at this
        simp at this
        omega
      wram_simp [hne]; exact hcells k hk'
    · have hk'' : k = ⟨i₀, hlt⟩ := Fin.ext hk'
      subst hk''
      wram_simp

/-- **The image of a set of symbols on the word RAM** (refines `s ↦ s.image σ`, hence
`finsetAct sym g s` for `σ = sym g`). For a permutation `σ` of `Fin M` at `pg` (`PermAt`) and a set
`s` at `ps` (`FinsetAt`), below the frontier `f`, with `f + alloc M` fitting a word, the program
writes `s.image σ` at `f` (`FinsetAt`), leaves `f` in `res` and sets the frontier to `f + alloc M`,
within `time M` instructions. Memory below `f`, `pg` and `ps` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {M : ℕ} {σ : Equiv.Perm (Fin M)} {s : Finset (Fin M)} {f : ℕ}
    (hf : x.regs frontier = f) (hσ : PermAt w x.mem (x.regs pg) σ f)
    (hs : FinsetAt x.mem (x.regs ps) s f) (hfit : Fits w (f + alloc M)) :
    ∃ y, ExecWithin w program x y (time M) ∧ y.regs res = f ∧
      FinsetAt y.mem f (s.image σ) (y.regs frontier) ∧ y.regs frontier = f + alloc M ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pg = x.regs pg ∧ y.regs ps = x.regs ps := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  rw [hpG] at hσ ⊢
  rw [hpS] at hs ⊢
  have hal : alloc M = M + 1 := rfl
  have hσf := hσ.1
  have hsf := hs.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfM : Fits w (f + 1 + M) := hfit.of_le (by omega)
  have hpS1 : Fits w (pS + 1) := hfit.of_le (by omega)
  have hpG1 : Fits w (pG + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpS, hs.2.1, hpG]
  refine WP.name fun y₁ hy₁ => ?_
  have hi₁ : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x σ s pG pS f (y₁.regs i) y₁ := by
    rw [hi₁]
    subst hy₁
    refine ⟨by wram_simp [hpG], by wram_simp [hpS], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun c hc => ?_, by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    have hne : c ≠ f := by omega
    wram_simp [hne]
  obtain ⟨y₂, hy₂, ⟨hpg₂, hps₂, hres₂, -, -, -, -, -, hfr₂, hmem₂, hm₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (Inv x σ s pG pS f)
      (fun y hy => hy.2.2.2.2.1) (body_step hσ hs hfit)
      (by rw [hi₁]; exact Nat.zero_le _) hI₁
  rw [hi₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂, hal]; omega,
    hmem₂, hpg₂, hps₂⟩
  rw [hfr₂]
  refine ⟨by omega, hm₂, fun j => ?_⟩
  have hj := hcells₂ (σ.symm j) (σ.symm j).2
  rw [Equiv.apply_symm_apply] at hj
  rw [hj]
  by_cases hm : σ.symm j ∈ s
  · rw [ite_eq_left hm, ite_eq_left ((mem_image_perm_iff σ s j).2 hm)]
  · rw [ite_eq_right hm, ite_eq_right (fun h => hm ((mem_image_perm_iff σ s j).1 h))]

/-- **The image of a set of symbols on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {M : ℕ}
    {σ : Equiv.Perm (Fin M)} {s : Finset (Fin M)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hσ : PermAt w x.mem (x.regs (g pg)) σ f) (hs : FinsetAt x.mem (x.regs (g ps)) s f)
    (hfit : Fits w (f + alloc M)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M) ∧ y.regs (g res) = f ∧
      FinsetAt y.mem f (s.image σ) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc M ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g ps) = x.regs (g ps) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hσ hs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end FinsetActW

/-- **`finsetAct` is the image under the permutation of the generator** (by definition). -/
theorem finsetAct_eq_image {d M : ℕ} (sym : GL (Fin d) ℤ → Equiv.Perm (Fin M))
    (g : GL (Fin d) ℤ) (s : Finset (Fin M)) : finsetAct sym g s = s.image (sym g) :=
  rfl

namespace FinsetEqW

/-- The first set (`FinsetAt`; preserved). -/
abbrev pa : Fin 11 := 0
/-- The second set (`FinsetAt`; preserved). -/
abbrev pb : Fin 11 := 1
/-- The result: `1` if the sets are equal, `0` otherwise. -/
abbrev flag : Fin 11 := 2
/-- Constant one. -/
abbrev one : Fin 11 := 3
/-- Constant zero. -/
abbrev zero : Fin 11 := 4
/-- The number of symbols. -/
abbrev n : Fin 11 := 5
/-- The symbol index. -/
abbrev i : Fin 11 := 6
/-- `pa + 1`. -/
abbrev sa : Fin 11 := 7
/-- `pb + 1`. -/
abbrev sb : Fin 11 := 8
/-- Scratch. -/
abbrev t : Fin 11 := 9
/-- Scratch. -/
abbrev u : Fin 11 := 10

/-- Symbol `i`: compare the two flags. -/
def body : Code .standard 11 := ram[
  t ← sa + i; t ← *t; u ← sb + i; u ← *u;
  if t = u then [ t ← t ] else [ flag ← zero ];
  i ← i + one ]

/-- **Equality of two sets of symbols**, flag by flag. -/
def program : Code .standard 11 := ram[
  one ← #1; zero ← #0; flag ← #1; n ← *pa; sa ← pa + one; sb ← pb + one; i ← #0;
  while i < n do [ ⟪body⟫ ] ]

/-- The instruction bound for `M` symbols. -/
def time (M : ℕ) : ℕ := 12 * M + 10

/-- The invariant after `i₀` symbols. -/
def Inv {M : ℕ} (a b : Finset (Fin M)) (pA pB : ℕ) (m₀ : ℕ → ℕ) (i₀ : ℕ) (y : Data 11) :
    Prop :=
  y.regs pa = pA ∧ y.regs pb = pB ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs n = M ∧
    y.regs sa = pA + 1 ∧ y.regs sb = pB + 1 ∧ y.mem = m₀ ∧
    y.regs flag = if (∀ k : Fin M, (k : ℕ) < i₀ → (k ∈ a ↔ k ∈ b)) then 1 else 0

/-- **One symbol.** -/
theorem body_step {w : ℕ} {M : ℕ} {a b : Finset (Fin M)} {pA pB f : ℕ} {m₀ : ℕ → ℕ}
    (ha : FinsetAt m₀ pA a f) (hb : FinsetAt m₀ pB b f) (hfit : Fits w f) (y : Data 11)
    (hy : Inv a b pA pB m₀ (y.regs i) y) (hlt : y.regs i < M) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv a b pA pB m₀ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hpa, hpb, hone, hzero, hn, hsa, hsb, hm, hflag⟩ := hy
  have haf := ha.1
  have hbf := hb.1
  have hf1 : Fits w (pA + 1 + i₀) := hfit.of_le (by omega)
  have hf2 : Fits w (pB + 1 + i₀) := hfit.of_le (by omega)
  have hf3 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  have hra : y.mem (pA + 1 + i₀) = if (⟨i₀, hlt⟩ : Fin M) ∈ a then 1 else 0 := by
    rw [hm]; exact ha.2.2 ⟨i₀, hlt⟩
  have hrb : y.mem (pB + 1 + i₀) = if (⟨i₀, hlt⟩ : Fin M) ∈ b then 1 else 0 := by
    rw [hm]; exact hb.2.2 ⟨i₀, hlt⟩
  have hsucc : (∀ k : Fin M, (k : ℕ) < i₀ + 1 → (k ∈ a ↔ k ∈ b)) ↔
      (∀ k : Fin M, (k : ℕ) < i₀ → (k ∈ a ↔ k ∈ b)) ∧
        ((⟨i₀, hlt⟩ : Fin M) ∈ a ↔ (⟨i₀, hlt⟩ : Fin M) ∈ b) := by
    constructor
    · intro h
      exact ⟨fun k hk => h k (by omega), h _ (by simp)⟩
    · rintro ⟨h, h'⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
      · exact h k hk'
      · have : k = ⟨i₀, hlt⟩ := Fin.ext hk'
        rw [this]; exact h'
  unfold body
  by_cases he : ((⟨i₀, hlt⟩ : Fin M) ∈ a ↔ (⟨i₀, hlt⟩ : Fin M) ∈ b)
  · have hval : (if (⟨i₀, hlt⟩ : Fin M) ∈ a then 1 else 0) =
        (if (⟨i₀, hlt⟩ : Fin M) ∈ b then 1 else 0) := by
      by_cases h₁ : (⟨i₀, hlt⟩ : Fin M) ∈ a
      · rw [ite_eq_left h₁, ite_eq_left (he.1 h₁)]
      · rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ (he.2 h))]
    wram_exec [hsa, hi, hra, hsb, hrb, hval, hone]
    refine ⟨⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hone], by wram_simp [hzero],
      by wram_simp [hn], by wram_simp [hsa], by wram_simp [hsb], by wram_simp [hm], ?_⟩,
      by wram_simp⟩
    wram_simp
    rw [hflag]
    by_cases hall : ∀ k : Fin M, (k : ℕ) < i₀ → (k ∈ a ↔ k ∈ b)
    · rw [ite_eq_left hall, ite_eq_left (hsucc.2 ⟨hall, he⟩)]
    · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hsucc.1 h).1)]
  · have hval : (if (⟨i₀, hlt⟩ : Fin M) ∈ a then 1 else 0) ≠
        (if (⟨i₀, hlt⟩ : Fin M) ∈ b then 1 else 0) := by
      by_cases h₁ : (⟨i₀, hlt⟩ : Fin M) ∈ a
      · have h₂ : (⟨i₀, hlt⟩ : Fin M) ∉ b := fun h => he ⟨fun _ => h, fun _ => h₁⟩
        rw [ite_eq_left h₁, ite_eq_right h₂]; omega
      · have h₂ : (⟨i₀, hlt⟩ : Fin M) ∈ b := by
          by_contra h₂; exact he ⟨fun h => absurd h h₁, fun h => absurd h h₂⟩
        rw [ite_eq_right h₁, ite_eq_left h₂]; omega
    wram_exec [hsa, hi, hra, hsb, hrb, hval, hone, hzero]
    refine ⟨⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hone], by wram_simp [hzero],
      by wram_simp [hn], by wram_simp [hsa], by wram_simp [hsb], by wram_simp [hm], ?_⟩,
      by wram_simp⟩
    wram_simp
    rw [ite_eq_right (fun h => he (hsucc.1 h).2)]

/-- **Equality of sets of symbols on the word RAM** (the test `decide (a = b)` of
`stabF … (finsetAct sym) …`). For sets `a`, `b` of symbols of `Fin M` at `pa`, `pb` (`FinsetAt`)
below `f`, with `f` fitting a word, the program leaves in `flag` the value `1` if `a = b` and `0`
otherwise, within `time M` instructions, writing no memory. -/
theorem exec {w : ℕ} (x : Data 11) {M : ℕ} {a b : Finset (Fin M)} {f : ℕ}
    (ha : FinsetAt x.mem (x.regs pa) a f) (hb : FinsetAt x.mem (x.regs pb) b f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time M) ∧ y.regs flag = (if a = b then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at ha ⊢
  rw [hpB] at hb ⊢
  have haf := ha.1
  have hbf := hb.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hpA1 : Fits w (pA + 1) := hfit.of_le (by omega)
  have hpB1 : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, ha.2.1, hpB]
  refine WP.name fun y₁ hy₁ => ?_
  have hi₁ : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv a b pA pB x.mem (y₁.regs i) y₁ := by
    rw [hi₁]
    subst hy₁
    refine ⟨by wram_simp [hpA], by wram_simp [hpB], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hpA], by wram_simp [hpB], by wram_simp, ?_⟩
    rw [ite_eq_left (fun k hk => absurd hk (Nat.not_lt_zero _))]
    wram_simp
  obtain ⟨y₂, hy₂, ⟨hpa₂, hpb₂, -, -, -, -, -, hm₂, hflag₂⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (Inv a b pA pB x.mem)
      (fun y hy => hy.2.2.2.2.1) (body_step ha hb hfit)
      (by rw [hi₁]; exact Nat.zero_le _) hI₁
  rw [hi₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, ?_, hm₂, hpa₂, hpb₂⟩
  rw [hflag₂]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left (fun k _ => by rw [hab])]
  · rw [ite_eq_right hab, ite_eq_right (fun h => hab (Finset.ext fun k => h k k.2))]

/-- **Equality of sets of symbols on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 11 → Fin r) (hg : g.Injective) (x : Data r) {M : ℕ}
    {a b : Finset (Fin M)} {f : ℕ} (ha : FinsetAt x.mem (x.regs (g pa)) a f)
    (hb : FinsetAt x.mem (x.regs (g pb)) b f) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time M) ∧
      y.regs (g flag) = (if a = b then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) ha hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end FinsetEqW

end SingleExponentialLIP.WordRAM.HalvingToolsW
