import ShortestVectorLIP.WordRAM.IQS.Data

/-!
# [IQS18] on the word RAM, IV: matrices and families by pointer selection

Many matrices of the [IQS18]-based shrunk-subspace oracle (`Algorithm.iqsShrunkRun`) are built without arithmetic:
every entry is an entry of a stored matrix or `0`. Examples are the masked families `iqsMask aR aC B`, the windows
`fun i => (B i).submatrix I J`, the matrix `blowupCoeffMatrix B D` of the members `Bᵢ ⊗ E_{jk}` of a blow-up family, and
the path pencil `pathPencil (blowup B d) cs d'`. This module gives one program for all of them, generic in a *selector*
code that finds the pointer of each entry, as `RatAdd.core` is generic in its integer operation. It proves no numbered
lemma of the paper.

## Programs (40 registers)

* `SelMatW.core sel`: the `K × L` matrix `val` (`MatAt`) at the frontier `F`, for `K`, `L` in `nr`, `nc`: the header
  `K, L`, then one counted loop over the entries `e < K L` with `i = e / L` and `j = e % L` in `ii` and `jj`; the
  selector `sel` leaves in `ptr` the address of a rational with value `val i j` (`SelSpec`), which is stored in the
  entry pointer cell `F + 2 + e`. The selector only loads: it writes no memory, and only `ptr` and the scratch
  registers `32, …, 39`.
* `SelMatW.famCore sel`: the family `val : Fin p → Matrix (Fin K) (Fin L) ℚ` (`RatFamAt`), for `p` in `np`: the
  matrices `val g` one after the other with stride `K L + 2` (`core sel`, with `g` in `gi` for the selector), then the
  family header `p, K, L` and the `p` pointers at the end, so that nothing below a finished matrix is written again.

The registers `23, …, 31` are free for the inputs of the selectors; they are never written by the programs.

## Costs

For a selector within `T` instructions: `coreTime K L T = K L (T + 7) + 10` and
`famTime p K L T = p (coreTime K L T + 9) + 20` instructions; `K L + 2` cells for `core`, and
`famAlloc p K L = (p + 1)(K L + 2) + p + 3` cells for `famCore` (an upper bound; the frontier advances by
`p (K L + 2) + p + 3`).

## Main results

* `SelMatW.core_exec`, `SelMatW.famCore_exec`: the two programs, for any selector satisfying its contract.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM

namespace SelMatW

/-- The frontier. -/
abbrev frontier : Fin 40 := 0
/-- Output: the matrix (`core`) or the family (`famCore`). -/
abbrev res : Fin 40 := 1
/-- Constant one. -/
abbrev one : Fin 40 := 2
/-- Constant two. -/
abbrev two : Fin 40 := 3
/-- Input: the number `K` of rows (preserved). -/
abbrev nr : Fin 40 := 4
/-- Input: the number `L` of columns (preserved). -/
abbrev nc : Fin 40 := 5
/-- `K L`. -/
abbrev rc : Fin 40 := 6
/-- The entry pointer cells. -/
abbrev mb : Fin 40 := 7
/-- The entry index `e`. -/
abbrev ix : Fin 40 := 8
/-- The row `e / L`, for the selector. -/
abbrev ii : Fin 40 := 9
/-- The column `e % L`, for the selector. -/
abbrev jj : Fin 40 := 10
/-- The entry pointer cell. -/
abbrev cell : Fin 40 := 11
/-- The selected pointer, from the selector. -/
abbrev ptr : Fin 40 := 12
/-- Scratch. -/
abbrev t : Fin 40 := 13
/-- Input of `famCore`: the number `p` of matrices (preserved). -/
abbrev np : Fin 40 := 15
/-- The matrix index `g`, for the selector. -/
abbrev gi : Fin 40 := 16
/-- The family. -/
abbrev fam : Fin 40 := 17
/-- The first matrix of the family. -/
abbrev base : Fin 40 := 18
/-- The stride `K L + 2`. -/
abbrev sz : Fin 40 := 19
/-- The family pointer cells. -/
abbrev fb : Fin 40 := 20
/-- The address of matrix `g`. -/
abbrev mg : Fin 40 := 21
/-- Scratch. -/
abbrev s : Fin 40 := 22

/-- The registers written by `core` (besides the scratch registers `32, …, 39` of the selector). -/
def coreRegs : List (Fin 40) := [res, t, rc, mb, frontier, ix, ii, jj, cell, ptr]

/-- **The contract of a selector** for the matrix `val`, from the data `x₀` at the start of `core` and an input memory
`M₀` below `f`: from every state whose `ii`, `jj` hold `i < K`, `j < L`, whose registers below `32` outside `coreRegs`
are those of `x₀` and whose memory below `f` is `M₀`, the selector runs within `T` instructions, writes no memory and
only `ptr` and the registers `32, …, 39`, and leaves in `ptr` the address of a rational with value `val i j`, stored
below `f` in `M₀`. -/
def SelSpec (w : ℕ) (sel : Code .standard 40) (x₀ : Data 40) (M₀ : ℕ → ℕ) (f K L T : ℕ)
    (val : Matrix (Fin K) (Fin L) ℚ) : Prop :=
  ∀ (y : Data 40) (i j : ℕ) (hi : i < K) (hj : j < L), y.regs ii = i → y.regs jj = j →
    (∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → y.regs q = x₀.regs q) → (∀ a < f, y.mem a = M₀ a) →
    ∃ z, ExecWithin w sel y z T ∧ z.mem = y.mem ∧ (∀ q : Fin 40, q.val < 32 → q ≠ ptr → z.regs q = y.regs q) ∧
      RatAt w M₀ (z.regs ptr) (val ⟨i, hi⟩ ⟨j, hj⟩) f

/-- One entry: its row and column for the selector, the selector, and the entry pointer cell. -/
def body (sel : Code .standard 40) : Code .standard 40 := ram[
  ii ← ix / nc; jj ← ix % nc; ⟪sel⟫; cell ← mb + ix; *cell ← ptr; ix ← ix + one ]

/-- **The matrix selected by `sel`** at the frontier. -/
def core (sel : Code .standard 40) : Code .standard 40 := ram[
  res ← frontier; *res ← nr; t ← res + one; *t ← nc;
  rc ← nr * nc; mb ← res + two; frontier ← mb + rc;
  ix ← #0;
  while ix < rc do [ ⟪body sel⟫ ] ]

/-- The instruction bound of `core`, for a selector within `T` instructions. -/
def coreTime (K L T : ℕ) : ℕ := K * L * (T + 7) + 10

/-- `coreTime` is monotone. -/
theorem coreTime_mono {K K' L L' T T' : ℕ} (hK : K ≤ K') (hL : L ≤ L') (hT : T ≤ T') :
    coreTime K L T ≤ coreTime K' L' T' := by
  unfold coreTime
  have h1 : K * L ≤ K' * L' := Nat.mul_le_mul hK hL
  have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hT 7)
  omega

/-- The invariant of the loop over the entries after `e` rounds, from the data `x₁` at its start. -/
def CoreInv (w : ℕ) (x₁ : Data 40) (M₀ : ℕ → ℕ) (f F K L : ℕ) (val : Matrix (Fin K) (Fin L) ℚ) (e : ℕ)
    (y : Data 40) : Prop :=
  (∀ q : Fin 40, q.val < 32 → q ≠ ix → q ≠ ii → q ≠ jj → q ≠ cell → q ≠ ptr → y.regs q = x₁.regs q) ∧
    (∀ a < F + 2, y.mem a = x₁.mem a) ∧
    ∀ (i : Fin K) (j : Fin L), (i : ℕ) * L + j < e → RatAt w M₀ (y.mem (F + 2 + (i * L + j))) (val i j) f

/-- **One entry.** -/
theorem body_exec {w : ℕ} (sel : Code .standard 40) (x x₁ : Data 40) {M₀ : ℕ → ℕ} {f F K L T : ℕ}
    {val : Matrix (Fin K) (Fin L) ℚ} (hsel : SelSpec w sel x M₀ f K L T val) (hfF : f ≤ F)
    (hx₁ : ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → x₁.regs q = x.regs q) (hM : ∀ a < F, x₁.mem a = x.mem a)
    (hM₀ : ∀ a < f, x.mem a = M₀ a) (hnc : x₁.regs nc = L) (hmb : x₁.regs mb = F + 2) (hone : x₁.regs one = 1)
    (hfit : Fits w (F + 2 + K * L)) (y : Data 40) (hy : CoreInv w x₁ M₀ f F K L val (y.regs ix) y)
    (hlt : y.regs ix < K * L) :
    ∃ z, ExecWithin w (body sel) y z (T + 5) ∧ CoreInv w x₁ M₀ f F K L val (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hi : e / L < K := (Nat.div_lt_iff_lt_mul hLpos).2 hlt
  have hj : e % L < L := Nat.mod_lt _ hLpos
  have r_nc : y.regs nc = L := by rw [hregs nc (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hnc]
  have r_mb : y.regs mb = F + 2 := by rw [hregs mb (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hmb]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hone]
  have hdiv : e / L ≤ e := Nat.div_le_self e L
  have hmod : e % L ≤ e := Nat.mod_le e L
  have hf₁ : Fits w (e / L) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % L) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + 2 + e) := hfit.of_le (by omega)
  have hf₄ : Fits w (e + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [he, r_nc]
  refine WP.name fun y₁ hy₁ => ?_
  have g₁ : y₁.regs ii = e / L := by subst hy₁; wram_simp
  have g₂ : y₁.regs jj = e % L := by subst hy₁; wram_simp
  have g₃ : ∀ q : Fin 40, q ≠ ii → q ≠ jj → y₁.regs q = y.regs q := fun q h₁ h₂ => by subst hy₁; wram_simp
  have g₄ : y₁.mem = y.mem := by subst hy₁; rfl
  have hfr : ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → y₁.regs q = x.regs q := by
    intro q hq hc
    have hc' := hc
    simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
    obtain ⟨-, -, -, -, -, n₆, n₇, n₈, n₉, n₁₀⟩ := hc'
    rw [g₃ q n₇ n₈, hregs q hq n₆ n₇ n₈ n₉ n₁₀, hx₁ q hq hc]
  have hm₁ : ∀ a < f, y₁.mem a = M₀ a := fun a ha => by
    rw [g₄, hmem a (by omega), hM a (by omega), hM₀ a ha]
  wram_call (hsel y₁ (e / L) (e % L) hi hj g₁ g₂ hfr hm₁) with z ⟨hzm, hzr, hzp⟩
  have z_mb : z.regs mb = F + 2 := by rw [hzr mb (by decide) (by decide), g₃ mb (by decide) (by decide), r_mb]
  have z_ix : z.regs ix = e := by rw [hzr ix (by decide) (by decide), g₃ ix (by decide) (by decide), he]
  have z_one : z.regs one = 1 := by rw [hzr one (by decide) (by decide), g₃ one (by decide) (by decide), r_one]
  obtain ⟨P, hP⟩ : ∃ v, z.regs ptr = v := ⟨_, rfl⟩
  rw [hP] at hzp
  wram_exec [z_mb, z_ix, z_one, hP]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, fun a ha => ?_, fun i j hij => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hzr q hq h₅, g₃ q h₂ h₃, hregs q hq h₁ h₂ h₃ h₄ h₅]
  · wram_simp
    rw [hzm, g₄, hmem a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | hij'
    · have := hcells i j hij'
      wram_simp
      rw [hzm, g₄]
      exact this
    · wram_simp
      obtain ⟨hdm₁, hdm₂⟩ := rowMajor_div_mod_aux (i := (i : ℕ)) j.2
      have hi' : (⟨e / L, hi⟩ : Fin K) = i := Fin.ext (by show e / L = i; rw [← hij']; exact hdm₁)
      have hj' : (⟨e % L, hj⟩ : Fin L) = j := Fin.ext (by show e % L = j; rw [← hij']; exact hdm₂)
      rw [← hi', ← hj']
      exact hzp
where
  /-- `(i L + j) / L = i` and `(i L + j) % L = j` for `j < L`. -/
  rowMajor_div_mod_aux {i j L : ℕ} (hj : j < L) : (i * L + j) / L = i ∧ (i * L + j) % L = j :=
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < L), Nat.div_eq_of_lt hj, Nat.zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

/-- **The matrix selected by `sel` on the word RAM.** For `K`, `L` in `nr`, `nc`, the frontier `F`, an input memory
`M₀` below `f ≤ F` and a selector satisfying `SelSpec` for `val`, the program writes the matrix `val` (`MatAt`) at `F`
and leaves `F` in `res`, within `coreTime K L T` instructions; the frontier advances to `F + K L + 2`. Memory below
`F` and the registers below `32` outside `coreRegs` are unchanged. -/
theorem core_exec {w : ℕ} (sel : Code .standard 40) (x : Data 40) {M₀ : ℕ → ℕ} {f F K L T : ℕ}
    {val : Matrix (Fin K) (Fin L) ℚ} (hF : x.regs frontier = F) (hfF : f ≤ F) (hK : x.regs nr = K)
    (hL : x.regs nc = L) (hone : x.regs one = 1) (htwo : x.regs two = 2) (hM₀ : ∀ a < f, x.mem a = M₀ a)
    (hsel : SelSpec w sel x M₀ f K L T val) (hfit : Fits w (F + (K * L + 2))) :
    ∃ y, ExecWithin w (core sel) x y (coreTime K L T) ∧ y.regs res = F ∧
      MatAt w y.mem F val (y.regs frontier) ∧ y.regs frontier = F + (K * L + 2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → y.regs q = x.regs q := by
  obtain ⟨RC, hRC⟩ : ∃ v, K * L = v := ⟨_, rfl⟩
  rw [hRC] at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w RC := hfit.of_le (by omega)
  have hf₃ : Fits w (F + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 2 + RC) := hfit.of_le (by omega)
  unfold core
  wram_exec [hF, hK, hL, hone, htwo, hRC]
  refine WP.name fun x₁ hx₁ => ?_
  have g₁ : ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → x₁.regs q = x.regs q := by
    intro q _ hq
    simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, -, -, -, -⟩ := hq
    subst hx₁; wram_simp
  have g₂ : x₁.regs nc = L := by rw [g₁ nc (by decide) (by decide), hL]
  have g₃ : x₁.regs mb = F + 2 := by subst hx₁; wram_simp [hF]
  have g₄ : x₁.regs one = 1 := by rw [g₁ one (by decide) (by decide), hone]
  have g₅ : x₁.regs ix = 0 := by subst hx₁; wram_simp
  have g₆ : x₁.regs rc = RC := by subst hx₁; wram_simp [hK, hL, hRC]
  have g₇ : x₁.regs res = F := by subst hx₁; wram_simp [hF]
  have g₈ : x₁.regs frontier = F + 2 + RC := by subst hx₁; wram_simp [hF, hK, hL, hRC]
  have m₁ : x₁.mem F = K ∧ x₁.mem (F + 1) = L := by
    subst hx₁; constructor <;> wram_simp [hF, hK, hL]
  have m₂ : ∀ a < F, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  obtain ⟨y, hrun, ⟨hregs, hmem, hcells⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := rc) (N := RC)
    (T := T + 5) (body := body sel) (CoreInv w x₁ M₀ f F K L val)
    (fun y' hy' => by rw [hy'.1 rc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₆])
    (fun y' hy' hlt' => body_exec sel x x₁ hsel hfF g₁ m₂ hM₀ g₂ g₃ g₄
      (by rw [hRC]; exact hfit.of_le (by omega)) y' hy' (by rw [hRC]; exact hlt'))
    (by omega) ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun i j hij => by rw [g₅] at hij; omega⟩
  rw [g₅, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r_fr : y.regs frontier = F + 2 + RC := by
    rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₈]
  have hmy : ∀ a < F, y.mem a = x.mem a := fun a ha => by rw [hmem a (by omega), m₂ a ha]
  have hmy₀ : ∀ a < f, y.mem a = M₀ a := fun a ha => by rw [hmy a (by omega), hM₀ a ha]
  refine ⟨le_of_eq (by unfold coreTime; rw [hRC]), by
      rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₇], ?_,
    by rw [r_fr]; omega, hmy, fun q hq hc => ?_⟩
  · rw [r_fr]
    refine ⟨by omega, by rw [hmem F (by omega), m₁.1], by rw [hmem (F + 1) (by omega), m₁.2], fun i j => ?_⟩
    have he' : (i : ℕ) * L + j < RC := hRC ▸ idx_lt i.2 j.2
    exact ((hcells i j he').mono_mem hmy₀).mono (by omega)
  · have hc' := hc
    simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
    obtain ⟨-, -, -, -, -, n₆, n₇, n₈, n₉, n₁₀⟩ := hc'
    rw [hregs q hq n₆ n₇ n₈ n₉ n₁₀, g₁ q hq hc]

/-! #### Families -/

/-- The registers written by `famCore` (besides the scratch registers `32, …, 39` of the selector). -/
def famRegs : List (Fin 40) := [res, t, rc, mb, frontier, ix, ii, jj, cell, ptr, gi, fam, base, sz, fb, mg, s]

/-- One family pointer cell: matrix `g` at `mg`. -/
def ptrBody : Code .standard 40 := ram[ s ← fb + gi; *s ← mg; mg ← mg + sz; gi ← gi + one ]

/-- **The family selected by `sel`** at the frontier: the matrices one after the other (with `g` in `gi`), then the
family header and pointers. -/
def famCore (sel : Code .standard 40) : Code .standard 40 := ram[
  base ← frontier; sz ← nr * nc; sz ← sz + two; gi ← #0;
  while gi < np do [ ⟪core sel⟫; gi ← gi + one ];
  fam ← frontier; *fam ← np; t ← fam + one; *t ← nr; t ← t + one; *t ← nc;
  fb ← t + one; frontier ← fb + np;
  gi ← #0; mg ← base;
  while gi < np do [ ⟪ptrBody⟫ ];
  res ← fam ]

/-- The instruction bound of `famCore`, for a selector within `T` instructions. -/
def famTime (p K L T : ℕ) : ℕ := p * (coreTime K L T + 9) + 20

/-- The cells allocated by `famCore` (an upper bound; the frontier advances by `p (K L + 2) + p + 3`). -/
def famAlloc (p K L : ℕ) : ℕ := (p + 1) * (K * L + 2) + p + 3

/-- `famTime` is monotone. -/
theorem famTime_mono {p p' K K' L L' T T' : ℕ} (hp : p ≤ p') (hK : K ≤ K') (hL : L ≤ L') (hT : T ≤ T') :
    famTime p K L T ≤ famTime p' K' L' T' := by
  unfold famTime
  have h1 := coreTime_mono hK hL hT
  have h2 := Nat.mul_le_mul hp (Nat.add_le_add_right h1 9)
  omega

/-- `famAlloc` is monotone. -/
theorem famAlloc_mono {p p' K K' L L' : ℕ} (hp : p ≤ p') (hK : K ≤ K') (hL : L ≤ L') :
    famAlloc p K L ≤ famAlloc p' K' L' := by
  unfold famAlloc
  have h1 : K * L ≤ K' * L' := Nat.mul_le_mul hK hL
  have h2 := Nat.mul_le_mul (Nat.add_le_add_right hp 1) (Nat.add_le_add_right h1 2)
  omega

/-- **The contract of a selector for a family** `val`, from the data `x` at the start of `famCore`: for every matrix
`g`, the contract `SelSpec` for `val g` from every state with `g` in `gi` that agrees with `x` on the registers below
`32` outside `famRegs`. -/
def FamSelSpec (w : ℕ) (sel : Code .standard 40) (x : Data 40) (M₀ : ℕ → ℕ) (f p K L T : ℕ)
    (val : Fin p → Matrix (Fin K) (Fin L) ℚ) : Prop :=
  ∀ (g : Fin p) (x₀ : Data 40), x₀.regs gi = g → (∀ q : Fin 40, q.val < 32 → q ∉ famRegs → x₀.regs q = x.regs q) →
    SelSpec w sel x₀ M₀ f K L T (val g)

/-- The invariant of the loop over the matrices after `g` rounds, from the data `x₁` at its start. -/
def FamInv (w : ℕ) (x₁ : Data 40) (F p K L : ℕ) (val : Fin p → Matrix (Fin K) (Fin L) ℚ) (g : ℕ) (y : Data 40) :
    Prop :=
  (∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y.regs q = x₁.regs q) ∧ y.regs base = F ∧
    y.regs sz = K * L + 2 ∧ y.regs frontier = F + g * (K * L + 2) ∧ (∀ a < F, y.mem a = x₁.mem a) ∧
    ∀ g' : Fin p, (g' : ℕ) < g → MatAt w y.mem (F + g' * (K * L + 2)) (val g') (F + g * (K * L + 2))

/-- **One matrix of the family.** -/
theorem famBody_exec {w : ℕ} (sel : Code .standard 40) (x x₁ : Data 40) {M₀ : ℕ → ℕ} {f F p K L T : ℕ}
    {val : Fin p → Matrix (Fin K) (Fin L) ℚ} (hsel : FamSelSpec w sel x M₀ f p K L T val) (hfF : f ≤ F)
    (hx₁ : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → x₁.regs q = x.regs q) (hM : ∀ a < F, x₁.mem a = x.mem a)
    (hM₀ : ∀ a < f, x.mem a = M₀ a) (hK : x.regs nr = K) (hL : x.regs nc = L) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hfit : Fits w (F + p * (K * L + 2))) (y : Data 40)
    (hy : FamInv w x₁ F p K L val (y.regs gi) y) (hlt : y.regs gi < p) :
    ∃ z, ExecWithin w (ram[ ⟪core sel⟫; gi ← gi + one ]) y z (coreTime K L T + 1) ∧
      FamInv w x₁ F p K L val (y.regs gi + 1) z ∧ z.regs gi = y.regs gi + 1 := by
  obtain ⟨g, hg⟩ : ∃ g, y.regs gi = g := ⟨_, rfl⟩
  rw [hg] at hy hlt ⊢
  obtain ⟨hregs, hbase, hsz, hfr, hmem, hmats⟩ := hy
  obtain ⟨gS, hgS⟩ : ∃ v, g * (K * L + 2) = v := ⟨_, rfl⟩
  have hgS' : gS + (K * L + 2) ≤ p * (K * L + 2) := by
    rw [← hgS]
    have := Nat.mul_le_mul_right (K * L + 2) hlt
    rw [Nat.succ_mul] at this
    exact this
  rw [hgS] at hfr hmats
  have rg : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y.regs q = x.regs q := fun q hq hc => by
    rw [hregs q hq hc, hx₁ q hq hc]
  have r_nr : y.regs nr = K := by rw [rg nr (by decide) (by decide), hK]
  have r_nc : y.regs nc = L := by rw [rg nc (by decide) (by decide), hL]
  have r_one : y.regs one = 1 := by rw [rg one (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [rg two (by decide) (by decide), htwo]
  have hyM₀ : ∀ a < f, y.mem a = M₀ a := fun a ha => by rw [hmem a (by omega), hM a (by omega), hM₀ a ha]
  have hspec : SelSpec w sel y M₀ f K L T (val ⟨g, hlt⟩) :=
    hsel ⟨g, hlt⟩ y hg (fun q hq hc => rg q hq hc)
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (core_exec sel y hfr (by omega) r_nr r_nc r_one r_two hyM₀ hspec (hfit.of_le (by omega)))
    with y₁ ⟨-, k₂, k₃, k₄, k₅⟩
  have q₁ : y₁.regs gi = g := by rw [k₅ gi (by decide) (by decide), hg]
  have q₂ : y₁.regs one = 1 := by rw [k₅ one (by decide) (by decide), r_one]
  have hf₁ : Fits w (g + 1) := hfit.of_le (by
    have : g + 1 ≤ p := hlt
    have : p ≤ p * (K * L + 2) := Nat.le_mul_of_pos_right p (by omega)
    omega)
  wram_exec [q₁, q₂]
  have hstep : (g + 1) * (K * L + 2) = gS + (K * L + 2) := by rw [← hgS]; ring
  refine ⟨⟨fun q hq hc => ?_, ?_, ?_, ?_, fun a ha => ?_, fun g' hg' => ?_⟩, by wram_simp⟩
  · have hc' := hc
    simp only [famRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
    have hcc : q ∉ coreRegs := by
      simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2.1, hc'.2.2.2.2.2.1, hc'.2.2.2.2.2.2.1,
        hc'.2.2.2.2.2.2.2.1, hc'.2.2.2.2.2.2.2.2.1, hc'.2.2.2.2.2.2.2.2.2.1⟩
    have n₁₁ := hc'.2.2.2.2.2.2.2.2.2.2.1
    wram_simp
    rw [k₅ q hq hcc, hregs q hq hc]
  · wram_simp
    rw [k₅ base (by decide) (by decide), hbase]
  · wram_simp
    rw [k₅ sz (by decide) (by decide), hsz]
  · wram_simp
    rw [k₃, hstep]
    omega
  · wram_simp
    rw [k₄ a (by omega), hmem a ha]
  · rw [hstep]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg'' | hg''
    · exact RatVec.matAt_mono ((hmats g' hg'').mono_mem fun a ha => by wram_simp; exact k₄ a ha) (by omega)
    · have hgg : g' = ⟨g, hlt⟩ := Fin.ext hg''
      subst hgg
      have e₁ : F + g * (K * L + 2) = F + gS := by rw [hgS]
      have e₂ : F + (gS + (K * L + 2)) = y₁.regs frontier := by rw [k₃]; omega
      rw [e₁, e₂]
      exact k₂

/-- The invariant of the loop of family pointer cells after `j` rounds, from the data `y₀` at its start. -/
def PtrInv (y₀ : Data 40) (fb₀ mb₀ S : ℕ) (j : ℕ) (y : Data 40) : Prop :=
  (∀ q : Fin 40, q ≠ s → q ≠ mg → q ≠ gi → y.regs q = y₀.regs q) ∧ y.regs mg = mb₀ + j * S ∧
    (∀ i < j, y.mem (fb₀ + i) = mb₀ + i * S) ∧ (∀ a, ¬(fb₀ ≤ a ∧ a < fb₀ + j) → y.mem a = y₀.mem a)

/-- One family pointer cell. -/
theorem ptrBody_exec {w : ℕ} (y₀ : Data 40) {fb₀ mb₀ S p : ℕ} (hfb : y₀.regs fb = fb₀)
    (hsz : y₀.regs sz = S) (hone : y₀.regs one = 1) (hfit₁ : Fits w (fb₀ + p))
    (hfit₂ : Fits w (mb₀ + p * S)) (y : Data 40) (hy : PtrInv y₀ fb₀ mb₀ S (y.regs gi) y)
    (hlt : y.regs gi < p) :
    ∃ z, ExecWithin w ptrBody y z 4 ∧ PtrInv y₀ fb₀ mb₀ S (y.regs gi + 1) z ∧
      z.regs gi = y.regs gi + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs gi = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hmg, hpre, hrest⟩ := hy
  have r_fb : y.regs fb = fb₀ := by rw [hregs fb (by decide) (by decide) (by decide), hfb]
  have r_sz : y.regs sz = S := by rw [hregs sz (by decide) (by decide) (by decide), hsz]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have hjS : (j + 1) * S ≤ p * S := Nat.mul_le_mul_right S hlt
  have hstep : (j + 1) * S = j * S + S := by ring
  have hf₁ : Fits w (fb₀ + j) := hfit₁.of_le (by omega)
  have hf₂ : Fits w (mb₀ + j * S + S) := hfit₂.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit₁.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => mb₀ + i * S) hpre hrest rfl
  unfold ptrBody
  wram_exec [r_fb, hj, hmg, r_sz, r_one]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, ?_, hc', hr'⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₁ h₂ h₃
  · wram_simp
    rw [hstep]
    omega

/-- **The family selected by `sel` on the word RAM.** For `p`, `K`, `L` in `np`, `nr`, `nc`, the frontier `F`, an
input memory `M₀` below `f ≤ F` and a selector satisfying `FamSelSpec` for `val`, the program writes the family `val`
(`RatFamAt`) and leaves its address in `res`, within `famTime p K L T` instructions and `famAlloc p K L` cells. Memory
below `F` and the registers below `32` outside `famRegs` are unchanged. -/
theorem famCore_exec {w : ℕ} (sel : Code .standard 40) (x : Data 40) {M₀ : ℕ → ℕ} {f F p K L T : ℕ}
    {val : Fin p → Matrix (Fin K) (Fin L) ℚ} (hF : x.regs frontier = F) (hfF : f ≤ F) (hp : x.regs np = p)
    (hK : x.regs nr = K) (hL : x.regs nc = L) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hM₀ : ∀ a < f, x.mem a = M₀ a) (hsel : FamSelSpec w sel x M₀ f p K L T val)
    (hfit : Fits w (F + famAlloc p K L)) :
    ∃ y, ExecWithin w (famCore sel) x y (famTime p K L T) ∧
      RatFamAt w y.mem (y.regs res) val (y.regs frontier) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + famAlloc p K L ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y.regs q = x.regs q := by
  obtain ⟨RC, hRC⟩ : ∃ v, K * L = v := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ v, p * (K * L + 2) = v := ⟨_, rfl⟩
  have hal : famAlloc p K L = pS + (K * L + 2) + p + 3 := by
    rw [famAlloc, ← hpS]; ring
  rw [hal, hRC] at hfit
  rw [hRC] at hpS
  have hf₁ : Fits w RC := hfit.of_le (by omega)
  have hf₂ : Fits w (RC + 2) := hfit.of_le (by omega)
  unfold famCore
  wram_exec [hF, hK, hL, htwo, hRC]
  refine WP.name fun x₁ hx₁ => ?_
  have g₁ : ∀ q : Fin 40, q ≠ base → q ≠ sz → q ≠ gi → x₁.regs q = x.regs q := fun q h₁ h₂ h₃ => by
    subst hx₁; wram_simp
  have g₂ : x₁.regs base = F := by subst hx₁; wram_simp [hF]
  have g₃ : x₁.regs sz = K * L + 2 := by subst hx₁; wram_simp [hK, hL, htwo, hRC]
  have g₄ : x₁.regs gi = 0 := by subst hx₁; wram_simp
  have g₅ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₆ : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → x₁.regs q = x.regs q := fun q _ hc => by
    simp only [famRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    exact g₁ q hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨y₂, hrun, ⟨hregs₂, hbase₂, hsz₂, hfr₂, hmem₂, hmats₂⟩, -⟩ := ExecWithin.loop_count (index := gi)
    (limit := np) (N := p) (T := coreTime K L T + 1) (body := ram[ ⟪core sel⟫; gi ← gi + one ])
    (FamInv w x₁ F p K L val)
    (fun y' hy' => by rw [hy'.1 np (by decide) (by decide), g₆ np (by decide) (by decide), hp])
    (famBody_exec sel x x₁ hsel hfF g₆ (fun a _ => by rw [g₅]) hM₀ hK hL hone htwo
      (by rw [hRC, hpS]; exact hfit.of_le (by omega)))
    (by omega) ⟨fun _ _ _ => rfl, g₂, g₃, by rw [g₁ frontier (by decide) (by decide) (by decide), hF]; simp [g₄],
      fun _ _ => rfl, fun g' hg' => by have := g₄; omega⟩
  rw [g₄, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  rw [hRC, hpS] at hfr₂ hmats₂
  have r_np : y₂.regs np = p := by rw [hregs₂ np (by decide) (by decide), g₆ np (by decide) (by decide), hp]
  have r_nr : y₂.regs nr = K := by rw [hregs₂ nr (by decide) (by decide), g₆ nr (by decide) (by decide), hK]
  have r_nc : y₂.regs nc = L := by rw [hregs₂ nc (by decide) (by decide), g₆ nc (by decide) (by decide), hL]
  have r_one : y₂.regs one = 1 := by
    rw [hregs₂ one (by decide) (by decide), g₆ one (by decide) (by decide), hone]
  have hf₃ : Fits w (F + pS + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + pS + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F + pS + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F + pS + 1 + 1 + 1 + p) := hfit.of_le (by omega)
  wram_exec [hfr₂, r_np, r_nr, r_nc, r_one, hbase₂]
  refine WP.name fun y₃ hy₃ => ?_
  obtain ⟨Q, hQ⟩ : ∃ v, F + pS = v := ⟨_, rfl⟩
  have e₁ : y₃.regs fb = Q + 3 := by subst hy₃; wram_simp; omega
  have e₂ : y₃.regs sz = RC + 2 := by subst hy₃; wram_simp [hsz₂, hRC]
  have e₃ : y₃.regs one = 1 := by subst hy₃; wram_simp [r_one]
  have e₄ : y₃.regs gi = 0 := by subst hy₃; wram_simp
  have e₅ : y₃.regs np = p := by subst hy₃; wram_simp [r_np]
  have e₆ : y₃.regs mg = F := by subst hy₃; wram_simp [hbase₂]
  have e₇ : y₃.regs fam = Q := by subst hy₃; wram_simp; omega
  have e₈ : y₃.regs frontier = Q + 3 + p := by subst hy₃; wram_simp [r_np]; omega
  have e₉ : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y₃.regs q = x.regs q := fun q hq hc => by
    have hc' := hc
    simp only [famRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
    obtain ⟨n₁, n₂, -, -, n₅, -, -, -, -, -, n₁₁, n₁₂, -, -, n₁₅, n₁₆, -⟩ := hc'
    subst hy₃; wram_simp
    rw [hregs₂ q hq hc, g₆ q hq hc]
  have m₁ : y₃.mem Q = p ∧ y₃.mem (Q + 1) = K ∧ y₃.mem (Q + 2) = L := by
    subst hy₃; rw [← hQ]; refine ⟨?_, ?_, ?_⟩ <;> wram_simp [r_np, r_nr, r_nc]
  have m₂ : ∀ a < Q, y₃.mem a = y₂.mem a := fun a ha => by subst hy₃; rw [← hQ] at ha; wram_simp
  obtain ⟨y, hrun', ⟨hregs, -, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := gi) (limit := np) (N := p)
    (T := 4) (body := ptrBody) (PtrInv y₃ (Q + 3) F (RC + 2))
    (fun y' hy' => by rw [hy'.1 np (by decide) (by decide) (by decide), e₅])
    (ptrBody_exec y₃ e₁ e₂ e₃ (hfit.of_le (by omega)) (hfit.of_le (by rw [← hpS]; omega))) (by omega)
    ⟨fun _ _ _ _ => rfl, by rw [e₄, e₆]; simp, fun i hi => by rw [e₄] at hi; omega, fun a _ => rfl⟩
  rw [e₄, Nat.sub_zero] at hrun'
  refine WP.of_execWithin hrun' ?_
  have k₁ : y.regs fam = Q := by rw [hregs fam (by decide) (by decide) (by decide), e₇]
  wram_exec [k₁]
  have k₂ : y.regs frontier = Q + 3 + p := by rw [hregs frontier (by decide) (by decide) (by decide), e₈]
  have hmy : ∀ a < Q, y.mem a = y₂.mem a := fun a ha => by rw [hrest a (by omega), m₂ a ha]
  have htm : p * (coreTime K L T + 1 + 2) + 4 * p + 2 * p ≤ p * (coreTime K L T + 9) := by
    have : p * (coreTime K L T + 1 + 2) + 4 * p + 2 * p = p * (coreTime K L T + 9) := by ring
    omega
  refine ⟨by unfold famTime; omega, ?_, by wram_simp [k₂]; omega, by wram_simp [k₂]; omega,
    fun a ha => by wram_simp; rw [hmy a (by omega), hmem₂ a ha, g₅], fun q hq hc => ?_⟩
  · wram_simp [k₂]
    refine ⟨by omega, by rw [hrest _ (by omega), m₁.1], by rw [hrest _ (by omega), m₁.2.1],
      by rw [hrest _ (by omega), m₁.2.2], fun g => ?_⟩
    rw [hpre g g.2]
    have hle : (g : ℕ) * (RC + 2) + (RC + 2) ≤ pS := by
      rw [← hpS]
      have := Nat.mul_le_mul_right (RC + 2) g.2
      rw [Nat.succ_mul] at this
      exact this
    exact RatVec.matAt_mono ((hmats₂ g g.2).mono_mem fun a ha => hmy a (by omega)) (by omega)
  · have hc' := hc
    simp only [famRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc'
    obtain ⟨n₁, -, -, -, -, -, -, -, -, -, n₁₁, -, -, -, -, n₁₆, n₁₇⟩ := hc'
    wram_simp
    rw [hregs q n₁₇ n₁₆ n₁₁, e₉ q hq hc]

end SelMatW

end ShortestVectorLIP.WordRAM.IqsW
