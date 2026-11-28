import SingleExponentialLIP.Algorithm.HalvingTools
import SingleExponentialLIP.WordRAM.Linear.IsotypicSummands2
import SingleExponentialLIP.WordRAM.Groups.CosetOps
import SingleExponentialLIP.WordRAM.Shell.ShellData

/-!
# Tools of the halving step (Lemma 16) on the word RAM: linear algebra

Lemma 16 of the paper (*A balanced subspace with a small orbit*, Section 5.1) is computed at
Level F in `Algorithm/BalancedSplitF.lean` on top of the tools of `Algorithm/HalvingTools.lean`.
This file is the word-RAM (Level W) counterpart of the linear-algebra tools there: every routine
computes its Level-F value exactly (same vectors, same order), follows the allocation discipline
of `docs/BIGNUM_BRIEF.md`, and has `exec` and `exec_rename` with explicit `time` and `alloc`. No
numbered statement of the paper is proved here. The actions `conjAct`, `finsetAct` and the symbol
sets are in `WordRAM/Linear/HalvingTools2.lean`, `kerGensF` in `WordRAM/Linear/HalvingTools3.lean`.

## Representation

Vectors are `VecAt`, lists of vectors `VecListAt` of `L.get`, matrices `Mat d` are flattened
(`VecAt` of `flatEquiv d A`), lists of matrices `IsoMat.MatListAt`, and elements of `GL_d(ℤ)` integer
tables (`IntMatTableAt`), as in `WordRAM/Linear/Isotypic*.lean`.

## Level F

* `tab_toMatrix`, `ratRank_tab` (the rank of the row table `IsoMat.tab` of a list of vectors is
  the dimension of their span), `rankOf_eq_ratRank`, `inSpanB_eq`, `eqsBasis_eq` (by the
  definitions), `tab_bound`, `get_bound`, `append_bound`, `all_take_succ_eq`.
* `vecListAt_get_iff`, `rm_mulVec_eq_sum`, `vecAct_get`, `ratBits_rm_mulVec_le` (`vecAct` as
  column combinations, heights `4 β d + 3`).
* `resVec_apply`, `idx_lt_mul`, `sizes_mulVec`, `sizes_resVec` (`resVec` entry by entry; heights
  `4 β d + 3` bits, `(4 ℓ + 1) d + 2` digits), `all_eq_resVec` (agreement on `Tb` is equality of
  the values `resVec Tb`), `agreeUpTo`, `agreeB_eq`, `agreeUpTo_zero`, `agreeUpTo_succ`,
  `matListAt_entry`, `matListAt_length`.

## Programs

For lists of `n` vectors of length `d` (or `k`, `c`), entries with numerators and denominators at
most `2 ^ b`, or of at most `β` bits and `ℓ` digits:

* `EqsBasisW` (132 registers; `IsoRowTabW`, `IsoKerW`): `eqsBasis eqs`;
  `time n d b = IsoRowTabW.time n d + IsoKerW.time n d b + 20`,
  `alloc n d b = IsoRowTabW.alloc n d + IsoKerW.alloc n d b`.
* `RankOfW` (134 registers; `IsoRowTabW`, `IsoRankW`): `rankOf L`;
  `time n c b = IsoRowTabW.time n c + IsoRankW.time n c b + 20`.
* `InSpanW` (141 registers, the program of `IsoNotInSpanW` for vectors of any length): the flag of
  `inSpanB B c` (`0` in the span, `1` outside) and the list `B ++ [c]`;
  `time n k b = IsoAppendW.time n + IsoRowTabW.time n k + IsoRowTabW.time (n + 1) k +
  IsoRankW.time n k b + IsoRankW.time (n + 1) k b + 50`.
* `SpanEqW` (158 registers): the flag of `spanEqB A B`, one `InSpanW` per vector from the
  frontier, which is unchanged; `time nA nB k b = nA (InSpanW.time nB k b + 17) +
  nB (InSpanW.time nA k b + 17) + 20`, `alloc = InSpanW.alloc nA k b + InSpanW.alloc nB k b`.
* `VecActW` (127 registers; `ColsOfIntW`, `ColCombW`): `vecAct g vs`;
  `time d n β = ColsOfIntW.time d + ColCombW.time n d d β + 20`.
* `ResVecW` (107 registers; `RatDot.core`): `resVec Tb X` for a flattened `X`, entries above the
  vector; `time n d β ℓ = n (d (RatDot.coreTime d β ℓ + 14) + 10) + 14`,
  `alloc n d β ℓ = n d + 1 + n d RatDot.alloc d β ℓ`.
* `AgreeW` (129 registers; `ResVecW`, `ShellW.VecEqW`): the flag of `agreeB Tb Xs Ys` (lengths,
  then `resVec Tb X = resVec Tb Y` for every pair, from the frontier, which is unchanged);
  `time nX n d β ℓ = nX (bodyTime n d β ℓ + 2) + 20` with `bodyTime = 2 ResVecW.time n d β ℓ +
  VecEqW.time (n d) ((4 ℓ + 1) d + 2) + 32`.
* `ResRankW` (149 registers; `ResVecW`, `RankOfW`): `resRank Tb Xs` and the list
  `Xs.map (resVec Tb)`; `time n nT d β ℓ = n (ResVecW.time nT d β ℓ + 16) +
  RankOfW.time n (nT d) (4 β d + 3) + 30`.
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF
open scoped Matrix

/-! ### Level F -/

section LevelF

/-- The matrix of the row table of `V` is `V`. -/
theorem tab_toMatrix {n k : ℕ} (V : Fin n → Fin k → ℚ) :
    (IsoMat.tab V).toMatrix = Matrix.of V := by
  ext i j
  rw [RatTable.toMatrix_apply, IsoMat.tab_entry V i.2 j.2]
  rfl

/-- **The rank of the row table of a list of vectors is the dimension of their span.** -/
theorem ratRank_tab {c : ℕ} (L : List (Fin c → ℚ)) :
    ratRank (IsoMat.tab L.get) = Module.finrank ℚ (Submodule.span ℚ {x | x ∈ L}) := by
  rw [ratRank_eq, Matrix.rank_eq_finrank_span_row, tab_toMatrix, ← Set.range_list_get]
  rfl

/-- **`rankOf` is the rank of the row table** (both are the dimension of the span). -/
theorem rankOf_eq_ratRank {c : ℕ} (L : List (Fin c → ℚ)) :
    rankOf L = ratRank (IsoMat.tab L.get) := by
  rw [rankOf_eq, ratRank_tab]

/-- **`inSpanB` through the ranks of the two row tables** (by definition). -/
theorem inSpanB_eq {d : ℕ} (B : List (Vec d)) (x : Vec d) :
    inSpanB B x = !decide (ratRank (IsoMat.tab B.get) < ratRank (IsoMat.tab (B ++ [x]).get)) :=
  rfl

/-- **`eqsBasis` is the kernel basis of the row table of the equations** (by definition). -/
theorem eqsBasis_eq {d : ℕ} (eqs : List (Vec d)) :
    eqsBasis eqs = IsoKer.vecs (IsoMat.tab eqs.get) :=
  rfl

/-- The entries of the row table of `V` are bounded as those of `V`. -/
theorem tab_bound {n k : ℕ} {V : Fin n → Fin k → ℚ} {b : ℕ}
    (hV : ∀ i j, (V i j).num.natAbs ≤ 2 ^ b ∧ (V i j).den ≤ 2 ^ b) :
    ∀ i < (IsoMat.tab V).numRows, ∀ j < (IsoMat.tab V).numCols,
      ((IsoMat.tab V).entry i j).num.natAbs ≤ 2 ^ b ∧
        ((IsoMat.tab V).entry i j).den ≤ 2 ^ b := by
  intro i hi j hj
  rw [IsoMat.tab_entry V hi hj]
  exact hV _ _

/-- The entries of the vectors of a list, through `List.get`. -/
theorem get_bound {k : ℕ} {L : List (Fin k → ℚ)} {b : ℕ}
    (hL : ∀ v ∈ L, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b) :
    ∀ i j, (L.get i j).num.natAbs ≤ 2 ^ b ∧ (L.get i j).den ≤ 2 ^ b :=
  fun i j => hL _ (List.get_mem L i) j

/-- The entries of `L ++ [v]`. -/
theorem append_bound {k : ℕ} {L : List (Fin k → ℚ)} {v : Fin k → ℚ} {b : ℕ}
    (hL : ∀ u ∈ L, ∀ j, (u j).num.natAbs ≤ 2 ^ b ∧ (u j).den ≤ 2 ^ b)
    (hv : ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b) :
    ∀ u ∈ L ++ [v], ∀ j, (u j).num.natAbs ≤ 2 ^ b ∧ (u j).den ≤ 2 ^ b := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact hL u hu
  · rw [List.mem_singleton.1 hu]; exact hv

end LevelF

/-! ### The basis of the subspace defined by equations -/

namespace EqsBasisW

/-- The list of `IsoRowTabW` (bank register `IsoRowTabW.pv`). -/
abbrev rtPv : Fin 132 := 0
/-- The frontier of `IsoRowTabW` (bank register `IsoRowTabW.frontier`). -/
abbrev rtFrontier : Fin 132 := 1
/-- The result of `IsoRowTabW` (bank register `IsoRowTabW.res`). -/
abbrev rtRes : Fin 132 := 2
/-- The table of `IsoKerW` (bank register `IsoKerW.pm`). -/
abbrev kwPm : Fin 132 := 120
/-- The radix of `IsoKerW` (bank register `IsoKerW.beta`). -/
abbrev kwBeta : Fin 132 := 121
/-- The half width of `IsoKerW` (bank register `IsoKerW.half`). -/
abbrev kwHalf : Fin 132 := 122
/-- The frontier of `IsoKerW` (bank register `IsoKerW.frontier`). -/
abbrev kwFrontier : Fin 132 := 123
/-- The result of `IsoKerW` (bank register `IsoKerW.res`). -/
abbrev kwRes : Fin 132 := 124
/-- The address of the list of equations (`VecListAt`; preserved). -/
abbrev pe : Fin 132 := 126
/-- The radix (preserved). -/
abbrev beta : Fin 132 := 127
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 132 := 128
/-- The frontier. -/
abbrev frontier : Fin 132 := 129
/-- The result: the address of the basis (`VecListAt`). -/
abbrev res : Fin 132 := 130
/-- The address of the row table. -/
abbrev ptab : Fin 132 := 131

/-- **The basis of `{v | r ⬝ᵥ v = 0 for every row r}`** (`eqsBasis`): the row table of the
equations (`IsoRowTabW`), then its kernel basis (`IsoKerW`), both in the bank `0, …, 125`. -/
def program : Code .standard 132 := ram[
  rtPv ← pe; rtFrontier ← frontier;
  ⟪IsoRowTabW.program.rename (natBank (by norm_num))⟫;
  ptab ← rtRes; frontier ← rtFrontier;
  kwPm ← ptab; kwBeta ← beta; kwHalf ← half; kwFrontier ← frontier;
  ⟪IsoKerW.program.rename (natBank (by norm_num))⟫;
  res ← kwRes; frontier ← kwFrontier ]

/-- The instruction bound, for `n` equations of length `d` with numerators and denominators at
most `2 ^ b`. -/
def time (n d b : ℕ) : ℕ := IsoRowTabW.time n d + IsoKerW.time n d b + 20

/-- The cells allocated at the frontier. -/
def alloc (n d b : ℕ) : ℕ := IsoRowTabW.alloc n d + IsoKerW.alloc n d b

/-- **The basis of the subspace defined by equations on the word RAM** (refines `eqsBasis`). For
`w ≥ 2`, a list `eqs` of vectors of length `d` at `pe` (`VecListAt`) below the frontier `f`, the
radix in `beta`, `w / 2` in `half`, numerators and denominators of the entries at most `2 ^ b`,
and `f + alloc |eqs| d b` fitting a word, the program writes the list `eqsBasis eqs` (`VecListAt`;
the same vectors in the same order) at the address in `res`, at or above `f`, within
`time |eqs| d b` instructions. Memory below `f`, the radix, `half` and `pe` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 132) {d : ℕ} {eqs : List (Vec d)} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (hb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc eqs.length d b)) :
    ∃ y, ExecWithin w program x y (time eqs.length d b) ∧ f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (eqsBasis eqs).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc eqs.length d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pe = x.regs pe := by
  obtain ⟨pE, hpE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  rw [hpE] at he ⊢
  have hal : alloc eqs.length d b =
      IsoRowTabW.alloc eqs.length d + IsoKerW.alloc eqs.length d b := rfl
  rw [hal] at hfit ⊢
  unfold time
  have htb := tab_bound (V := eqs.get) (get_bound hb)
  unfold program
  wram_exec [hpE, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoRowTabW.exec (x₁.comap (natBank (k := 15) (n := 132) (by norm_num)))
    (V := eqs.get) (f := f)
    (by show x₁.regs rtFrontier = f; subst hx₁; wram_simp [hf])
    (by show VecListAt w x₁.mem (x₁.regs rtPv) _ f; rw [em₁]; subst hx₁; wram_simp [hpE]
        exact he)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs rtRes = f := hres₁
  have hF₁ : y₁.regs rtFrontier = f + IsoRowTabW.alloc eqs.length d := hfr₁
  have hT₁' : RatTableAt w y₁.mem f (IsoMat.tab eqs.get) (f + IsoRowTabW.alloc eqs.length d) :=
    hF₁ ▸ hT₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 132, 126 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₁e : y₁.regs pe = pE := by rw [g₁ pe (by decide)]; subst hx₁; wram_simp [hpE]
  have hfK : Fits w (f + IsoRowTabW.alloc eqs.length d +
      IsoKerW.alloc (IsoMat.tab eqs.get).numRows (IsoMat.tab eqs.get).numCols b) := by
    have : f + IsoRowTabW.alloc eqs.length d +
        IsoKerW.alloc (IsoMat.tab eqs.get).numRows (IsoMat.tab eqs.get).numCols b =
        f + (IsoRowTabW.alloc eqs.length d + IsoKerW.alloc eqs.length d b) := by
      rw [show (IsoMat.tab eqs.get).numRows = eqs.length from rfl,
        show (IsoMat.tab eqs.get).numCols = d from rfl]
      ring
    rw [this]; exact hfit
  wram_exec [hr₁, hF₁, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoKerW.exec hw (x₂.comap (natBank (k := 126) (n := 132) (by norm_num)))
    (M := IsoMat.tab eqs.get) (b := b) (f := f + IsoRowTabW.alloc eqs.length d)
    (by show x₂.regs kwBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs kwHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs kwFrontier = f + IsoRowTabW.alloc eqs.length d; subst hx₂; wram_simp [hF₁])
    (by show RatTableAt w x₂.mem (x₂.regs kwPm) _ _; rw [em₂]; subst hx₂; wram_simp [hr₁]
        exact hT₁')
    htb hfK)
    renamed (natBank_injective _) with y₂ ⟨⟨hlo₂R, hK₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ r, y₂.regs kwRes = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs kwFrontier = F := ⟨_, rfl⟩
  have hK₂' : VecListAt w y₂.mem R₂ (eqsBasis eqs).get F₂ := hR₂ ▸ hF₂ ▸ hK₂
  have hlo₂R' : f + IsoRowTabW.alloc eqs.length d ≤ R₂ := hR₂ ▸ hlo₂R
  have hlo₂' : f + IsoRowTabW.alloc eqs.length d ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f + IsoRowTabW.alloc eqs.length d + IsoKerW.alloc eqs.length d b :=
    hF₂ ▸ hhi₂
  have hm₂ : ∀ a < f + IsoRowTabW.alloc eqs.length d, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 132, 126 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [k₁h]
  have k₂e : y₂.regs pe = pE := by rw [g₂ pe (by decide)]; subst hx₂; wram_simp [k₁e]
  have htT : IsoKerW.time (IsoMat.tab eqs.get).numRows (IsoMat.tab eqs.get).numCols b =
      IsoKerW.time eqs.length d b := rfl
  wram_exec [hR₂, hF₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact hK₂', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [k₂β], by wram_simp [k₂h],
    by wram_simp [k₂e]⟩
  wram_simp
  rw [hm₂ a (by omega), hm₁ a ha]

/-- **The basis of the subspace defined by equations on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 132 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {eqs : List (Vec d)} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (hb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc eqs.length d b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time eqs.length d b) ∧ f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (eqsBasis eqs).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc eqs.length d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pe) = x.regs (g pe) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf he hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end EqsBasisW

/-! ### The rank of a list of vectors -/

namespace RankOfW

/-- The list of `IsoRowTabW` (bank register `IsoRowTabW.pv`). -/
abbrev rtPv : Fin 134 := 0
/-- The frontier of `IsoRowTabW` (bank register `IsoRowTabW.frontier`). -/
abbrev rtFrontier : Fin 134 := 1
/-- The result of `IsoRowTabW` (bank register `IsoRowTabW.res`). -/
abbrev rtRes : Fin 134 := 2
/-- The table of `IsoRankW` (bank register `IsoRankW.pm`). -/
abbrev rkPm : Fin 134 := 120
/-- The radix of `IsoRankW` (bank register `IsoRankW.beta`). -/
abbrev rkBeta : Fin 134 := 121
/-- The half width of `IsoRankW` (bank register `IsoRankW.half`). -/
abbrev rkHalf : Fin 134 := 122
/-- The frontier of `IsoRankW` (bank register `IsoRankW.frontier`). -/
abbrev rkFrontier : Fin 134 := 123
/-- The rank of `IsoRankW` (bank register `IsoRankW.rk`). -/
abbrev rkRk : Fin 134 := 124
/-- The address of the list of vectors (`VecListAt`; preserved). -/
abbrev pl : Fin 134 := 128
/-- The radix (preserved). -/
abbrev beta : Fin 134 := 129
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 134 := 130
/-- The frontier. -/
abbrev frontier : Fin 134 := 131
/-- The result: the rank. -/
abbrev rk : Fin 134 := 132
/-- The address of the row table. -/
abbrev ptab : Fin 134 := 133

/-- **The rank of a list of vectors** (`rankOf`): the row table (`IsoRowTabW`), then its rank
(`IsoRankW`), both in the bank `0, …, 127`. -/
def program : Code .standard 134 := ram[
  rtPv ← pl; rtFrontier ← frontier;
  ⟪IsoRowTabW.program.rename (natBank (by norm_num))⟫;
  ptab ← rtRes; frontier ← rtFrontier;
  rkPm ← ptab; rkBeta ← beta; rkHalf ← half; rkFrontier ← frontier;
  ⟪IsoRankW.program.rename (natBank (by norm_num))⟫;
  rk ← rkRk; frontier ← rkFrontier ]

/-- The instruction bound, for `n` vectors of length `c` with numerators and denominators at
most `2 ^ b`. -/
def time (n c b : ℕ) : ℕ := IsoRowTabW.time n c + IsoRankW.time n c b + 20

/-- The cells allocated at the frontier. -/
def alloc (n c b : ℕ) : ℕ := IsoRowTabW.alloc n c + IsoRankW.alloc n c b

/-- **The rank of a list of vectors on the word RAM** (refines `rankOf`). For `w ≥ 2`, a list `L`
of vectors of length `c` at `pl` (`VecListAt`) below the frontier `f`, the radix in `beta`,
`w / 2` in `half`, numerators and denominators of the entries at most `2 ^ b`, and
`f + alloc |L| c b` fitting a word, the program leaves `rankOf L` in `rk`, within `time |L| c b`
instructions. Memory below `f`, the radix, `half` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 134) {c : ℕ} {L : List (Fin c → ℚ)} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hL : VecListAt w x.mem (x.regs pl) L.get f)
    (hb : ∀ v ∈ L, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc L.length c b)) :
    ∃ y, ExecWithin w program x y (time L.length c b) ∧ y.regs rk = rankOf L ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc L.length c b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pl = x.regs pl := by
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hpL] at hL ⊢
  have hal : alloc L.length c b = IsoRowTabW.alloc L.length c + IsoRankW.alloc L.length c b :=
    rfl
  rw [hal] at hfit ⊢
  unfold time
  have htb := tab_bound (V := L.get) (get_bound hb)
  unfold program
  wram_exec [hpL, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoRowTabW.exec (x₁.comap (natBank (k := 15) (n := 134) (by norm_num)))
    (V := L.get) (f := f)
    (by show x₁.regs rtFrontier = f; subst hx₁; wram_simp [hf])
    (by show VecListAt w x₁.mem (x₁.regs rtPv) _ f; rw [em₁]; subst hx₁; wram_simp [hpL]
        exact hL)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs rtRes = f := hres₁
  have hF₁ : y₁.regs rtFrontier = f + IsoRowTabW.alloc L.length c := hfr₁
  have hT₁' : RatTableAt w y₁.mem f (IsoMat.tab L.get) (f + IsoRowTabW.alloc L.length c) :=
    hF₁ ▸ hT₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 134, 128 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₁l : y₁.regs pl = pL := by rw [g₁ pl (by decide)]; subst hx₁; wram_simp [hpL]
  have hfK : Fits w (f + IsoRowTabW.alloc L.length c +
      IsoRankW.alloc (IsoMat.tab L.get).numRows (IsoMat.tab L.get).numCols b) := by
    have : f + IsoRowTabW.alloc L.length c +
        IsoRankW.alloc (IsoMat.tab L.get).numRows (IsoMat.tab L.get).numCols b =
        f + (IsoRowTabW.alloc L.length c + IsoRankW.alloc L.length c b) := by
      rw [show (IsoMat.tab L.get).numRows = L.length from rfl,
        show (IsoMat.tab L.get).numCols = c from rfl]
      ring
    rw [this]; exact hfit
  wram_exec [hr₁, hF₁, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoRankW.exec hw (x₂.comap (natBank (k := 128) (n := 134) (by norm_num)))
    (M := IsoMat.tab L.get) (b := b) (f := f + IsoRowTabW.alloc L.length c)
    (by show x₂.regs rkBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs rkHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs rkFrontier = f + IsoRowTabW.alloc L.length c; subst hx₂; wram_simp [hF₁])
    (by show RatTableAt w x₂.mem (x₂.regs rkPm) _ _; rw [em₂]; subst hx₂; wram_simp [hr₁]
        exact hT₁')
    htb hfK)
    renamed (natBank_injective _) with y₂ ⟨⟨hrk₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hrk₂' : y₂.regs rkRk = rankOf L := by rw [rankOf_eq_ratRank]; exact hrk₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs rkFrontier = F := ⟨_, rfl⟩
  have hlo₂' : f + IsoRowTabW.alloc L.length c ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f + IsoRowTabW.alloc L.length c + IsoRankW.alloc L.length c b := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < f + IsoRowTabW.alloc L.length c, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 134, 128 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [k₁h]
  have k₂l : y₂.regs pl = pL := by rw [g₂ pl (by decide)]; subst hx₂; wram_simp [k₁l]
  have htT : IsoRankW.time (IsoMat.tab L.get).numRows (IsoMat.tab L.get).numCols b =
      IsoRankW.time L.length c b := rfl
  wram_exec [hrk₂', hF₂]
  refine ⟨by wram_simp, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [k₂β], by wram_simp [k₂h], by wram_simp [k₂l]⟩
  wram_simp
  rw [hm₂ a (by omega), hm₁ a ha]

/-- **The rank of a list of vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 134 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {c : ℕ} {L : List (Fin c → ℚ)} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hL : VecListAt w x.mem (x.regs (g pl)) L.get f)
    (hb : ∀ v ∈ L, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc L.length c b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length c b) ∧ y.regs (g rk) = rankOf L ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc L.length c b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hL hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RankOfW

/-! ### Membership in a span -/

namespace InSpanW

/-- The list of `IsoAppendW` (bank register `IsoAppendW.pl`). -/
abbrev apPl : Fin 141 := 0
/-- The vector of `IsoAppendW` (bank register `IsoAppendW.pv`). -/
abbrev apPv : Fin 141 := 1
/-- The frontier of `IsoAppendW` (bank register `IsoAppendW.frontier`). -/
abbrev apFrontier : Fin 141 := 2
/-- The result of `IsoAppendW` (bank register `IsoAppendW.res`). -/
abbrev apRes : Fin 141 := 3
/-- The list of `IsoRowTabW` (bank register `IsoRowTabW.pv`). -/
abbrev rtPv : Fin 141 := 0
/-- The frontier of `IsoRowTabW` (bank register `IsoRowTabW.frontier`). -/
abbrev rtFrontier : Fin 141 := 1
/-- The result of `IsoRowTabW` (bank register `IsoRowTabW.res`). -/
abbrev rtRes : Fin 141 := 2
/-- The table of `IsoRankW` (bank register `IsoRankW.pm`). -/
abbrev rkPm : Fin 141 := 120
/-- The radix of `IsoRankW` (bank register `IsoRankW.beta`). -/
abbrev rkBeta : Fin 141 := 121
/-- The half width of `IsoRankW` (bank register `IsoRankW.half`). -/
abbrev rkHalf : Fin 141 := 122
/-- The frontier of `IsoRankW` (bank register `IsoRankW.frontier`). -/
abbrev rkFrontier : Fin 141 := 123
/-- The rank of `IsoRankW` (bank register `IsoRankW.rk`). -/
abbrev rkRk : Fin 141 := 124
/-- The address of the list `B` (preserved). -/
abbrev pl : Fin 141 := 128
/-- The address of the vector `c` (preserved). -/
abbrev pc : Fin 141 := 129
/-- The radix (preserved). -/
abbrev beta : Fin 141 := 130
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 141 := 131
/-- The frontier. -/
abbrev frontier : Fin 141 := 132
/-- The result: the address of the list `B ++ [c]`, the initial frontier. -/
abbrev res : Fin 141 := 133
/-- The flag: `0` if `c` lies in the span of `B`, `1` otherwise. -/
abbrev flag : Fin 141 := 134
/-- The address of the list `B ++ [c]`. -/
abbrev l2 : Fin 141 := 135
/-- The address of the first table. -/
abbrev t1 : Fin 141 := 136
/-- The rank of the first table. -/
abbrev r1 : Fin 141 := 137
/-- The address of the second table. -/
abbrev t2 : Fin 141 := 138
/-- Constant one. -/
abbrev one : Fin 141 := 139
/-- Constant zero. -/
abbrev zero : Fin 141 := 140

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 141} (hq : 128 ≤ q.val) :
    q ≠ apPl ∧ q ≠ apPv ∧ q ≠ apFrontier ∧ q ≠ rkPm ∧ q ≠ rkBeta ∧ q ≠ rkHalf ∧
      q ≠ rkFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **The span test `inSpanB B c`** (the program of `IsoNotInSpanW`): the list `B ++ [c]`
(`IsoAppendW`), the ranks of the row tables of `B` and of `B ++ [c]` (`IsoRowTabW`, `IsoRankW`),
and their comparison. -/
def program : Code .standard 141 := ram[
  apPl ← pl; apPv ← pc; apFrontier ← frontier;
  ⟪IsoAppendW.program.rename (natBank (by norm_num))⟫;
  l2 ← apRes; frontier ← apFrontier;
  rtPv ← pl; rtFrontier ← frontier;
  ⟪IsoRowTabW.program.rename (natBank (by norm_num))⟫;
  t1 ← rtRes; frontier ← rtFrontier;
  rkPm ← t1; rkBeta ← beta; rkHalf ← half; rkFrontier ← frontier;
  ⟪IsoRankW.program.rename (natBank (by norm_num))⟫;
  r1 ← rkRk; frontier ← rkFrontier;
  rtPv ← l2; rtFrontier ← frontier;
  ⟪IsoRowTabW.program.rename (natBank (by norm_num))⟫;
  t2 ← rtRes; frontier ← rtFrontier;
  rkPm ← t2; rkBeta ← beta; rkHalf ← half; rkFrontier ← frontier;
  ⟪IsoRankW.program.rename (natBank (by norm_num))⟫;
  frontier ← rkFrontier; res ← l2; one ← #1; zero ← #0;
  if r1 < rkRk then [ flag ← one ] else [ flag ← zero ] ]

/-- The instruction bound, for a list of `n` vectors of length `k`, numerators and denominators
at most `2 ^ b`. -/
def time (n k b : ℕ) : ℕ :=
  IsoAppendW.time n + IsoRowTabW.time n k + IsoRowTabW.time (n + 1) k + IsoRankW.time n k b +
    IsoRankW.time (n + 1) k b + 50

/-- The cells allocated at the frontier. -/
def alloc (n k b : ℕ) : ℕ :=
  IsoAppendW.alloc n + IsoRowTabW.alloc n k + IsoRowTabW.alloc (n + 1) k +
    IsoRankW.alloc n k b + IsoRankW.alloc (n + 1) k b

set_option maxHeartbeats 1000000 in
/-- **The span test on the word RAM** (refines `inSpanB`). For `w ≥ 2`, a list `B` of vectors of
length `k` at `pl` (`VecListAt`) and a vector `c` of length `k` at `pc`, below the frontier `f`,
with numerators and denominators at most `2 ^ b`, the radix in `beta` and `w / 2` in `half`, the
program leaves in `flag` the value `0` if `inSpanB B c` (`c` lies in the span of `B`) and `1`
otherwise, and writes the list `B ++ [c]` at `f` (its address in `res`), within `time |B| k b`
instructions and `alloc |B| k b` cells. Memory below `f`, the radix, `half`, `pl` and `pc` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 141) {k : ℕ} {B : List (Vec k)} {c : Vec k}
    {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : VecListAt w x.mem (x.regs pl) B.get f) (hc : VecAt w x.mem (x.regs pc) c f)
    (hBb : ∀ v ∈ B, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hcb : ∀ j, (c j).num.natAbs ≤ 2 ^ b ∧ (c j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc B.length k b)) :
    ∃ y, ExecWithin w program x y (time B.length k b) ∧
      y.regs flag = (if inSpanB B c then 0 else 1) ∧ y.regs res = f ∧
      VecListAt w y.mem f (B ++ [c]).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc B.length k b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pl = x.regs pl ∧ y.regs pc = x.regs pc := by
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hpL] at hB ⊢
  rw [hpC] at hc ⊢
  have hlen2 : (B ++ [c]).length = B.length + 1 := by simp
  have htab1 := tab_bound (V := B.get) (get_bound hBb)
  have htab2 := tab_bound (V := (B ++ [c]).get) (get_bound (append_bound hBb hcb))
  unfold alloc at hfit ⊢
  unfold time
  unfold program
  -- the list `B ++ [c]`
  wram_exec [hpL, hpC, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoAppendW.exec (x₁.comap (natBank (k := 14) (n := 141) (by norm_num)))
    (L := B) (v := c) (f := f)
    (by show x₁.regs apFrontier = f; subst hx₁; wram_simp [hf])
    (by show VecListAt w x₁.mem (x₁.regs apPl) _ f; rw [em₁]; subst hx₁; wram_simp [hpL]
        exact hB)
    (by show VecAt w x₁.mem (x₁.regs apPv) _ f; rw [em₁]; subst hx₁; wram_simp [hpC]
        exact hc)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs apRes = f := hres₁
  have hF₁ : y₁.regs apFrontier = f + IsoAppendW.alloc B.length := hfr₁
  have hL₁' : VecListAt w y₁.mem f (B ++ [c]).get (f + IsoAppendW.alloc B.length) := hF₁ ▸ hL₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 141, 14 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 141, 128 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    obtain ⟨b₁, b₂, b₃, -⟩ := bank_ne hq
    rw [g₁ q (by omega)]; subst hx₁; wram_simp
  have k₁pl : y₁.regs pl = pL := by rw [k₁ pl (by decide), hpL]
  -- the first table and its rank
  wram_exec [hr₁, hF₁, k₁pl]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  set F₁ := f + IsoAppendW.alloc B.length with hF₁def
  wram_call (IsoRowTabW.exec (x₂.comap (natBank (k := 15) (n := 141) (by norm_num)))
    (V := B.get) (f := F₁)
    (by show x₂.regs rtFrontier = F₁; subst hx₂; wram_simp)
    (by show VecListAt w x₂.mem (x₂.regs rtPv) _ F₁; rw [em₂]; subst hx₂; wram_simp [k₁pl]
        exact Proj.vecListAt_mono (hB.mono_mem hm₁) (by omega))
    (hfit.of_le (by unfold IsoAppendW.alloc at hF₁def ⊢; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hT₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hr₂ : y₂.regs rtRes = F₁ := hres₂
  have hF₂ : y₂.regs rtFrontier = F₁ + IsoRowTabW.alloc B.length k := hfr₂
  have hT₂' : RatTableAt w y₂.mem F₁ (IsoMat.tab B.get) (F₁ + IsoRowTabW.alloc B.length k) :=
    hF₂ ▸ hT₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 141, 15 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 141, 128 ≤ q.val → q ≠ l2 → q ≠ frontier → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨b₁, b₂, -⟩ := bank_ne hq
      rw [g₂ q (by omega)]; subst hx₂; wram_simp
  have k₂β : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide) (by decide) (by decide), k₁ beta (by decide), hbeta]
  have k₂h : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide) (by decide) (by decide), k₁ half (by decide), hhalf]
  wram_exec [hr₂, hF₂, k₂β, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  set F₂ := F₁ + IsoRowTabW.alloc B.length k with hF₂def
  have hrk1 : IsoRankW.alloc (IsoMat.tab B.get).numRows (IsoMat.tab B.get).numCols b =
      IsoRankW.alloc B.length k b := rfl
  wram_call (IsoRankW.exec hw (x₃.comap (natBank (k := 128) (n := 141) (by norm_num)))
    (M := IsoMat.tab B.get) (b := b) (f := F₂)
    (by show x₃.regs rkBeta = radix w; subst hx₃; wram_simp [k₂β])
    (by show x₃.regs rkHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs rkFrontier = F₂; subst hx₃; wram_simp)
    (by show RatTableAt w x₃.mem (x₃.regs rkPm) _ F₂; rw [em₃]; subst hx₃; wram_simp [hr₂]
        exact hT₂')
    htab1 (by rw [hrk1]; exact hfit.of_le (by unfold IsoAppendW.alloc at hF₁def; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hrk₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  have hrk₃' : y₃.regs rkRk = ratRank (IsoMat.tab B.get) := hrk₃
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs rkFrontier = F := ⟨_, rfl⟩
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + IsoRankW.alloc B.length k b := by rw [← hrk1]; exact hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 141, 128 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have k₃ : ∀ q : Fin 141, 128 ≤ q.val → q ≠ t1 → q ≠ frontier → y₃.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, b₄, b₅, b₆, b₇⟩ := bank_ne hq
      rw [g₃ q hq]; subst hx₃; wram_simp
  have k₂l2 : y₂.regs l2 = f := by
    rw [g₂ l2 (by decide)]; subst hx₂; wram_simp [hr₁]
  have k₃l2 : y₃.regs l2 = f := by rw [k₃ l2 (by decide) (by decide) (by decide), k₂l2]
  have k₃β : y₃.regs beta = radix w := by
    rw [k₃ beta (by decide) (by decide) (by decide), k₂β]
  have k₃h : y₃.regs half = w / 2 := by
    rw [k₃ half (by decide) (by decide) (by decide), k₂h]
  -- the second table and its rank
  wram_exec [hrk₃', hF₃, k₃l2]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (IsoRowTabW.exec (x₄.comap (natBank (k := 15) (n := 141) (by norm_num)))
    (V := (B ++ [c]).get) (f := F₃)
    (by show x₄.regs rtFrontier = F₃; subst hx₄; wram_simp [hF₃])
    (by show VecListAt w x₄.mem (x₄.regs rtPv) _ F₃; rw [em₄]; subst hx₄; wram_simp [k₃l2]
        refine Proj.vecListAt_mono (hL₁'.mono_mem fun a ha => ?_) (by omega)
        rw [hm₃ a (by omega), hm₂ a (by omega)])
    (hfit.of_le (by rw [hlen2]; unfold IsoAppendW.alloc at hF₁def; omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨hres₅, hT₅, hfr₅, hmem₅, -⟩, hout₅⟩
  have hr₅ : y₅.regs rtRes = F₃ := hres₅
  have hF₅ : y₅.regs rtFrontier = F₃ + IsoRowTabW.alloc (B.length + 1) k := by
    rw [← hlen2]; exact hfr₅
  have hT₅' : RatTableAt w y₅.mem F₃ (IsoMat.tab (B ++ [c]).get)
      (F₃ + IsoRowTabW.alloc (B.length + 1) k) := hF₅ ▸ hT₅
  have hm₅ : ∀ a < F₃, y₅.mem a = y₃.mem a := fun a ha => by rw [hmem₅ a ha, em₄]
  have g₅ : ∀ q : Fin 141, 15 ≤ q.val → y₅.regs q = x₄.regs q := fun q hq =>
    hout₅ q (natBank_ne _ hq)
  have k₅ : ∀ q : Fin 141, 128 ≤ q.val → q ≠ r1 → q ≠ frontier → y₅.regs q = y₃.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨b₁, b₂, -⟩ := bank_ne hq
      rw [g₅ q (by omega)]; subst hx₄; wram_simp
  have k₅β : y₅.regs beta = radix w := by
    rw [k₅ beta (by decide) (by decide) (by decide), k₃β]
  have k₅h : y₅.regs half = w / 2 := by
    rw [k₅ half (by decide) (by decide) (by decide), k₃h]
  wram_exec [hr₅, hF₅, k₅β, k₅h]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  set F₅ := F₃ + IsoRowTabW.alloc (B.length + 1) k with hF₅def
  have hrk2 : IsoRankW.alloc (IsoMat.tab (B ++ [c]).get).numRows
      (IsoMat.tab (B ++ [c]).get).numCols b = IsoRankW.alloc (B.length + 1) k b := by
    simp [IsoMat.tab]
  have hrkt2 : IsoRankW.time (IsoMat.tab (B ++ [c]).get).numRows
      (IsoMat.tab (B ++ [c]).get).numCols b = IsoRankW.time (B.length + 1) k b := by
    simp [IsoMat.tab]
  have hrkt1 : IsoRankW.time (IsoMat.tab B.get).numRows (IsoMat.tab B.get).numCols b =
      IsoRankW.time B.length k b := rfl
  wram_call (IsoRankW.exec hw (x₆.comap (natBank (k := 128) (n := 141) (by norm_num)))
    (M := IsoMat.tab (B ++ [c]).get) (b := b) (f := F₅)
    (by show x₆.regs rkBeta = radix w; subst hx₆; wram_simp [k₅β])
    (by show x₆.regs rkHalf = w / 2; subst hx₆; wram_simp [k₅h])
    (by show x₆.regs rkFrontier = F₅; subst hx₆; wram_simp)
    (by show RatTableAt w x₆.mem (x₆.regs rkPm) _ F₅; rw [em₆]; subst hx₆; wram_simp [hr₅]
        exact hT₅')
    htab2 (by rw [hrk2]; exact hfit.of_le (by unfold IsoAppendW.alloc at hF₁def; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hrk₆, hlo₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  have hrk₆' : y₆.regs rkRk = ratRank (IsoMat.tab (B ++ [c]).get) := hrk₆
  obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs rkFrontier = F := ⟨_, rfl⟩
  have hlo₆' : F₅ ≤ F₆ := hF₆ ▸ hlo₆
  have hhi₆' : F₆ ≤ F₅ + IsoRankW.alloc (B.length + 1) k b := by
    rw [← hrk2]; exact hF₆ ▸ hhi₆
  have hm₆ : ∀ a < F₅, y₆.mem a = y₅.mem a := fun a ha => by rw [hmem₆ a ha, em₆]
  have g₆ : ∀ q : Fin 141, 128 ≤ q.val → y₆.regs q = x₆.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  have k₆ : ∀ q : Fin 141, 128 ≤ q.val → q ≠ t2 → q ≠ frontier → y₆.regs q = y₅.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, b₄, b₅, b₆, b₇⟩ := bank_ne hq
      rw [g₆ q hq]; subst hx₆; wram_simp
  have k₅r1 : y₅.regs r1 = ratRank (IsoMat.tab B.get) := by
    rw [g₅ r1 (by decide)]; subst hx₄; wram_simp [hrk₃']
  have k₆r1 : y₆.regs r1 = ratRank (IsoMat.tab B.get) := by
    rw [k₆ r1 (by decide) (by decide) (by decide), k₅r1]
  have k₆l2 : y₆.regs l2 = f := by
    rw [k₆ l2 (by decide) (by decide) (by decide), k₅ l2 (by decide) (by decide) (by decide),
      k₃l2]
  have k₆β : y₆.regs beta = radix w := by
    rw [k₆ beta (by decide) (by decide) (by decide), k₅β]
  have k₆h : y₆.regs half = w / 2 := by
    rw [k₆ half (by decide) (by decide) (by decide), k₅h]
  have k₆pl : y₆.regs pl = pL := by
    rw [k₆ pl (by decide) (by decide) (by decide), k₅ pl (by decide) (by decide) (by decide),
      k₃ pl (by decide) (by decide) (by decide), k₂ pl (by decide) (by decide) (by decide), k₁pl]
  have k₆pc : y₆.regs pc = pC := by
    rw [k₆ pc (by decide) (by decide) (by decide), k₅ pc (by decide) (by decide) (by decide),
      k₃ pc (by decide) (by decide) (by decide), k₂ pc (by decide) (by decide) (by decide),
      k₁ pc (by decide), hpC]
  have hflag := inSpanB_eq B c
  have h1 : Fits w 1 := hfit.of_le (by unfold IsoAppendW.alloc; omega)
  have ht3 : IsoRowTabW.time (B ++ [c]).length k = IsoRowTabW.time (B.length + 1) k := by
    rw [hlen2]
  have hmem_all : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
    rw [hm₆ a (by omega), hm₅ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  have hLfin : VecListAt w y₆.mem f (B ++ [c]).get F₆ := by
    refine Proj.vecListAt_mono (hL₁'.mono_mem fun a ha => ?_) (by omega)
    rw [hm₆ a (by omega), hm₅ a (by omega), hm₃ a (by omega), hm₂ a (by omega)]
  by_cases hlt : ratRank (IsoMat.tab B.get) < ratRank (IsoMat.tab (B ++ [c]).get)
  · have hlt' : y₆.regs r1 < y₆.regs rkRk := by rw [k₆r1, hrk₆']; exact hlt
    have hns : inSpanB B c = false := by rw [hflag]; simp [hlt]
    wram_exec [hlt', hF₆, k₆l2]
    refine ⟨by wram_simp; simp [hns], by wram_simp, by wram_simp; exact hLfin, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hmem_all a ha, by wram_simp [k₆β],
      by wram_simp [k₆h], by wram_simp [k₆pl], by wram_simp [k₆pc]⟩
  · have hlt' : ¬ y₆.regs r1 < y₆.regs rkRk := by rw [k₆r1, hrk₆']; exact hlt
    have hns : inSpanB B c = true := by rw [hflag]; simp [hlt]
    wram_exec [hlt', hF₆, k₆l2]
    refine ⟨by wram_simp; simp [hns], by wram_simp, by wram_simp; exact hLfin, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hmem_all a ha, by wram_simp [k₆β],
      by wram_simp [k₆h], by wram_simp [k₆pl], by wram_simp [k₆pc]⟩

/-- **The span test on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 141 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k : ℕ} {B : List (Vec k)} {c : Vec k} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hB : VecListAt w x.mem (x.regs (g pl)) B.get f)
    (hc : VecAt w x.mem (x.regs (g pc)) c f)
    (hBb : ∀ v ∈ B, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hcb : ∀ j, (c j).num.natAbs ≤ 2 ^ b ∧ (c j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc B.length k b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time B.length k b) ∧
      y.regs (g flag) = (if inSpanB B c then 0 else 1) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (B ++ [c]).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc B.length k b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pl) = x.regs (g pl) ∧ y.regs (g pc) = x.regs (g pc) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hB hc hBb hcb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end InSpanW

/-! ### Equality of spans -/

/-- The test on a prefix of one more element. -/
theorem all_take_succ_eq {α : Type*} (p : α → Bool) (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).all p = ((l.take i).all p && p l[i]) := by
  rw [List.take_add_one, List.all_append, List.getElem?_eq_getElem hi]
  simp

namespace SpanEqW

/-- The list of `InSpanW` (bank register `InSpanW.pl`). -/
abbrev isPl : Fin 158 := 128
/-- The vector of `InSpanW` (bank register `InSpanW.pc`). -/
abbrev isPc : Fin 158 := 129
/-- The radix of `InSpanW` (bank register `InSpanW.beta`). -/
abbrev isBeta : Fin 158 := 130
/-- The half width of `InSpanW` (bank register `InSpanW.half`). -/
abbrev isHalf : Fin 158 := 131
/-- The frontier of `InSpanW` (bank register `InSpanW.frontier`). -/
abbrev isFrontier : Fin 158 := 132
/-- The flag of `InSpanW` (bank register `InSpanW.flag`). -/
abbrev isFlag : Fin 158 := 134
/-- The address of the list `A` (preserved). -/
abbrev pa : Fin 158 := 141
/-- The address of the list `B` (preserved). -/
abbrev pb : Fin 158 := 142
/-- The radix (preserved). -/
abbrev beta : Fin 158 := 143
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 158 := 144
/-- The frontier (preserved: the tests reuse the cells above it). -/
abbrev frontier : Fin 158 := 145
/-- The result: `1` if the spans are equal, `0` otherwise. -/
abbrev flag : Fin 158 := 146
/-- The running conjunction. -/
abbrev ok : Fin 158 := 147
/-- The loop index. -/
abbrev ii : Fin 158 := 148
/-- The length of the current list. -/
abbrev nn : Fin 158 := 149
/-- Scratch. -/
abbrev t : Fin 158 := 150
/-- Constant one. -/
abbrev one : Fin 158 := 151
/-- Constant zero. -/
abbrev zero : Fin 158 := 152
/-- Constant two. -/
abbrev two : Fin 158 := 153
/-- The initial frontier, the start of every test. -/
abbrev base : Fin 158 := 154
/-- Scratch: the flag of the last test. -/
abbrev u : Fin 158 := 155
/-- The list whose vectors are tested. -/
abbrev src : Fin 158 := 156
/-- The list spanning the target. -/
abbrev tgt : Fin 158 := 157

/-- One vector: the span test of the vector `ii` of `src` against `tgt` (`InSpanW`, from the
initial frontier), and the conjunction. -/
def body : Code .standard 158 := ram[
  t ← src + two; t ← t + ii; t ← *t;
  isPl ← tgt; isPc ← t; isBeta ← beta; isHalf ← half; isFrontier ← base;
  ⟪InSpanW.program.rename (natBank (by norm_num))⟫;
  u ← isFlag; if u = one then [ ok ← zero ] else [ u ← u ];
  ii ← ii + one ]

/-- One pass: all vectors of `src`. -/
def pass : Code .standard 158 := ram[ nn ← *src; ii ← #0; while ii < nn do [ ⟪body⟫ ] ]

/-- **Equality of spans** (`spanEqB`): every vector of `A` lies in the span of `B`, and every
vector of `B` in the span of `A`. -/
def program : Code .standard 158 := ram[
  one ← #1; zero ← #0; two ← #2; ok ← #1; base ← frontier;
  src ← pa; tgt ← pb; ⟪pass⟫;
  src ← pb; tgt ← pa; ⟪pass⟫;
  flag ← ok ]

/-- The instruction bound, for lists of `nA` and `nB` vectors of length `k`, numerators and
denominators at most `2 ^ b`. -/
def time (nA nB k b : ℕ) : ℕ :=
  nA * (InSpanW.time nB k b + 17) + nB * (InSpanW.time nA k b + 17) + 20

/-- The cells used above the frontier (the tests reuse them; the frontier is unchanged). -/
def alloc (nA nB k b : ℕ) : ℕ := InSpanW.alloc nA k b + InSpanW.alloc nB k b

/-- The invariant of a pass after `i` vectors of `P` (tested against `Q`), from the state `x` at
its start, with the initial conjunction `o₀`. -/
def PInv (w : ℕ) (x : Data 158) {k : ℕ} (P Q : List (Vec k)) (pP pQ f : ℕ) (o₀ : Bool) (i : ℕ)
    (y : Data 158) : Prop :=
  y.regs src = pP ∧ y.regs tgt = pQ ∧ y.regs base = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs two = 2 ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs nn = P.length ∧
    y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs frontier = x.regs frontier ∧
    y.regs ok = (if (o₀ && (P.take i).all (inSpanB Q)) = true then 1 else 0) ∧
    ∀ a < f, y.mem a = x.mem a

/-- **One vector.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 158} {k : ℕ} {P Q : List (Vec k)}
    {pP pQ f b : ℕ} {o₀ : Bool}
    (hP : VecListAt w x.mem pP P.get f) (hQ : VecListAt w x.mem pQ Q.get f)
    (hPb : ∀ v ∈ P, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hQb : ∀ v ∈ Q, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + InSpanW.alloc Q.length k b)) (y : Data 158)
    (hy : PInv w x P Q pP pQ f o₀ (y.regs ii) y) (hlt : y.regs ii < P.length) :
    ∃ z, ExecWithin w body y z (InSpanW.time Q.length k b + 15) ∧
      PInv w x P Q pP pQ f o₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hsrc, htgt, hbase, hone, hzero, htwo, hbeta, hhalf, hnn, hpa, hpb, hfr, hok, hmem⟩ :=
    hy
  have hPf := hP.1
  have hfP : Fits w (pP + 2 + i) := hfit.of_le (by omega)
  have hfP2 : Fits w (pP + 2) := hfit.of_le (by omega)
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  have hvec : VecAt w y.mem (y.mem (pP + 2 + i)) (P.get ⟨i, hlt⟩) f :=
    (hP.mono_mem fun a ha => hmem a ha).2.2.2 ⟨i, hlt⟩
  unfold body
  wram_exec [hsrc, htwo, hi, htgt, hbeta, hhalf, hbase]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (InSpanW.exec hw (x₁.comap (natBank (k := 141) (n := 158) (by norm_num)))
    (B := Q) (c := P.get ⟨i, hlt⟩) (b := b) (f := f)
    (by show x₁.regs isBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs isHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs isFrontier = f; subst hx₁; wram_simp [hbase])
    (by show VecListAt w x₁.mem (x₁.regs isPl) _ f; rw [em₁]; subst hx₁; wram_simp [htgt]
        exact hQ.mono_mem fun a ha => hmem a ha)
    (by show VecAt w x₁.mem (x₁.regs isPc) _ f; rw [em₁]; subst hx₁; wram_simp [hsrc, htwo, hi]
        exact hvec)
    hQb (fun j => hPb _ (List.get_mem _ _) j) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, -, -, -, -, hmem₁, -, -, -, -⟩, hout₁⟩
  have hfl : y₁.regs isFlag = if inSpanB Q (P.get ⟨i, hlt⟩) then 0 else 1 := hflag₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁, hmem a ha]
  have g₁ : ∀ q : Fin 158, 141 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 158, 141 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq hqt => by
    rw [g₁ q hq]
    have n₁ : q ≠ isPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ isPc := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ isBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ isHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ isFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), hone]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide), hzero]
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), hi]
  have hall := all_take_succ_eq (inSpanB Q) P hlt
  have hget : P.get ⟨i, hlt⟩ = P[i] := rfl
  cases hc : inSpanB Q P[i] with
  | true =>
    rw [hget, hc] at hfl
    simp only [ite_true] at hfl
    wram_exec [hfl, y₁one, y₁ii]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ src (by decide) (by decide), hsrc]
    · wram_simp; rw [k₁ tgt (by decide) (by decide), htgt]
    · wram_simp; rw [k₁ base (by decide) (by decide), hbase]
    · wram_simp; exact y₁one
    · wram_simp; exact y₁zero
    · wram_simp; rw [k₁ two (by decide) (by decide), htwo]
    · wram_simp; rw [k₁ beta (by decide) (by decide), hbeta]
    · wram_simp; rw [k₁ half (by decide) (by decide), hhalf]
    · wram_simp; rw [k₁ nn (by decide) (by decide), hnn]
    · wram_simp; rw [k₁ pa (by decide) (by decide), hpa]
    · wram_simp; rw [k₁ pb (by decide) (by decide), hpb]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), hfr]
    · wram_simp; rw [k₁ ok (by decide) (by decide), hok, hall, hc, Bool.and_true]
    · wram_simp; exact hm₁ a ha
  | false =>
    rw [hget, hc] at hfl
    simp only [Bool.false_eq_true, ite_false] at hfl
    wram_exec [hfl, y₁one, y₁ii, y₁zero]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ src (by decide) (by decide), hsrc]
    · wram_simp; rw [k₁ tgt (by decide) (by decide), htgt]
    · wram_simp; rw [k₁ base (by decide) (by decide), hbase]
    · wram_simp; exact y₁one
    · wram_simp; exact y₁zero
    · wram_simp; rw [k₁ two (by decide) (by decide), htwo]
    · wram_simp; rw [k₁ beta (by decide) (by decide), hbeta]
    · wram_simp; rw [k₁ half (by decide) (by decide), hhalf]
    · wram_simp; rw [k₁ nn (by decide) (by decide), hnn]
    · wram_simp; rw [k₁ pa (by decide) (by decide), hpa]
    · wram_simp; rw [k₁ pb (by decide) (by decide), hpb]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), hfr]
    · wram_simp; rw [hall, hc, Bool.and_false]; simp
    · wram_simp; exact hm₁ a ha

/-- **One pass**: the conjunction of the span tests of the vectors of `P` against `Q`. -/
theorem pass_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 158) {k : ℕ} {P Q : List (Vec k)}
    {pP pQ f b : ℕ} {o₀ : Bool}
    (hsrc : x.regs src = pP) (htgt : x.regs tgt = pQ) (hbase : x.regs base = f)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (htwo : x.regs two = 2)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hok : x.regs ok = if o₀ = true then 1 else 0)
    (hP : VecListAt w x.mem pP P.get f) (hQ : VecListAt w x.mem pQ Q.get f)
    (hPb : ∀ v ∈ P, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hQb : ∀ v ∈ Q, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + InSpanW.alloc Q.length k b)) :
    ∃ y, ExecWithin w pass x y (P.length * (InSpanW.time Q.length k b + 17) + 4) ∧
      PInv w x P Q pP pQ f o₀ P.length y := by
  have hlen : x.mem pP = P.length := hP.2.1
  unfold pass
  wram_exec [hsrc, hlen]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : PInv w x P Q pP pQ f o₀ (x₀.regs ii) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨by wram_simp [hsrc], by wram_simp [htgt], by wram_simp [hbase], by wram_simp [hone],
      by wram_simp [hzero], by wram_simp [htwo], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [hsrc, hlen], by wram_simp, by wram_simp, by wram_simp, ?_,
      fun a _ => by wram_simp⟩
    wram_simp
    rw [hok, List.take_zero, List.all_nil, Bool.and_true]
  obtain ⟨y, hy, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := P.length)
    (body := body) (T := InSpanW.time Q.length k b + 15) (PInv w x P Q pP pQ f o₀)
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (fun y hy hlt => body_step hw (x := x) hP hQ hPb hQb hfit y hy hlt)
    (by rw [hx₀i]; exact Nat.zero_le _) hI₀
  rw [hx₀i, Nat.sub_zero] at hy
  exact WP.of_execWithin hy ⟨le_of_eq (by ring), hPy⟩

/-- **Equality of spans on the word RAM** (refines `spanEqB`). For `w ≥ 2`, lists `A` and `B` of
vectors of length `k` at `pa` and `pb` (`VecListAt`) below the frontier `f`, the radix in `beta`,
`w / 2` in `half`, numerators and denominators of the entries at most `2 ^ b`, and
`f + alloc |A| |B| k b` fitting a word, the program leaves in `flag` the value `1` if
`spanEqB A B` (the spans are equal) and `0` otherwise, within `time |A| |B| k b` instructions
(one `InSpanW` test per vector, all from the frontier `f`, which is unchanged). Memory below `f`,
the radix, `half`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 158) {k : ℕ} {A B : List (Vec k)} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hA : VecListAt w x.mem (x.regs pa) A.get f) (hB : VecListAt w x.mem (x.regs pb) B.get f)
    (hAb : ∀ v ∈ A, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hBb : ∀ v ∈ B, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc A.length B.length k b)) :
    ∃ y, ExecWithin w program x y (time A.length B.length k b) ∧
      y.regs flag = (if spanEqB A B then 1 else 0) ∧ y.regs frontier = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  rw [hpB] at hB ⊢
  have hal : alloc A.length B.length k b = InSpanW.alloc A.length k b + InSpanW.alloc B.length k b :=
    rfl
  have hfB : Fits w (f + InSpanW.alloc B.length k b) := hfit.of_le (by omega)
  have hfA : Fits w (f + InSpanW.alloc A.length k b) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec [hf, hpA, hpB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  obtain ⟨y₁, hy₁, hP₁⟩ := pass_exec hw x₁ (P := A) (Q := B) (pP := pA) (pQ := pB) (f := f)
    (b := b) (o₀ := true)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
    (by subst hx₁; wram_simp) (by rw [em₁]; exact hA) (by rw [em₁]; exact hB) hAb hBb hfB
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨h₁src, h₁tgt, h₁base, h₁one, h₁zero, h₁two, h₁beta, h₁half, -, h₁pa, h₁pb, h₁fr, h₁ok,
    h₁mem⟩ := hP₁
  have h₁pa' : y₁.regs pa = pA := by rw [h₁pa]; subst hx₁; wram_simp [hpA]
  have h₁pb' : y₁.regs pb = pB := by rw [h₁pb]; subst hx₁; wram_simp [hpB]
  have h₁fr' : y₁.regs frontier = f := by rw [h₁fr]; subst hx₁; wram_simp [hf]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [h₁mem a ha, em₁]
  rw [List.take_length, Bool.true_and] at h₁ok
  wram_exec [h₁pa', h₁pb']
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  obtain ⟨y₂, hy₂, hP₂⟩ := pass_exec hw x₂ (P := B) (Q := A) (pP := pB) (pQ := pA) (f := f)
    (b := b) (o₀ := A.all (inSpanB B))
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp [h₁base])
    (by subst hx₂; wram_simp [h₁one]) (by subst hx₂; wram_simp [h₁zero])
    (by subst hx₂; wram_simp [h₁two]) (by subst hx₂; wram_simp [h₁beta])
    (by subst hx₂; wram_simp [h₁half]) (by subst hx₂; wram_simp [h₁ok])
    (by rw [em₂]; exact hB.mono_mem hm₁) (by rw [em₂]; exact hA.mono_mem hm₁) hBb hAb hfA
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨-, -, -, -, -, -, h₂beta, h₂half, -, h₂pa, h₂pb, h₂fr, h₂ok, h₂mem⟩ := hP₂
  rw [List.take_length] at h₂ok
  have hok : y₂.regs ok = if spanEqB A B then 1 else 0 := h₂ok
  wram_exec [hok]
  refine ⟨by unfold time; omega, by wram_simp, ?_, fun a ha => ?_, by wram_simp [h₂beta],
    by wram_simp [h₂half], ?_, ?_⟩
  · wram_simp
    rw [h₂fr]; subst hx₂; wram_simp [h₁fr']
  · wram_simp
    rw [h₂mem a ha, em₂, hm₁ a ha]
  · wram_simp
    rw [h₂pa]; subst hx₂; wram_simp [h₁pa']
  · wram_simp
    rw [h₂pb]; subst hx₂; wram_simp [h₁pb']

/-- **Equality of spans on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 158 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k : ℕ} {A B : List (Vec k)} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hA : VecListAt w x.mem (x.regs (g pa)) A.get f)
    (hB : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hAb : ∀ v ∈ A, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hBb : ∀ v ∈ B, ∀ j, (v j).num.natAbs ≤ 2 ^ b ∧ (v j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc A.length B.length k b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A.length B.length k b) ∧
      y.regs (g flag) = (if spanEqB A B then 1 else 0) ∧ y.regs (g frontier) = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hA hB hAb hBb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SpanEqW

/-! ### Images of vectors -/

section VecActF

/-- A list of vectors given by a function on `Fin n`, read through `List.get`. -/
theorem vecListAt_get_iff {w : ℕ} {m : ℕ → ℕ} {p f n k : ℕ} {V : Fin n → Fin k → ℚ}
    {L : List (Fin k → ℚ)} (hn : L.length = n) (hV : ∀ i : Fin n, L.get (Fin.cast hn.symm i) = V i) :
    VecListAt w m p L.get f ↔ VecListAt w m p V f := by
  subst hn
  have : L.get = V := funext fun i => hV i
  rw [this]

/-- **The image of a vector as a combination of the columns**: `rm g *ᵥ v = Σ_k v_k • g_{·k}`. -/
theorem rm_mulVec_eq_sum {d : ℕ} (g : GL (Fin d) ℤ) (v : Vec d) :
    rm g *ᵥ v = ∑ k, v k • fun l : Fin d => ((g.1 l k : ℤ) : ℚ) := by
  funext l
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **`vecAct` as column combinations**, entry by entry. -/
theorem vecAct_get {d : ℕ} (g : GL (Fin d) ℤ) (vs : List (Vec d))
    (i : Fin vs.length) :
    (vecAct g vs).get (Fin.cast (List.length_map _).symm i) =
      ∑ k, vs.get i k • fun l : Fin d => ((g.1 l k : ℤ) : ℚ) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [vecAct, List.getElem_map, Fin.val_cast]
  exact rm_mulVec_eq_sum g _

/-- **Heights of the images**: entries of at most `β` bits give entries of at most `4 β d + 3`
bits. -/
theorem ratBits_rm_mulVec_le {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {g : GL (Fin d) ℤ} {v : Vec d} {β : ℕ}
    (hg : ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β) (hv : ∀ j, ratBits (v j) ≤ β) (l : Fin d) :
    ratBits ((rm g *ᵥ v) l) ≤ 4 * β * d + 3 := by
  rw [rm_mulVec_eq_sum]
  exact CosetOps.ratBits_sum_smul_le hw (fun j i => hg i j) hv l

end VecActF

namespace VecActW

/-- The bank of `ColsOfIntW`. -/
abbrev kbank : Fin 16 → Fin 127 := natBank (by norm_num)
/-- The bank of `ColCombW`. -/
abbrev mbank : Fin 119 → Fin 127 := natBank (by norm_num)
/-- The table of `ColsOfIntW` (bank register `ColsOfIntW.pu`). -/
abbrev kPu : Fin 127 := 0
/-- The frontier of `ColsOfIntW` (bank register `ColsOfIntW.frontier`). -/
abbrev kFrontier : Fin 127 := 1
/-- The result of `ColsOfIntW` (bank register `ColsOfIntW.res`). -/
abbrev kRes : Fin 127 := 2
/-- The vectors of `ColCombW` (bank register `ColCombW.pv`). -/
abbrev mPv : Fin 127 := 106
/-- The coefficient pointers of `ColCombW` (bank register `ColCombW.pm`). -/
abbrev mPm : Fin 127 := 107
/-- The number of combinations of `ColCombW` (bank register `ColCombW.ne`). -/
abbrev mNe : Fin 127 := 108
/-- The radix of `ColCombW` (bank register `ColCombW.beta`). -/
abbrev mBeta : Fin 127 := 109
/-- The half width of `ColCombW` (bank register `ColCombW.half`). -/
abbrev mHalf : Fin 127 := 110
/-- The frontier of `ColCombW` (bank register `ColCombW.frontier`). -/
abbrev mFrontier : Fin 127 := 111
/-- The result of `ColCombW` (bank register `ColCombW.res`). -/
abbrev mRes : Fin 127 := 112
/-- The address of the list of vectors (`VecListAt`; preserved). -/
abbrev pv : Fin 127 := 119
/-- The address of the table of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 127 := 120
/-- The radix (preserved). -/
abbrev beta : Fin 127 := 121
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 127 := 122
/-- The frontier. -/
abbrev frontier : Fin 127 := 123
/-- The result: the address of the list of images (`VecListAt`). -/
abbrev res : Fin 127 := 124
/-- Scratch. -/
abbrev t : Fin 127 := 125
/-- Scratch. -/
abbrev u : Fin 127 := 126

/-- **The images `rm g *ᵥ v` of a list of vectors** (`vecAct g vs`): the columns of `g` as
rational vectors (`ColsOfIntW`), then the combinations with the coefficient vectors `vs`
(`ColCombW`, the pointer array of the list `vs`). -/
def program : Code .standard 127 := ram[
  kPu ← pg; kFrontier ← frontier; ⟪ColsOfIntW.program.rename kbank⟫; t ← kRes;
  frontier ← kFrontier; mNe ← *pv; u ← #2; mPm ← pv + u; mPv ← t;
  mBeta ← beta; mHalf ← half; mFrontier ← frontier; ⟪ColCombW.program.rename mbank⟫;
  res ← mRes; frontier ← mFrontier ]

/-- The instruction bound, for dimension `d`, `n` vectors and entries of at most `β` bits. -/
def time (d n β : ℕ) : ℕ := ColsOfIntW.time d + ColCombW.time n d d β + 20

/-- The cells allocated. -/
def alloc (d n β : ℕ) : ℕ := ColsOfIntW.alloc d + ColCombW.alloc n d d β

/-- **The images of a list of vectors on the word RAM** (refines `vecAct`). For `w ≥ 2`, a list
`vs` of vectors of length `d` at `pv` (`VecListAt`) and the table of `g ∈ GL_d(ℤ)` at `pg`
(`IntMatTableAt`), below the frontier `f`, the radix in `beta`, `w / 2` in `half`, the entries of
`vs` and of `g` (as rationals) of at most `β` bits, and `f + alloc d |vs| β` fitting a word, the
program writes the list `vecAct g vs` (`VecListAt`, in `[f, frontier)`) and leaves its address in
`res`, within `time d |vs| β` instructions. Memory below `f` and the registers `beta`, `half`,
`pv`, `pg` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {d : ℕ} {vs : List (Vec d)}
    {g : GL (Fin d) ℤ} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hvs : VecListAt w x.mem (x.regs pv) vs.get f) (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hvb : ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β) (hgb : ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hfit : Fits w (f + alloc d vs.length β)) :
    ∃ y, ExecWithin w program x y (time d vs.length β) ∧ f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (vecAct g vs).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d vs.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv ∧ y.regs pg = x.regs pg := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpV] at hvs ⊢
  obtain ⟨hp1, hn, hk, hvv⟩ := hvs
  have hal : alloc d vs.length β = ColsOfIntW.alloc d + ColCombW.alloc vs.length d d β := rfl
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hpv2 : Fits w (pV + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r' : Fin 127, 119 ≤ r'.val → x₁.regs r' = x.regs r' := by
    intro r' hr'
    have n₁ : r' ≠ kPu := RatVec.fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ kFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (ColsOfIntW.exec hw (x₁.comap kbank) (M := g.1) (f := f)
    (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
    (by show IntMatTableAt w x₁.mem (x₁.regs kPu) g.1 f
        rw [em₁, show x₁.regs kPu = x.regs pg by subst hx₁; wram_simp]; exact hg)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hcols₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs kRes = f := hres₁
  have hfr₁' : y₁.regs kFrontier = f + ColsOfIntW.alloc d := hfr₁
  have k₁ : ∀ r' : Fin 127, 119 ≤ r'.val → y₁.regs r' = x.regs r' :=
    fun r' hr' => by rw [hout₁ r' (natBank_ne _ (by omega)), g₁ r' hr']
  have hy₁pv : y₁.regs pv = pV := by rw [k₁ pv (by decide), hpV]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hrd₁ : y₁.mem pV = vs.length := by rw [hm₁ _ (by omega), hn]
  wram_exec [hres₁', hfr₁', hy₁pv, hrd₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r' : Fin 127, 119 ≤ r'.val → r' ≠ t → r' ≠ u → r' ≠ frontier →
      x₂.regs r' = y₁.regs r' := by
    intro r' hr' h₁ h₂ h₃
    have n₁ : r' ≠ mPv := RatVec.fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ mPm := RatVec.fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ mNe := RatVec.fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ mBeta := RatVec.fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ mHalf := RatVec.fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ mFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₂; wram_simp
  have hcolsF : VecListAt w x₂.mem f (fun i l : Fin d => ((g.1 l i : ℤ) : ℚ))
      (f + ColsOfIntW.alloc d) := by rw [em₂]; exact hfr₁ ▸ hcols₁
  wram_call (ColCombW.exec hw (x₂.comap mbank) (V := fun i l : Fin d => ((g.1 l i : ℤ) : ℚ))
    (c := vs.get) (f := f + ColsOfIntW.alloc d) (β := β)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp [k₁ beta (by decide), hbeta])
    (by show x₂.regs mHalf = w / 2; subst hx₂; wram_simp [k₁ half (by decide), hhalf])
    (by show x₂.regs mFrontier = _; subst hx₂; wram_simp)
    (by show x₂.regs mNe = vs.length; subst hx₂; wram_simp)
    (by show VecListAt w x₂.mem (x₂.regs mPv) _ _
        rw [show x₂.regs mPv = f by subst hx₂; wram_simp]; exact hcolsF)
    (by show x₂.regs mPm + vs.length ≤ _
        rw [show x₂.regs mPm = pV + 2 by subst hx₂; wram_simp]; omega)
    (fun i => by
      show VecAt w x₂.mem (x₂.mem (x₂.regs mPm + i)) _ _
      rw [show x₂.regs mPm = pV + 2 by subst hx₂; wram_simp, em₂,
        hm₁ _ (by have := i.2; omega)]
      exact RatVec.vecAt_mono ((hvv i).mono_mem hm₁) (by omega))
    (fun k j => hgb j k) (fun i k => hvb _ (List.get_mem _ _) k) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hV₂, -, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = f + ColsOfIntW.alloc d := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have k₂ : ∀ r' : Fin 127, 119 ≤ r'.val → r' ≠ t → r' ≠ u → r' ≠ frontier →
      y₂.regs r' = x.regs r' := fun r' hr' h₁ h₂ h₃ => by
    rw [hout₂ r' (natBank_ne _ (by omega)), g₂ r' hr' h₁ h₂ h₃, k₁ r' hr']
  have hV₂' : VecListAt w y₂.mem (f + ColsOfIntW.alloc d)
      (fun i => ∑ k, vs.get i k • fun l : Fin d => ((g.1 l k : ℤ) : ℚ)) F₂ := hF₂ ▸ hV₂
  have hlo₂ : f + ColsOfIntW.alloc d ≤ F₂ := by have := hV₂'.1; omega
  wram_exec [hres₂', hF₂]
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; omega, ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact (vecListAt_get_iff (List.length_map _) (vecAct_get g vs)).2 hV₂'
  · wram_simp
    have hhi₂' : F₂ ≤ f + ColsOfIntW.alloc d + ColCombW.alloc vs.length d d β := hF₂ ▸ hhi₂
    rw [hal]
    omega
  · wram_simp
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [k₂ pv (by decide) (by decide) (by decide) (by decide), hpV]
  · wram_simp; rw [k₂ pg (by decide) (by decide) (by decide) (by decide)]

/-- **The images of a list of vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 127 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {vs : List (Vec d)} {g : GL (Fin d) ℤ} {f β : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hvs : VecListAt w x.mem (x.regs (gr pv)) vs.get f)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hvb : ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β) (hgb : ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hfit : Fits w (f + alloc d vs.length β)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time d vs.length β) ∧ f ≤ y.regs (gr res) ∧
      VecListAt w y.mem (y.regs (gr res)) (vecAct g vs).get (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc d vs.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      y.regs (gr pv) = x.regs (gr pv) ∧ y.regs (gr pg) = x.regs (gr pg) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hbeta hhalf hf hvs hg hvb hgb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end VecActW

/-! ### Values of a matrix on a list of vectors (`resVec`) -/

section ResVecF

/-- **The entries of `resVec`**: the entry `j d + c` is the entry `c` of `X *ᵥ Tb[j]`. -/
theorem resVec_apply {d : ℕ} (Tb : List (Vec d)) (X : Mat d) {j c : ℕ} (hj : j < Tb.length)
    (hc : c < d) (h : j * d + c < Tb.length * d) :
    resVec Tb X ⟨j * d + c, h⟩ = (X *ᵥ Tb.get ⟨j, hj⟩) ⟨c, hc⟩ := by
  obtain ⟨h₁, h₂⟩ := IsoMat.div_mod_idx (D := d) (a := j) hc
  unfold resVec
  rw [finProdFinEquiv_symm_apply]
  have e₁ : Fin.divNat (⟨j * d + c, h⟩ : Fin (Tb.length * d)) = ⟨j, hj⟩ :=
    Fin.ext (by rw [Fin.coe_divNat]; exact h₁)
  have e₂ : Fin.modNat (⟨j * d + c, h⟩ : Fin (Tb.length * d)) = ⟨c, hc⟩ :=
    Fin.ext (by rw [Fin.coe_modNat]; exact h₂)
  rw [e₁, e₂]

/-- The index `j d + c` is below `n d`. -/
theorem idx_lt_mul {n d j c : ℕ} (hj : j < n) (hc : c < d) : j * d + c < n * d := by
  have : j * d + c < (j + 1) * d := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hj)

/-- **Heights of the values**: entries of at most `β` bits and `ℓ` digits give values of at most
`4 β d + 3` bits and `(4 ℓ + 1) d + 2` digits. -/
theorem sizes_mulVec {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {X : Mat d} {v : Vec d} {β ℓ : ℕ}
    (hXb : ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hvb : ∀ j, ratBits (v j) ≤ β) (hvd : ∀ j, ratDigits w (v j) ≤ ℓ) (i : Fin d) :
    ratBits ((X *ᵥ v) i) ≤ 4 * β * d + 3 ∧ ratDigits w ((X *ᵥ v) i) ≤ (4 * ℓ + 1) * d + 2 := by
  have h := RatVec.sizes_dotPrefix hw (le_refl d) (u := fun k => X i k) (v := v)
    (fun k => hXb i k) (fun k => hXd i k) hvb hvd
  rw [RatVec.dotPrefix_full] at h
  exact h

end ResVecF

namespace ResVecW

open RatVec

/-- The first pointer array of `RatDot.core` (bank register `RatDot.pa`). -/
abbrev cPa : Fin 107 := 77
/-- The second pointer array of `RatDot.core` (bank register `RatDot.pb`). -/
abbrev cPb : Fin 107 := 78
/-- The length of `RatDot.core` (bank register `RatDot.len`). -/
abbrev cLen : Fin 107 := 79
/-- The radix of `RatDot.core` (bank register `RatDot.beta`). -/
abbrev cBeta : Fin 107 := 80
/-- The half width of `RatDot.core` (bank register `RatDot.half`). -/
abbrev cHalf : Fin 107 := 81
/-- The frontier of `RatDot.core` (bank register `RatDot.frontier`). -/
abbrev cFrontier : Fin 107 := 82
/-- The result of `RatDot.core` (bank register `RatDot.res`). -/
abbrev cRes : Fin 107 := 83
/-- The flattened matrix `X` (`VecAt` of `flatEquiv d X`; preserved). -/
abbrev pm : Fin 107 := 90
/-- The list `Tb` (`VecListAt`; preserved). -/
abbrev ptb : Fin 107 := 91
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 107 := 92
/-- The radix (preserved). -/
abbrev beta : Fin 107 := 93
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 107 := 94
/-- The frontier. -/
abbrev frontier : Fin 107 := 95
/-- The result: the address of the vector `resVec Tb X`, the initial frontier. -/
abbrev res : Fin 107 := 96
/-- Constant one. -/
abbrev one : Fin 107 := 97
/-- Constant two. -/
abbrev two : Fin 107 := 98
/-- The index `j` of the current vector of `Tb`. -/
abbrev jj : Fin 107 := 99
/-- The number of vectors of `Tb`. -/
abbrev nt : Fin 107 := 100
/-- The row index `c`. -/
abbrev cc : Fin 107 := 101
/-- The pointer array of the row `c` of `X`. -/
abbrev row : Fin 107 := 102
/-- The pointer cell of the next entry of the result. -/
abbrev out : Fin 107 := 103
/-- The address of the vector `Tb[j]`. -/
abbrev tp : Fin 107 := 104
/-- Scratch. -/
abbrev t : Fin 107 := 105
/-- The length `|Tb| d` of the result. -/
abbrev len : Fin 107 := 106

/-- One entry: the dot product of the row `c` of `X` with `Tb[j]` (`RatDot.core`), whose address
goes into the next pointer cell of the result. -/
def inner : Code .standard 107 := ram[
  cPa ← row; cPb ← tp; cLen ← dd; cBeta ← beta; cHalf ← half; cFrontier ← frontier;
  ⟪RatDot.core.rename (natBank (by norm_num))⟫;
  t ← cRes; *out ← t; frontier ← cFrontier;
  row ← row + dd; out ← out + one; cc ← cc + one ]

/-- One vector `Tb[j]`: the `d` entries of `X *ᵥ Tb[j]`. -/
def outer : Code .standard 107 := ram[
  t ← ptb + two; t ← t + jj; tp ← *t; cc ← #0; row ← pm;
  while cc < dd do [ ⟪inner⟫ ];
  jj ← jj + one ]

/-- **The values `X *ᵥ t` for `t ∈ Tb`, concatenated** (`resVec Tb X`): reserve the length cell
and the `|Tb| d` pointer cells of the result at the frontier, then the entries. -/
def program : Code .standard 107 := ram[
  one ← #1; two ← #2; nt ← *ptb; len ← nt * dd;
  res ← frontier; *res ← len; t ← len + one; frontier ← frontier + t;
  out ← res + one; jj ← #0;
  while jj < nt do [ ⟪outer⟫ ] ]

/-- The instruction bound, for `n` vectors of length `d`, entries of at most `β` bits and `ℓ`
digits. -/
def time (n d β ℓ : ℕ) : ℕ := n * (d * (RatDot.coreTime d β ℓ + 14) + 10) + 14

/-- The cells allocated: the result and its `n d` dot products. -/
def alloc (n d β ℓ : ℕ) : ℕ := n * d + 1 + n * d * RatDot.alloc d β ℓ

/-- The facts on the entry `k` of the result after the entries below `K` have been written. -/
def Entries (w : ℕ) {d : ℕ} (Tb : List (Vec d)) (X : Mat d) (f K F : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ k : Fin (Tb.length * d), (k : ℕ) < K → f + Tb.length * d + 1 ≤ m (f + 1 + k) ∧
    m (f + 1 + k) + 2 ≤ m (m (f + 1 + k)) ∧ m (f + 1 + k) + 2 ≤ m (m (f + 1 + k) + 1) ∧
    RatAt w m (m (f + 1 + k)) (resVec Tb X k) F

/-- The invariant of the entry loop for `Tb[j]` after `c` rows, from the data `x` at the start of
the program, for the initial frontier `f` and the cells `A` of one dot product. -/
def InvI (w : ℕ) (x : Data 107) {d : ℕ} (Tb : List (Vec d)) (X : Mat d) (f A j c : ℕ)
    (y : Data 107) : Prop :=
  y.regs pm = x.regs pm ∧ y.regs ptb = x.regs ptb ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs nt = Tb.length ∧ y.regs jj = j ∧ y.regs tp = x.mem (x.regs ptb + 2 + j) ∧
    y.regs row = x.regs pm + c * d ∧ y.regs out = f + 1 + (j * d + c) ∧
    f + Tb.length * d + 1 ≤ y.regs frontier ∧
    y.regs frontier ≤ f + Tb.length * d + 1 + (j * d + c) * A ∧ y.mem f = Tb.length * d ∧
    Entries w Tb X f (j * d + c) (y.regs frontier) y.mem ∧ (∀ a < f, y.mem a = x.mem a)

/-- The invariant of the vector loop after `j` vectors. -/
def InvO (w : ℕ) (x : Data 107) {d : ℕ} (Tb : List (Vec d)) (X : Mat d) (f A j : ℕ)
    (y : Data 107) : Prop :=
  y.regs pm = x.regs pm ∧ y.regs ptb = x.regs ptb ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs nt = Tb.length ∧ y.regs jj = j ∧ y.regs out = f + 1 + j * d ∧
    f + Tb.length * d + 1 ≤ y.regs frontier ∧
    y.regs frontier ≤ f + Tb.length * d + 1 + j * d * A ∧ y.mem f = Tb.length * d ∧
    Entries w Tb X f (j * d) (y.regs frontier) y.mem ∧ (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- **One entry.** -/
theorem inner_step {w : ℕ} (hw : 2 ≤ w) (x : Data 107) {d : ℕ} {Tb : List (Vec d)} {X : Mat d}
    {f β ℓ j : ℕ} (hj : j < Tb.length)
    (hX : VecAt w x.mem (x.regs pm) (flatEquiv d X) f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) (y : Data 107)
    (hy : InvI w x Tb X f (RatDot.alloc d β ℓ) j (y.regs cc) y) (hlt : y.regs cc < d) :
    ∃ z, ExecWithin w inner y z (RatDot.coreTime d β ℓ + 12) ∧
      InvI w x Tb X f (RatDot.alloc d β ℓ) j (y.regs cc + 1) z ∧ z.regs cc = y.regs cc + 1 := by
  obtain ⟨c, hc⟩ : ∃ c, y.regs cc = c := ⟨_, rfl⟩
  rw [hc] at hy hlt ⊢
  obtain ⟨g_pm, g_ptb, g_dd, g_beta, g_half, g_res, g_one, g_two, g_nt, g_jj, g_tp, g_row, g_out,
    hF0, hF, hk, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  rw [hpM] at hX g_pm g_row
  rw [hpT] at hTb g_ptb g_tp
  set N := Tb.length * d with hN
  have hkN : j * d + c < N := idx_lt_mul hj hlt
  have hrow := ((ptrsAt_flat_row hX ⟨c, hlt⟩).mono_mem hmem).mono (show f ≤ F by omega)
  have hvecT : VecAt w x.mem (x.mem (pT + 2 + j)) (Tb.get ⟨j, hj⟩) f := hTb.2.2.2 ⟨j, hj⟩
  have hvec := ((ptrsAt_of_vecAt hvecT).mono_mem hmem).mono (show f ≤ F by omega)
  have hal : alloc Tb.length d β ℓ = N + 1 + N * RatDot.alloc d β ℓ := rfl
  have hjA : (j * d + (c + 1)) * RatDot.alloc d β ℓ ≤ N * RatDot.alloc d β ℓ :=
    Nat.mul_le_mul_right _ (by omega)
  have hsA : (j * d + (c + 1)) * RatDot.alloc d β ℓ =
      (j * d + c) * RatDot.alloc d β ℓ + RatDot.alloc d β ℓ := by ring
  have hcd : (c + 1) * d ≤ d * d := Nat.mul_le_mul_right _ hlt
  have hsc : (c + 1) * d = c * d + d := Nat.succ_mul _ _
  have hpk : pM + d * d < f := hX.1
  unfold inner
  wram_exec [g_row, g_tp, g_dd, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs cPa = pM + c * d := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = x.mem (pT + 2 + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs cLen = d := by subst hx₁; wram_simp
  have e₄ : x₁.regs cBeta = radix w := by subst hx₁; wram_simp
  have e₅ : x₁.regs cHalf = w / 2 := by subst hx₁; wram_simp
  have e₆ : x₁.regs cFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 107, 90 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ cPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ cPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ cLen := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ cBeta := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ cHalf := fin_ne_of_lt hr (by decide)
    have n₆ : r ≠ cFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (RatDot.core_exec hw (x₁.comap (natBank (k := 90) (n := 107) (by norm_num)))
    (u := fun k => X ⟨c, hlt⟩ k) (v := Tb.get ⟨j, hj⟩) (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆ e₃
    (by show PtrsAt w x₁.mem (x₁.regs cPa) _ F; rw [e₁, em₁]; exact hrow)
    (by show PtrsAt w x₁.mem (x₁.regs cPb) _ F; rw [e₂, em₁]; exact hvec)
    (fun i => hXb _ i) (fun i => hXd _ i) (fun i => hTbb _ (List.get_mem _ _) i)
    (fun i => hTbd _ (List.get_mem _ _) i) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs cFrontier = F' := ⟨_, rfl⟩
  have hval : resVec Tb X ⟨j * d + c, hkN⟩ = (fun k => X ⟨c, hlt⟩ k) ⬝ᵥ Tb.get ⟨j, hj⟩ :=
    resVec_apply Tb X hj hlt hkN
  have hR₁' : RatAt w y₁.mem F (resVec Tb X ⟨j * d + c, hkN⟩) F₁ := by
    rw [hval]; exact hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatDot.alloc d β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ r : Fin 107, 90 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr]
  have y₁out : y₁.regs out = f + 1 + (j * d + c) := by rw [k₁ out (by decide), g_out]
  have y₁row : y₁.regs row = pM + c * d := by rw [k₁ row (by decide), g_row]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide), g_dd]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), g_one]
  have y₁cc : y₁.regs cc = c := by rw [k₁ cc (by decide), hc]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (f + 1 + (j * d + c) + 1) := hfit.of_le (by omega)
  have hfr : Fits w (pM + c * d + d) := hfit.of_le (by omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, hF₁, y₁row, y₁dd, y₁one, y₁cc]
  unfold InvI
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₁ pm (by decide), g_pm, hpM]
  · wram_simp; rw [k₁ ptb (by decide), g_ptb, hpT]
  · wram_simp; exact y₁dd
  · wram_simp; rw [k₁ beta (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide), g_half]
  · wram_simp; rw [k₁ res (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₁ two (by decide), g_two]
  · wram_simp; rw [k₁ nt (by decide), g_nt]
  · wram_simp; rw [k₁ jj (by decide), g_jj]
  · wram_simp; rw [k₁ tp (by decide), g_tp, hpT]
  · wram_simp; rw [hpM]; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk]
  · by_cases hij : (i : ℕ) = j * d + c
    · have hi' : i = ⟨j * d + c, hkN⟩ := Fin.ext hij
      subst hi'
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have hi' : (i : ℕ) < j * d + c := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP := h₄.1
      have r₀ : y₁.mem (f + 1 + i) = y.mem (f + 1 + i) := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 1 + i)) = y.mem (y.mem (f + 1 + i)) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 1 + i) + 1) = y.mem (y.mem (f + 1 + i) + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      refine ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

set_option maxHeartbeats 1000000 in
/-- **One vector** `Tb[j]`: the `d` entries of `X *ᵥ Tb[j]`. -/
theorem outer_step {w : ℕ} (hw : 2 ≤ w) (x : Data 107) {d : ℕ} {Tb : List (Vec d)} {X : Mat d}
    {f β ℓ : ℕ}
    (hX : VecAt w x.mem (x.regs pm) (flatEquiv d X) f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) (y : Data 107)
    (hy : InvO w x Tb X f (RatDot.alloc d β ℓ) (y.regs jj) y) (hlt : y.regs jj < Tb.length) :
    ∃ z, ExecWithin w outer y z (d * (RatDot.coreTime d β ℓ + 14) + 8) ∧
      InvO w x Tb X f (RatDot.alloc d β ℓ) (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pm, g_ptb, g_dd, g_beta, g_half, g_res, g_one, g_two, g_nt, g_jj, g_out, hF0, hF, hk,
    hent, hmem⟩ := hy
  have hTbf := hTb.1
  have hal : alloc Tb.length d β ℓ =
      Tb.length * d + 1 + Tb.length * d * RatDot.alloc d β ℓ := rfl
  have hjN : j * d + d ≤ Tb.length * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
    rwa [Nat.succ_mul] at this
  have hfp : Fits w (x.regs ptb + 2 + j) := hfit.of_le (by omega)
  have hfp2 : Fits w (x.regs ptb + 2) := hfit.of_le (by omega)
  have hrd : y.mem (x.regs ptb + 2 + j) = x.mem (x.regs ptb + 2 + j) := hmem _ (by omega)
  unfold outer
  wram_exec [g_ptb, g_two, hj, hrd, g_pm]
  refine WP.name fun y₀ hy₀ => ?_
  have hy₀c : y₀.regs cc = 0 := by subst hy₀; wram_simp
  have hI₀ : InvI w x Tb X f (RatDot.alloc d β ℓ) j (y₀.regs cc) y₀ := by
    rw [hy₀c]
    subst hy₀
    refine ⟨by wram_simp [g_pm], by wram_simp [g_ptb], by wram_simp [g_dd],
      by wram_simp [g_beta], by wram_simp [g_half], by wram_simp [g_res], by wram_simp [g_one],
      by wram_simp [g_two], by wram_simp [g_nt], by wram_simp [g_jj], by wram_simp,
      by wram_simp [g_pm]; simp, by wram_simp [g_out], by wram_simp; omega, ?_, by wram_simp [hk],
      ?_, fun a ha => by wram_simp [hmem a ha]⟩
    · wram_simp
      have : j * d * RatDot.alloc d β ℓ = (j * d + 0) * RatDot.alloc d β ℓ := by rw [Nat.add_zero]
      omega
    · wram_simp
      simpa using hent
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := cc) (limit := dd) (N := d)
    (body := inner) (T := RatDot.coreTime d β ℓ + 12)
    (InvI w x Tb X f (RatDot.alloc d β ℓ) j) (fun y hy => hy.2.2.1)
    (fun y hy hlt' => inner_step hw x hlt hX hTb hXb hXd hTbb hTbd hfit y hy hlt')
    (by rw [hy₀c]; exact Nat.zero_le _) hI₀
  rw [hy₀c, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨h_pm, h_ptb, h_dd, h_beta, h_half, h_res, h_one, h_two, h_nt, h_jj, -, -, h_out, hF0',
    hF', hk', hent', hmem'⟩ := hI₁
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [h_jj, h_one]
  have hjd : (j + 1) * d = j * d + d := Nat.succ_mul _ _
  have e14 : d * (RatDot.coreTime d β ℓ + 12 + 2) = d * (RatDot.coreTime d β ℓ + 14) := by ring
  refine ⟨by omega, ⟨by wram_simp [h_pm], by wram_simp [h_ptb], by wram_simp [h_dd],
    by wram_simp [h_beta], by wram_simp [h_half], by wram_simp [h_res], by wram_simp [h_one],
    by wram_simp [h_two], by wram_simp [h_nt], by wram_simp, ?_, by wram_simp; omega, ?_,
    by wram_simp [hk'], ?_, fun a ha => by wram_simp [hmem' a ha]⟩, by wram_simp⟩
  · wram_simp; rw [h_out, hjd]
  · wram_simp; rw [hjd]; exact hF'
  · wram_simp; rw [hjd]; exact hent'

/-- **The values of a matrix on a list of vectors on the word RAM** (refines `resVec`). For
`w ≥ 2`, a `d × d` matrix `X` flattened at `pm` (`VecAt` of `flatEquiv d X`) and a list `Tb` of
vectors of length `d` at `ptb` (`VecListAt`), below the frontier `f`, `d` in `dd`, the radix in
`beta`, `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and
`f + alloc |Tb| d β ℓ` fitting a word, the program writes the vector `resVec Tb X` (the values
`X *ᵥ t` for `t ∈ Tb`, concatenated) at `f` (`VecAt`: the length cell, the pointer cells, and the
entries at or above `f + |Tb| d + 1`, each with its two pointers above it), leaves `f` in `res`
and advances the frontier past it, within `time |Tb| d β ℓ` instructions. Memory below `f` and
the registers `beta`, `half`, `pm`, `ptb`, `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 107) {d : ℕ} {Tb : List (Vec d)} {X : Mat d}
    {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hX : VecAt w x.mem (x.regs pm) (flatEquiv d X) f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) :
    ∃ y, ExecWithin w program x y (time Tb.length d β ℓ) ∧ y.regs res = f ∧
      VecAt w y.mem f (resVec Tb X) (y.regs frontier) ∧
      (∀ i : Fin (Tb.length * d), f + Tb.length * d + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      f + Tb.length * d + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Tb.length d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs ptb = x.regs ptb ∧ y.regs dd = d := by
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  have hTb' := hTb
  rw [hpT] at hTb'
  obtain ⟨hpn, hn, -, -⟩ := hTb'
  have hal : alloc Tb.length d β ℓ =
      Tb.length * d + 1 + Tb.length * d * RatDot.alloc d β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfk : Fits w (f + (Tb.length * d + 1)) := hfit.of_le (by omega)
  have hk1 : Fits w (Tb.length * d + 1) := hfit.of_le (by omega)
  have hk0 : Fits w (Tb.length * d) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpT, hn, hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀j : x₀.regs jj = 0 := by subst hx₀; wram_simp
  have hx₀P : InvO w x Tb X f (RatDot.alloc d β ℓ) (x₀.regs jj) x₀ := by
    rw [hx₀j]
    unfold InvO
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hdd],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hpT, hn], by subst hx₀; wram_simp, by subst hx₀; wram_simp; simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      fun i hi => absurd hi (by simp), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := jj) (limit := nt)
    (N := Tb.length) (body := outer) (T := d * (RatDot.coreTime d β ℓ + 14) + 8)
    (InvO w x Tb X f (RatDot.alloc d β ℓ)) (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (fun y hy hlt => outer_step hw x hX hTb hXb hXd hTbb hTbd hfit y hy hlt)
    (by rw [hx₀j]; exact Nat.zero_le _) hx₀P
  rw [hx₀j, Nat.sub_zero] at hrun
  obtain ⟨g_pm, g_ptb, g_dd, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : Tb.length * (d * (RatDot.coreTime d β ℓ + 14) + 8 + 2) + 2 + 10 ≤
      time Tb.length d β ℓ := by unfold time; nlinarith
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk, fun i => ?_⟩,
    fun i => ?_, hF0, ?_, hmem, g_beta, g_half, g_pm, g_ptb, g_dd⟩
  · exact (hent i i.2).2.2.2
  · exact ⟨(hent i i.2).1, (hent i i.2).2.1, (hent i i.2).2.2.1⟩
  · rw [hal]
    have : Tb.length * d * RatDot.alloc d β ℓ = Tb.length * d * RatDot.alloc d β ℓ := rfl
    omega

/-- **The values of a matrix on a list of vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 107 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {Tb : List (Vec d)} {X : Mat d} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hX : VecAt w x.mem (x.regs (g pm)) (flatEquiv d X) f)
    (hTb : VecListAt w x.mem (x.regs (g ptb)) Tb.get f)
    (hXb : ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Tb.length d β ℓ) ∧ y.regs (g res) = f ∧
      VecAt w y.mem f (resVec Tb X) (y.regs (g frontier)) ∧
      (∀ i : Fin (Tb.length * d), f + Tb.length * d + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      f + Tb.length * d + 1 ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc Tb.length d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g ptb) = x.regs (g ptb) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hX hTb hXb hXd hTbb hTbd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end ResVecW

/-! ### Agreement of matrices on a subspace (`agreeB`) -/

section AgreeF

/-- **Heights of the values `resVec Tb X`.** -/
theorem sizes_resVec {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {Tb : List (Vec d)} {X : Mat d} {β ℓ : ℕ}
    (hXb : ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (k : Fin (Tb.length * d)) :
    ratBits (resVec Tb X k) ≤ 4 * β * d + 3 ∧ ratDigits w (resVec Tb X k) ≤ (4 * ℓ + 1) * d + 2 :=
  sizes_mulVec hw hXb hXd (fun j => hTbb _ (List.get_mem _ _) j)
    (fun j => hTbd _ (List.get_mem _ _) j) _

/-- **Agreement on the vectors of `Tb` is equality of the values `resVec`.** -/
theorem all_eq_resVec {d : ℕ} (Tb : List (Vec d)) (X Y : Mat d) :
    (Tb.all fun t => decide (X *ᵥ t = Y *ᵥ t)) = decide (resVec Tb X = resVec Tb Y) := by
  apply Bool.eq_iff_iff.2
  rw [List.all_eq_true, decide_eq_true_iff]
  simp only [decide_eq_true_iff]
  constructor
  · intro h
    funext k
    unfold resVec
    rw [h _ (List.get_mem _ _)]
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.get_of_mem ht
    funext c
    have := congrFun h (finProdFinEquiv (j, c))
    simpa only [resVec, Equiv.symm_apply_apply] using this

/-- The agreement test of the first `i` pairs, through `resVec`. -/
def agreeUpTo {d : ℕ} (Tb : List (Vec d)) (Xs Ys : List (Mat d)) (i : ℕ) : Bool :=
  ((Xs.zip Ys).take i).all fun p => decide (resVec Tb p.1 = resVec Tb p.2)

/-- **`agreeB` through `agreeUpTo`.** -/
theorem agreeB_eq {d : ℕ} (Tb : List (Vec d)) (Xs Ys : List (Mat d)) :
    agreeB Tb Xs Ys = ((Xs.length == Ys.length) && agreeUpTo Tb Xs Ys Xs.length) := by
  unfold agreeB agreeUpTo
  rw [List.take_of_length_le (by rw [List.length_zip]; exact Nat.min_le_left _ _)]
  congr 1
  congr 1
  funext q
  exact all_eq_resVec Tb q.1 q.2

/-- No pair tested. -/
theorem agreeUpTo_zero {d : ℕ} (Tb : List (Vec d)) (Xs Ys : List (Mat d)) :
    agreeUpTo Tb Xs Ys 0 = true := by
  simp [agreeUpTo]

/-- One more pair. -/
theorem agreeUpTo_succ {d : ℕ} (Tb : List (Vec d)) (Xs Ys : List (Mat d)) {i : ℕ}
    (h₁ : i < Xs.length) (h₂ : i < Ys.length) :
    agreeUpTo Tb Xs Ys (i + 1) =
      (agreeUpTo Tb Xs Ys i && decide (resVec Tb Xs[i] = resVec Tb Ys[i])) := by
  unfold agreeUpTo
  have hz : i < (Xs.zip Ys).length := by rw [List.length_zip]; omega
  rw [all_take_succ_eq _ _ hz, List.getElem_zip]

/-- The flattened matrix of the entry `i` of a list. -/
theorem matListAt_entry {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {Xs : List (Mat d)}
    (h : IsoMat.MatListAt w m p Xs f) {i : ℕ} (hi : i < Xs.length) :
    VecAt w m (m (p + 2 + i)) (flatEquiv d Xs[i]) f := by
  have := h.2.2.2 ⟨i, by rw [List.length_map]; exact hi⟩
  simpa using this

/-- The length of a list of matrices. -/
theorem matListAt_length {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {Xs : List (Mat d)}
    (h : IsoMat.MatListAt w m p Xs f) : m p = Xs.length ∧ p + 1 + Xs.length < f := by
  have h1 := h.2.1
  have h2 := h.1
  rw [List.length_map] at h1 h2
  exact ⟨h1, h2⟩

end AgreeF

namespace AgreeW

/-- `ResVecW.pm` in the bank. -/
abbrev rvPm : Fin 129 := 90
/-- `ResVecW.ptb` in the bank. -/
abbrev rvPtb : Fin 129 := 91
/-- `ResVecW.dd` in the bank. -/
abbrev rvDd : Fin 129 := 92
/-- `ResVecW.beta` in the bank. -/
abbrev rvBeta : Fin 129 := 93
/-- `ResVecW.half` in the bank. -/
abbrev rvHalf : Fin 129 := 94
/-- `ResVecW.frontier` in the bank. -/
abbrev rvFrontier : Fin 129 := 95
/-- `ResVecW.res` in the bank. -/
abbrev rvRes : Fin 129 := 96
/-- `VecEqW.pa` in the bank. -/
abbrev vePa : Fin 129 := 77
/-- `VecEqW.pb` in the bank. -/
abbrev vePb : Fin 129 := 78
/-- `VecEqW.beta` in the bank. -/
abbrev veBeta : Fin 129 := 79
/-- `VecEqW.frontier` in the bank. -/
abbrev veFrontier : Fin 129 := 80
/-- `VecEqW.flag` in the bank. -/
abbrev veFlag : Fin 129 := 81
/-- The list `Xs` (`MatListAt`; preserved). -/
abbrev px : Fin 129 := 107
/-- The list `Ys` (`MatListAt`; preserved). -/
abbrev py : Fin 129 := 108
/-- The list `Tb` (`VecListAt`; preserved). -/
abbrev ptb : Fin 129 := 109
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 129 := 110
/-- The radix (preserved). -/
abbrev beta : Fin 129 := 111
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 129 := 112
/-- The frontier (preserved: every pair reuses the cells above it). -/
abbrev frontier : Fin 129 := 113
/-- The result: `1` if `agreeB Tb Xs Ys`, `0` otherwise. -/
abbrev flag : Fin 129 := 114
/-- The running conjunction. -/
abbrev ok : Fin 129 := 115
/-- The pair index. -/
abbrev ii : Fin 129 := 116
/-- The length of `Xs`. -/
abbrev nx : Fin 129 := 117
/-- The length of `Ys`. -/
abbrev ny : Fin 129 := 118
/-- Scratch. -/
abbrev t : Fin 129 := 119
/-- Constant one. -/
abbrev one : Fin 129 := 120
/-- Constant zero. -/
abbrev zero : Fin 129 := 121
/-- Constant two. -/
abbrev two : Fin 129 := 122
/-- The initial frontier, the start of every pair. -/
abbrev base : Fin 129 := 123
/-- The values of the first matrix. -/
abbrev pu : Fin 129 := 124
/-- The values of the second matrix. -/
abbrev pv : Fin 129 := 125
/-- The frontier after the first values. -/
abbrev fu : Fin 129 := 126
/-- Scratch: the flag of the comparison. -/
abbrev u : Fin 129 := 127
/-- The number of pairs tested (`|Xs|`, or `0` for lists of different lengths). -/
abbrev lim : Fin 129 := 128

/-- One pair: the values `resVec Tb X` and `resVec Tb Y` (`ResVecW`, from the initial frontier),
their comparison (`VecEqW`), and the conjunction. -/
def body : Code .standard 129 := ram[
  t ← px + two; t ← t + ii; t ← *t;
  rvPm ← t; rvPtb ← ptb; rvDd ← dd; rvBeta ← beta; rvHalf ← half; rvFrontier ← base;
  ⟪ResVecW.program.rename (natBank (by norm_num))⟫;
  pu ← rvRes; fu ← rvFrontier;
  t ← py + two; t ← t + ii; t ← *t;
  rvPm ← t; rvPtb ← ptb; rvDd ← dd; rvBeta ← beta; rvHalf ← half; rvFrontier ← fu;
  ⟪ResVecW.program.rename (natBank (by norm_num))⟫;
  pv ← rvRes; t ← rvFrontier;
  vePa ← pu; vePb ← pv; veBeta ← beta; veFrontier ← t;
  ⟪ShellW.VecEqW.program.rename (natBank (by norm_num))⟫;
  u ← veFlag; if u = zero then [ ok ← zero ] else [ u ← u ];
  ii ← ii + one ]

/-- **Agreement of two lists of matrices on the span of `Tb`** (`agreeB`): the lengths, then the
pairs. -/
def program : Code .standard 129 := ram[
  one ← #1; zero ← #0; two ← #2; ok ← #1; base ← frontier;
  nx ← *px; ny ← *py; lim ← nx;
  if nx = ny then [ u ← u ] else [ ok ← zero; lim ← zero ];
  ii ← #0; while ii < lim do [ ⟪body⟫ ];
  flag ← ok ]

/-- The digit bound of the values, for entries of at most `ℓ` digits. -/
def valDigits (d ℓ : ℕ) : ℕ := (4 * ℓ + 1) * d + 2

/-- The instruction bound of one pair, for `n` vectors of length `d`, entries of at most `β` bits
and `ℓ` digits. -/
def bodyTime (n d β ℓ : ℕ) : ℕ :=
  2 * ResVecW.time n d β ℓ + ShellW.VecEqW.time (n * d) (valDigits d ℓ) + 32

/-- The instruction bound, for `nX` pairs. -/
def time (nX n d β ℓ : ℕ) : ℕ := nX * (bodyTime n d β ℓ + 2) + 20

/-- The cells used above the frontier (every pair reuses them; the frontier is unchanged). -/
def alloc (n d β ℓ : ℕ) : ℕ :=
  2 * ResVecW.alloc n d β ℓ + ShellW.VecEqW.alloc (valDigits d ℓ)

/-- The invariant of the pair loop after `i` pairs, from the state `x` at its start, with the
initial conjunction `o₀`. -/
def LInv (x : Data 129) {d : ℕ} (Tb : List (Vec d)) (Xs Ys : List (Mat d)) (f : ℕ) (o₀ : Bool)
    (i : ℕ) (y : Data 129) : Prop :=
  y.regs px = x.regs px ∧ y.regs py = x.regs py ∧ y.regs ptb = x.regs ptb ∧
    y.regs dd = x.regs dd ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
    y.regs frontier = x.regs frontier ∧ y.regs base = x.regs base ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.regs two = 2 ∧ y.regs lim = x.regs lim ∧
    y.regs ok = (if (o₀ && agreeUpTo Tb Xs Ys i) = true then 1 else 0) ∧
    ∀ a < f, y.mem a = x.mem a

/-- The registers of the routine are outside the bank. -/
theorem own_ne {q : Fin 129} (hq : 107 ≤ q.val) :
    q ≠ rvPm ∧ q ≠ rvPtb ∧ q ≠ rvDd ∧ q ≠ rvBeta ∧ q ≠ rvHalf ∧ q ≠ rvFrontier ∧ q ≠ vePa ∧
      q ≠ vePb ∧ q ≠ veBeta ∧ q ≠ veFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact RatVec.fin_ne_of_lt hq (by decide)

set_option maxHeartbeats 4000000 in
/-- **One pair.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 129} {d : ℕ} {Tb : List (Vec d)}
    {Xs Ys : List (Mat d)} {f β ℓ N : ℕ} {o₀ : Bool}
    (hN₁ : N ≤ Xs.length) (hN₂ : N ≤ Ys.length)
    (hbase : x.regs base = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hdd : x.regs dd = d)
    (hXs : IsoMat.MatListAt w x.mem (x.regs px) Xs f)
    (hYs : IsoMat.MatListAt w x.mem (x.regs py) Ys f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hYb : ∀ Y ∈ Ys, ∀ i j, ratBits (Y i j) ≤ β) (hYd : ∀ Y ∈ Ys, ∀ i j, ratDigits w (Y i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) (y : Data 129)
    (hy : LInv x Tb Xs Ys f o₀ (y.regs ii) y) (hlt : y.regs ii < N) :
    ∃ z, ExecWithin w body y z (bodyTime Tb.length d β ℓ) ∧
      LInv x Tb Xs Ys f o₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hpx, hpy, hptb, hdd', hbeta', hhalf', hfr, hbase', hone, hzero, htwo, hlim, hok, hmem⟩ :=
    hy
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  obtain ⟨pY, hpY⟩ : ∃ p, x.regs py = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  rw [hpX] at hXs hpx
  rw [hpY] at hYs hpy
  rw [hpT] at hTb hptb
  rw [hbase] at hbase'
  rw [hbeta] at hbeta'
  rw [hhalf] at hhalf'
  rw [hdd] at hdd'
  have hiX : i < Xs.length := by omega
  have hiY : i < Ys.length := by omega
  have hX₁ := matListAt_length hXs
  have hY₁ := matListAt_length hYs
  have hal : alloc Tb.length d β ℓ = 2 * ResVecW.alloc Tb.length d β ℓ +
      ShellW.VecEqW.alloc (valDigits d ℓ) := rfl
  have hfX : Fits w (pX + 2 + i) := hfit.of_le (by omega)
  have hfX2 : Fits w (pX + 2) := hfit.of_le (by omega)
  have hfY : Fits w (pY + 2 + i) := hfit.of_le (by omega)
  have hfY2 : Fits w (pY + 2) := hfit.of_le (by omega)
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  have hXi : VecAt w y.mem (y.mem (pX + 2 + i)) (flatEquiv d Xs[i]) f :=
    matListAt_entry (hXs.mono_mem fun a ha => hmem a ha) hiX
  have hYi : VecAt w x.mem (x.mem (pY + 2 + i)) (flatEquiv d Ys[i]) f := matListAt_entry hYs hiY
  have hrdY : y.mem (pY + 2 + i) = x.mem (pY + 2 + i) := hmem _ (by omega)
  have hTbY : VecListAt w y.mem pT Tb.get f := hTb.mono_mem fun a ha => hmem a ha
  -- the values of `Xs[i]`
  unfold body
  wram_exec [hpx, htwo, hi, hptb, hdd', hbeta', hhalf', hbase']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (ResVecW.exec hw (x₁.comap (natBank (k := 107) (n := 129) (by norm_num)))
    (Tb := Tb) (X := Xs[i]) (f := f) (β := β) (ℓ := ℓ)
    (by show x₁.regs rvBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs rvHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs rvFrontier = f; subst hx₁; wram_simp)
    (by show x₁.regs rvDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs rvPm) _ f; rw [em₁]; subst hx₁; wram_simp; exact hXi)
    (by show VecListAt w x₁.mem (x₁.regs rvPtb) _ f; rw [em₁]; subst hx₁; wram_simp; exact hTbY)
    (hXb _ (List.getElem_mem _)) (hXd _ (List.getElem_mem _)) hTbb hTbd
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hU₁, -, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rvRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs rvFrontier = F := ⟨_, rfl⟩
  have hU₁' : VecAt w y₁.mem f (resVec Tb Xs[i]) F₁ := hF₁ ▸ hU₁
  have hlo₁' : f + Tb.length * d + 1 ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + ResVecW.alloc Tb.length d β ℓ := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 129, 107 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 129, 107 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, -⟩ := own_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  have y₁py : y₁.regs py = pY := by rw [k₁ py (by decide) (by decide), hpy]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), htwo]
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), hi]
  have y₁ptb : y₁.regs ptb = pT := by rw [k₁ ptb (by decide) (by decide), hptb]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide) (by decide), hdd']
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), hbeta']
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), hhalf']
  have hrdY₁ : y₁.mem (pY + 2 + i) = x.mem (pY + 2 + i) := by
    rw [hm₁ _ (by omega), hrdY]
  -- the values of `Ys[i]`
  wram_exec [hres₁', hF₁, y₁py, y₁two, y₁ii, hrdY₁, y₁ptb, y₁dd, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ResVecW.exec hw (x₂.comap (natBank (k := 107) (n := 129) (by norm_num)))
    (Tb := Tb) (X := Ys[i]) (f := F₁) (β := β) (ℓ := ℓ)
    (by show x₂.regs rvBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs rvHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs rvFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs rvDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs rvPm) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact RatVec.vecAt_mono (hYi.mono_mem fun a ha => by rw [hm₁ a ha, hmem a ha])
          (by omega))
    (by show VecListAt w x₂.mem (x₂.regs rvPtb) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact Proj.vecListAt_mono (hTbY.mono_mem hm₁) (by omega))
    (hYb _ (List.getElem_mem _)) (hYd _ (List.getElem_mem _)) hTbb hTbd
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hV₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rvRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs rvFrontier = F := ⟨_, rfl⟩
  have hV₂' : VecAt w y₂.mem F₁ (resVec Tb Ys[i]) F₂ := hF₂ ▸ hV₂
  have hlo₂' : F₁ + Tb.length * d + 1 ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + ResVecW.alloc Tb.length d β ℓ := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 129, 107 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 129, 107 ≤ q.val → q ≠ t → q ≠ pu → q ≠ fu → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ h₃ => by
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, -⟩ := own_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp
  have y₂pu : y₂.regs pu = f := by rw [g₂ pu (by decide)]; subst hx₂; wram_simp [hres₁']
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide) (by decide) (by decide) (by decide), y₁beta]
  have hU₂ : VecAt w y₂.mem f (resVec Tb Xs[i]) F₂ :=
    RatVec.vecAt_mono (hU₁'.mono_mem fun a ha => hm₂ a ha) (by omega)
  have hvd : ∀ k, ratDigits w (resVec Tb Ys[i] k) ≤ valDigits d ℓ := fun k =>
    (sizes_resVec hw (hYb _ (List.getElem_mem _)) (hYd _ (List.getElem_mem _)) hTbb hTbd k).2
  have hud : ∀ k, ratDigits w (resVec Tb Xs[i] k) ≤ valDigits d ℓ := fun k =>
    (sizes_resVec hw (hXb _ (List.getElem_mem _)) (hXd _ (List.getElem_mem _)) hTbb hTbd k).2
  -- the comparison
  wram_exec [hres₂', hF₂, y₂pu, y₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (ShellW.VecEqW.exec hw (x₃.comap (natBank (k := 87) (n := 129) (by norm_num)))
    (u := resVec Tb Xs[i]) (v := resVec Tb Ys[i]) (f := F₂) (ℓ := valDigits d ℓ)
    (by show x₃.regs veBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs veFrontier = F₂; subst hx₃; wram_simp)
    (by show VecAt w x₃.mem (x₃.regs vePa) _ F₂; rw [em₃]; subst hx₃; wram_simp; exact hU₂)
    (by show VecAt w x₃.mem (x₃.regs vePb) _ F₂; rw [em₃]; subst hx₃; wram_simp; exact hV₂')
    hud hvd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hflag₃, -, hmem₃, -, -, -⟩, hout₃⟩
  have hfl : y₃.regs veFlag = if resVec Tb Xs[i] = resVec Tb Ys[i] then 1 else 0 := hflag₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 129, 87 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have k₃ : ∀ q : Fin 129, 107 ≤ q.val → q ≠ t → q ≠ pv → y₃.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, -, n₇, n₈, n₉, n₁₀⟩ := own_ne hq
      rw [g₃ q (by omega)]; subst hx₃; wram_simp
  -- the frozen registers
  have K : ∀ q : Fin 129, 107 ≤ q.val → q ≠ t → q ≠ pu → q ≠ fu → q ≠ pv →
      y₃.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [k₃ q hq h₁ h₄, k₂ q hq h₁ h₂ h₃, k₁ q hq h₁]
  have y₃zero : y₃.regs zero = 0 := by
    rw [K zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have y₃one : y₃.regs one = 1 := by
    rw [K one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have y₃ii : y₃.regs ii = i := by
    rw [K ii (by decide) (by decide) (by decide) (by decide) (by decide), hi]
  have hmall : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha, hmem a ha]
  have hsucc := agreeUpTo_succ Tb Xs Ys hiX hiY
  have hT : bodyTime Tb.length d β ℓ = 2 * ResVecW.time Tb.length d β ℓ +
      ShellW.VecEqW.time (Tb.length * d) (valDigits d ℓ) + 32 := rfl
  by_cases hc : resVec Tb Xs[i] = resVec Tb Ys[i]
  · rw [ite_eq_left hc] at hfl
    wram_exec [hfl, y₃zero, y₃one, y₃ii]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [K px (by decide) (by decide) (by decide) (by decide) (by decide), hpx, hpX]
    · wram_simp; rw [K py (by decide) (by decide) (by decide) (by decide) (by decide), hpy, hpY]
    · wram_simp; rw [K ptb (by decide) (by decide) (by decide) (by decide) (by decide), hptb, hpT]
    · wram_simp; rw [K dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd', hdd]
    · wram_simp; rw [K beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta',
        hbeta]
    · wram_simp; rw [K half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf',
        hhalf]
    · wram_simp; rw [K frontier (by decide) (by decide) (by decide) (by decide) (by decide), hfr]
    · wram_simp; rw [K base (by decide) (by decide) (by decide) (by decide) (by decide), hbase',
        hbase]
    · wram_simp; exact y₃one
    · wram_simp; exact y₃zero
    · wram_simp; rw [K two (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
    · wram_simp; rw [K lim (by decide) (by decide) (by decide) (by decide) (by decide), hlim]
    · wram_simp
      rw [K ok (by decide) (by decide) (by decide) (by decide) (by decide), hok, hsucc,
        decide_eq_true hc, Bool.and_true]
    · wram_simp; exact hmall a ha
  · rw [ite_eq_right hc] at hfl
    wram_exec [hfl, y₃zero, y₃one, y₃ii]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [K px (by decide) (by decide) (by decide) (by decide) (by decide), hpx, hpX]
    · wram_simp; rw [K py (by decide) (by decide) (by decide) (by decide) (by decide), hpy, hpY]
    · wram_simp; rw [K ptb (by decide) (by decide) (by decide) (by decide) (by decide), hptb, hpT]
    · wram_simp; rw [K dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd', hdd]
    · wram_simp; rw [K beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta',
        hbeta]
    · wram_simp; rw [K half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf',
        hhalf]
    · wram_simp; rw [K frontier (by decide) (by decide) (by decide) (by decide) (by decide), hfr]
    · wram_simp; rw [K base (by decide) (by decide) (by decide) (by decide) (by decide), hbase',
        hbase]
    · wram_simp; exact y₃one
    · wram_simp; exact y₃zero
    · wram_simp; rw [K two (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
    · wram_simp; rw [K lim (by decide) (by decide) (by decide) (by decide) (by decide), hlim]
    · wram_simp
      rw [hsucc, decide_eq_false hc, Bool.and_false]
      simp
    · wram_simp; exact hmall a ha

set_option maxHeartbeats 2000000 in
/-- **Agreement on a subspace on the word RAM** (refines `agreeB`). For `w ≥ 2`, lists `Xs` and
`Ys` of `d × d` matrices at `px` and `py` (`MatListAt`, flattened) and a list `Tb` of vectors of
length `d` at `ptb` (`VecListAt`), below the frontier `f`, `d` in `dd`, the radix in `beta`,
`w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and `f + alloc |Tb| d β ℓ` fitting
a word, the program leaves in `flag` the value `1` if `agreeB Tb Xs Ys` (equal lengths and
`X t = Y t` for all pairs and all `t ∈ Tb`) and `0` otherwise, within
`time |Xs| |Tb| d β ℓ` instructions: for every pair the values `resVec Tb X`, `resVec Tb Y`
(`ResVecW`) are compared (`VecEqW`), all from the frontier `f`, which is unchanged. Memory below
`f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 129) {d : ℕ} {Tb : List (Vec d)}
    {Xs Ys : List (Mat d)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hXs : IsoMat.MatListAt w x.mem (x.regs px) Xs f)
    (hYs : IsoMat.MatListAt w x.mem (x.regs py) Ys f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hYb : ∀ Y ∈ Ys, ∀ i j, ratBits (Y i j) ≤ β) (hYd : ∀ Y ∈ Ys, ∀ i j, ratDigits w (Y i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) :
    ∃ y, ExecWithin w program x y (time Xs.length Tb.length d β ℓ) ∧
      y.regs flag = (if agreeB Tb Xs Ys then 1 else 0) ∧ y.regs frontier = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs px = x.regs px ∧ y.regs py = x.regs py ∧ y.regs ptb = x.regs ptb ∧
      y.regs dd = d := by
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  obtain ⟨pY, hpY⟩ : ∃ p, x.regs py = p := ⟨_, rfl⟩
  rw [hpX] at hXs ⊢
  rw [hpY] at hYs ⊢
  have hX₁ := matListAt_length hXs
  have hY₁ := matListAt_length hYs
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hT : time Xs.length Tb.length d β ℓ = Xs.length * (bodyTime Tb.length d β ℓ + 2) + 20 :=
    rfl
  unfold program
  by_cases heq : Xs.length = Ys.length
  · wram_exec [hf, hpX, hpY, hX₁.1, hY₁.1, heq]
    refine WP.name fun x₀ hx₀ => ?_
    have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
    have hx₀l : x₀.regs lim = Xs.length := by subst hx₀; wram_simp [heq]
    have hI₀ : LInv x₀ Tb Xs Ys f true (x₀.regs ii) x₀ := by
      rw [hx₀i]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by subst hx₀; wram_simp,
        by subst hx₀; wram_simp, by subst hx₀; wram_simp, rfl, ?_, fun a _ => rfl⟩
      rw [agreeUpTo_zero]
      subst hx₀; wram_simp; simp
    have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
    obtain ⟨y, hy, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := lim)
      (N := Xs.length) (body := body) (T := bodyTime Tb.length d β ℓ)
      (LInv x₀ Tb Xs Ys f true)
      (fun y hy => by rw [hy.2.2.2.2.2.2.2.2.2.2.2.1, hx₀l])
      (fun y hy hlt => body_step hw (x := x₀) (N := Xs.length) le_rfl heq.le
        (by subst hx₀; wram_simp [hf]) (by subst hx₀; wram_simp [hbeta])
        (by subst hx₀; wram_simp [hhalf]) (by subst hx₀; wram_simp [hdd])
        (by rw [em₀, show x₀.regs px = pX by subst hx₀; wram_simp [hpX]]; exact hXs)
        (by rw [em₀, show x₀.regs py = pY by subst hx₀; wram_simp [hpY]]; exact hYs)
        (by rw [em₀, show x₀.regs ptb = x.regs ptb by subst hx₀; wram_simp]; exact hTb)
        hXb hXd hYb hYd hTbb hTbd hfit y hy hlt)
      (by rw [hx₀i]; exact Nat.zero_le _) hI₀
    rw [hx₀i, Nat.sub_zero] at hy
    refine WP.of_execWithin hy ?_
    obtain ⟨hpx, hpy, hptb, hdd', hbeta', hhalf', hfr, -, -, -, -, -, hok, hmem⟩ := hPy
    have hag : agreeB Tb Xs Ys = agreeUpTo Tb Xs Ys Xs.length := by
      rw [agreeB_eq, heq, beq_self_eq_true, Bool.true_and]
    wram_exec [hok]
    refine ⟨?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [hag, Bool.true_and]
    · wram_simp; rw [hfr]; subst hx₀; wram_simp [hf]
    · wram_simp; rw [hmem a ha, em₀]
    · wram_simp; rw [hbeta']; subst hx₀; wram_simp [hbeta]
    · wram_simp; rw [hhalf']; subst hx₀; wram_simp [hhalf]
    · wram_simp; rw [hpx]; subst hx₀; wram_simp [hpX]
    · wram_simp; rw [hpy]; subst hx₀; wram_simp [hpY]
    · wram_simp; rw [hptb]; subst hx₀; wram_simp
    · wram_simp; rw [hdd']; subst hx₀; wram_simp [hdd]
  · wram_exec [hf, hpX, hpY, hX₁.1, hY₁.1, heq]
    refine WP.name fun x₀ hx₀ => ?_
    have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
    have hx₀l : x₀.regs lim = 0 := by subst hx₀; wram_simp
    have hI₀ : LInv x₀ Tb Xs Ys f false (x₀.regs ii) x₀ := by
      rw [hx₀i]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by subst hx₀; wram_simp,
        by subst hx₀; wram_simp, by subst hx₀; wram_simp, rfl, ?_, fun a _ => rfl⟩
      simp only [Bool.false_and]
      subst hx₀; wram_simp; simp
    obtain ⟨y, hy, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := lim)
      (N := 0) (body := body) (T := bodyTime Tb.length d β ℓ)
      (LInv x₀ Tb Xs Ys f false)
      (fun y hy => by rw [hy.2.2.2.2.2.2.2.2.2.2.2.1, hx₀l])
      (fun y _ hlt => absurd hlt (Nat.not_lt_zero _))
      (by rw [hx₀i]) hI₀
    rw [hx₀i, Nat.sub_zero] at hy
    refine WP.of_execWithin hy ?_
    obtain ⟨hpx, hpy, hptb, hdd', hbeta', hhalf', hfr, -, -, -, -, -, hok, hmem⟩ := hPy
    have hag : agreeB Tb Xs Ys = false := by
      rw [agreeB_eq, beq_false_of_ne heq, Bool.false_and]
    have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
    wram_exec [hok]
    refine ⟨?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [hag]; simp
    · wram_simp; rw [hfr]; subst hx₀; wram_simp [hf]
    · wram_simp; rw [hmem a ha, em₀]
    · wram_simp; rw [hbeta']; subst hx₀; wram_simp [hbeta]
    · wram_simp; rw [hhalf']; subst hx₀; wram_simp [hhalf]
    · wram_simp; rw [hpx]; subst hx₀; wram_simp [hpX]
    · wram_simp; rw [hpy]; subst hx₀; wram_simp [hpY]
    · wram_simp; rw [hptb]; subst hx₀; wram_simp
    · wram_simp; rw [hdd']; subst hx₀; wram_simp [hdd]

/-- **Agreement on a subspace on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 129 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {Tb : List (Vec d)} {Xs Ys : List (Mat d)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hXs : IsoMat.MatListAt w x.mem (x.regs (g px)) Xs f)
    (hYs : IsoMat.MatListAt w x.mem (x.regs (g py)) Ys f)
    (hTb : VecListAt w x.mem (x.regs (g ptb)) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hYb : ∀ Y ∈ Ys, ∀ i j, ratBits (Y i j) ≤ β) (hYd : ∀ Y ∈ Ys, ∀ i j, ratDigits w (Y i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Tb.length d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Xs.length Tb.length d β ℓ) ∧
      y.regs (g flag) = (if agreeB Tb Xs Ys then 1 else 0) ∧ y.regs (g frontier) = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g py) = x.regs (g py) ∧
      y.regs (g ptb) = x.regs (g ptb) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hXs hYs hTb hXb hXd hYb hYd hTbb hTbd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end AgreeW

/-! ### The dimension of the restrictions of a list of matrices (`resRank`) -/

namespace ResRankW

/-- `ResVecW.pm` in the bank. -/
abbrev rvPm : Fin 149 := 90
/-- `ResVecW.ptb` in the bank. -/
abbrev rvPtb : Fin 149 := 91
/-- `ResVecW.dd` in the bank. -/
abbrev rvDd : Fin 149 := 92
/-- `ResVecW.beta` in the bank. -/
abbrev rvBeta : Fin 149 := 93
/-- `ResVecW.half` in the bank. -/
abbrev rvHalf : Fin 149 := 94
/-- `ResVecW.frontier` in the bank. -/
abbrev rvFrontier : Fin 149 := 95
/-- `ResVecW.res` in the bank. -/
abbrev rvRes : Fin 149 := 96
/-- `RankOfW.pl` in the bank. -/
abbrev rlPl : Fin 149 := 128
/-- `RankOfW.beta` in the bank. -/
abbrev rlBeta : Fin 149 := 129
/-- `RankOfW.half` in the bank. -/
abbrev rlHalf : Fin 149 := 130
/-- `RankOfW.frontier` in the bank. -/
abbrev rlFrontier : Fin 149 := 131
/-- `RankOfW.rk` in the bank. -/
abbrev rlRk : Fin 149 := 132
/-- The list `Xs` (`MatListAt`; preserved). -/
abbrev px : Fin 149 := 134
/-- The list `Tb` (`VecListAt`; preserved). -/
abbrev ptb : Fin 149 := 135
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 149 := 136
/-- The radix (preserved). -/
abbrev beta : Fin 149 := 137
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 149 := 138
/-- The frontier. -/
abbrev frontier : Fin 149 := 139
/-- The result: the rank. -/
abbrev rk : Fin 149 := 140
/-- The address of the list `Xs.map (resVec Tb)`, the initial frontier. -/
abbrev res : Fin 149 := 141
/-- The loop index. -/
abbrev ii : Fin 149 := 142
/-- The length of `Xs`. -/
abbrev nx : Fin 149 := 143
/-- Scratch. -/
abbrev t : Fin 149 := 144
/-- Constant one. -/
abbrev one : Fin 149 := 145
/-- Constant two. -/
abbrev two : Fin 149 := 146
/-- The pointer cell of the next vector. -/
abbrev out : Fin 149 := 147
/-- The length `|Tb| d` of the vectors. -/
abbrev len : Fin 149 := 148

/-- One matrix: its values `resVec Tb X` (`ResVecW`), whose address goes into the next pointer
cell of the list. -/
def body : Code .standard 149 := ram[
  t ← px + two; t ← t + ii; t ← *t;
  rvPm ← t; rvPtb ← ptb; rvDd ← dd; rvBeta ← beta; rvHalf ← half; rvFrontier ← frontier;
  ⟪ResVecW.program.rename (natBank (by norm_num))⟫;
  t ← rvRes; *out ← t; frontier ← rvFrontier; out ← out + one; ii ← ii + one ]

/-- **The dimension of the span of the restrictions** (`resRank Tb Xs = rankOf (Xs.map (resVec
Tb))`): the list of the values at the frontier, then its rank (`RankOfW`). -/
def program : Code .standard 149 := ram[
  one ← #1; two ← #2; nx ← *px; t ← *ptb; len ← t * dd;
  res ← frontier; *res ← nx; t ← res + one; *t ← len;
  t ← nx + two; frontier ← frontier + t;
  out ← res + two; ii ← #0;
  while ii < nx do [ ⟪body⟫ ];
  rlPl ← res; rlBeta ← beta; rlHalf ← half; rlFrontier ← frontier;
  ⟪RankOfW.program.rename (natBank (by norm_num))⟫;
  rk ← rlRk; frontier ← rlFrontier ]

/-- The bit bound of the values, for entries of at most `β` bits. -/
def valBits (d β : ℕ) : ℕ := 4 * β * d + 3

/-- The instruction bound, for `n` matrices, `nT` vectors of length `d`, entries of at most `β`
bits and `ℓ` digits. -/
def time (n nT d β ℓ : ℕ) : ℕ :=
  n * (ResVecW.time nT d β ℓ + 16) + RankOfW.time n (nT * d) (valBits d β) + 30

/-- The cells allocated (with `nT d`, so that the length of the values fits a word). -/
def alloc (n nT d β ℓ : ℕ) : ℕ :=
  n + 2 + nT * d + n * ResVecW.alloc nT d β ℓ + RankOfW.alloc n (nT * d) (valBits d β)

/-- The invariant of the loop after `i` matrices, for the cells `A` of one call. -/
def LInv (w : ℕ) (x : Data 149) {d : ℕ} (Tb : List (Vec d)) (Xs : List (Mat d)) (f A i : ℕ)
    (y : Data 149) : Prop :=
  y.regs px = x.regs px ∧ y.regs ptb = x.regs ptb ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs nx = Xs.length ∧ y.regs out = f + 2 + i ∧
    f + 2 + Xs.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + Xs.length + i * A ∧
    y.mem f = Xs.length ∧ y.mem (f + 1) = Tb.length * d ∧
    (∀ k (hk : k < Xs.length), k < i →
      VecAbove w y.mem (y.mem (f + 2 + k)) (resVec Tb Xs[k]) (f + 2 + Xs.length)
        (y.regs frontier)) ∧
    ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 2000000 in
/-- **One matrix.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 149) {d : ℕ} {Tb : List (Vec d)}
    {Xs : List (Mat d)} {f β ℓ : ℕ}
    (hXs : IsoMat.MatListAt w x.mem (x.regs px) Xs f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Xs.length Tb.length d β ℓ)) (y : Data 149)
    (hy : LInv w x Tb Xs f (ResVecW.alloc Tb.length d β ℓ) (y.regs ii) y)
    (hlt : y.regs ii < Xs.length) :
    ∃ z, ExecWithin w body y z (ResVecW.time Tb.length d β ℓ + 14) ∧
      LInv w x Tb Xs f (ResVecW.alloc Tb.length d β ℓ) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_px, g_ptb, g_dd, g_beta, g_half, g_res, g_one, g_two, g_nx, g_out, hF0, hF, hk0, hk1,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpX] at hXs g_px
  have hX₁ := matListAt_length hXs
  set n := Xs.length with hn
  have hal : alloc n Tb.length d β ℓ = n + 2 + Tb.length * d +
      n * ResVecW.alloc Tb.length d β ℓ + RankOfW.alloc n (Tb.length * d) (valBits d β) := rfl
  have hiA : (i + 1) * ResVecW.alloc Tb.length d β ℓ ≤ n * ResVecW.alloc Tb.length d β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (i + 1) * ResVecW.alloc Tb.length d β ℓ =
      i * ResVecW.alloc Tb.length d β ℓ + ResVecW.alloc Tb.length d β ℓ := Nat.succ_mul _ _
  have hfX : Fits w (pX + 2 + i) := hfit.of_le (by omega)
  have hfX2 : Fits w (pX + 2) := hfit.of_le (by omega)
  have hXi : VecAt w y.mem (y.mem (pX + 2 + i)) (flatEquiv d Xs[i]) F :=
    RatVec.vecAt_mono (matListAt_entry (hXs.mono_mem fun a ha => hmem a ha) hlt) (by omega)
  have hTbY : VecListAt w y.mem (x.regs ptb) Tb.get F :=
    Proj.vecListAt_mono (hTb.mono_mem fun a ha => hmem a ha) (by omega)
  unfold body
  wram_exec [g_px, g_two, hi, g_ptb, g_dd, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (ResVecW.exec hw (x₁.comap (natBank (k := 107) (n := 149) (by norm_num)))
    (Tb := Tb) (X := Xs[i]) (f := F) (β := β) (ℓ := ℓ)
    (by show x₁.regs rvBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs rvHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs rvFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs rvDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs rvPm) _ F; rw [em₁]; subst hx₁; wram_simp; exact hXi)
    (by show VecListAt w x₁.mem (x₁.regs rvPtb) _ F; rw [em₁]; subst hx₁; wram_simp
        exact hTbY)
    (hXb _ (List.getElem_mem _)) (hXd _ (List.getElem_mem _)) hTbb hTbd
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, hup₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rvRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rvFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem F (resVec Tb Xs[i]) F₁ := hF₁ ▸ hV₁
  have hlo₁' : F + Tb.length * d + 1 ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + ResVecW.alloc Tb.length d β ℓ := hF₁ ▸ hhi₁
  have hab₁ : VecAbove w y₁.mem F (resVec Tb Xs[i]) (f + 2 + n) F₁ :=
    ⟨by omega, hV₁', fun j => ⟨by have := (hup₁ j).1; omega, by have := (hup₁ j).2.1; omega,
      by have := (hup₁ j).2.2; omega⟩⟩
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 149, 134 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    have n₁ : q ≠ rvPm := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rvPtb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rvDd := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rvBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rvHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ rvFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [g₁ q hq]; subst hx₁; wram_simp
  have y₁out : y₁.regs out = f + 2 + i := by rw [k₁ out (by decide) (by decide), g_out]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), hi]
  have hfo : Fits w (f + 2 + i + 1) := hfit.of_le (by omega)
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, hF₁, y₁one, y₁ii]
  unfold LInv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk hki => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₁ px (by decide) (by decide), g_px, hpX]
  · wram_simp; rw [k₁ ptb (by decide) (by decide), g_ptb]
  · wram_simp; rw [k₁ dd (by decide) (by decide), g_dd]
  · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide) (by decide), g_half]
  · wram_simp; rw [k₁ res (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₁ two (by decide) (by decide), g_two]
  · wram_simp; rw [k₁ nx (by decide) (by decide), g_nx]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hki' : k = i
    · subst hki'
      wram_simp
      exact hab₁.update_of_lt (by omega)
    · have hk' : k < i := by omega
      have r₀ : y₁.mem (f + 2 + k) = y.mem (f + 2 + k) := hm₁ _ (by omega)
      have hold := ((hent k hk hk').mono_mem fun a ha => hm₁ a ha).mono (show F ≤ F₁ by omega)
      have hne : f + 2 + k ≠ f + 2 + i := by omega
      wram_simp [r₀, hne]
      exact hold.update_of_lt (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

set_option maxHeartbeats 2000000 in
/-- **The dimension of the restrictions on the word RAM** (refines `resRank`). For `w ≥ 2`, a list
`Xs` of `d × d` matrices at `px` (`MatListAt`, flattened) and a list `Tb` of vectors of length `d`
at `ptb` (`VecListAt`), below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in
`half`, entries of at most `β` bits and `ℓ` digits, and `f + alloc |Xs| |Tb| d β ℓ` fitting a
word, the program writes the list `Xs.map (resVec Tb)` at `f` (`VecListAt`, its address in `res`)
and leaves `resRank Tb Xs` in `rk`, within `time |Xs| |Tb| d β ℓ` instructions. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 149) {d : ℕ} {Tb : List (Vec d)}
    {Xs : List (Mat d)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hXs : IsoMat.MatListAt w x.mem (x.regs px) Xs f)
    (hTb : VecListAt w x.mem (x.regs ptb) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Xs.length Tb.length d β ℓ)) :
    ∃ y, ExecWithin w program x y (time Xs.length Tb.length d β ℓ) ∧
      y.regs rk = resRank Tb Xs ∧ y.regs res = f ∧
      VecListAt w y.mem f (Xs.map (resVec Tb)).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Xs.length Tb.length d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs px = x.regs px ∧ y.regs ptb = x.regs ptb ∧ y.regs dd = d := by
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  rw [hpX] at hXs ⊢
  rw [hpT] at hTb ⊢
  have hX₁ := matListAt_length hXs
  have hTn : x.mem pT = Tb.length := hTb.2.1
  set n := Xs.length with hn
  have hal : alloc n Tb.length d β ℓ = n + 2 + Tb.length * d +
      n * ResVecW.alloc Tb.length d β ℓ + RankOfW.alloc n (Tb.length * d) (valBits d β) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfn : Fits w (f + (n + 2)) := hfit.of_le (by omega)
  have hn2 : Fits w (n + 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hTd : Fits w (Tb.length * d) := hfit.of_le (by omega)
  have hb : ∀ v ∈ Xs.map (resVec Tb), ∀ j,
      (v j).num.natAbs ≤ 2 ^ valBits d β ∧ (v j).den ≤ 2 ^ valBits d β := by
    intro v hv j
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hv
    exact CosetOps.num_den_le_of_ratBits (sizes_resVec hw (hXb X hX) (hXd X hX) hTbb hTbd j).1
  have hlm : (Xs.map (resVec Tb)).length = n := List.length_map _
  unfold program
  wram_exec [hpX, hX₁.1, hpT, hTn, hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : LInv w x Tb Xs f (ResVecW.alloc Tb.length d β ℓ) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold LInv
    refine ⟨by subst hx₀; wram_simp [hpX], by subst hx₀; wram_simp [hpT],
      by subst hx₀; wram_simp [hdd], by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp [hn], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp [hn], by subst hx₀; wram_simp,
      fun k hk hk0 => absurd hk0 (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hy, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := nx) (N := n)
    (body := body) (T := ResVecW.time Tb.length d β ℓ + 14)
    (LInv w x Tb Xs f (ResVecW.alloc Tb.length d β ℓ)) (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (fun y hy hlt => body_step hw x (by rw [hpX]; exact hXs) (by rw [hpT]; exact hTb)
      hXb hXd hTbb hTbd hfit y hy hlt)
    (by rw [hx₀i]; exact Nat.zero_le _) hI₀
  rw [hx₀i, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨g_px, g_ptb, g_dd, g_beta, g_half, g_res, -, -, -, -, hF0, hF, hk0, hk1, hent, hmem⟩ :=
    hPy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  have hL : VecListAt w y.mem f (Xs.map (resVec Tb)).get F := by
    refine ⟨by rw [hlm]; omega, by rw [hk0, hlm], hk1, fun j => ?_⟩
    have hj : (j : ℕ) < n := lt_of_lt_of_eq j.2 hlm
    have hv := (hent j hj hj).2.1
    have e : (Xs.map (resVec Tb)).get j = resVec Tb Xs[(j : ℕ)] := by simp
    rw [e]
    exact hv
  wram_exec [g_res, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (RankOfW.exec hw (x₁.comap (natBank (k := 134) (n := 149) (by norm_num)))
    (L := Xs.map (resVec Tb)) (b := valBits d β) (f := F)
    (by show x₁.regs rlBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs rlHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs rlFrontier = F; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs rlPl) _ F; rw [em₁]; subst hx₁; wram_simp; exact hL)
    hb (by rw [hlm]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hrk₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hrk₁' : y₁.regs rlRk = resRank Tb Xs := hrk₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rlFrontier = F' := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + RankOfW.alloc n (Tb.length * d) (valBits d β) := by
    rw [← hlm]; exact hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 149, 134 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 149, 134 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    have n₁ : q ≠ rlPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rlBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rlHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rlFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [g₁ q hq]; subst hx₁; wram_simp
  have htR : RankOfW.time (Xs.map (resVec Tb)).length (Tb.length * d) (valBits d β) =
      RankOfW.time n (Tb.length * d) (valBits d β) := by rw [hlm]
  have hT : time n Tb.length d β ℓ = n * (ResVecW.time Tb.length d β ℓ + 16) +
      RankOfW.time n (Tb.length * d) (valBits d β) + 30 := rfl
  have hTn' : n * (ResVecW.time Tb.length d β ℓ + 14 + 2) =
      n * (ResVecW.time Tb.length d β ℓ + 16) := by ring
  wram_exec [hrk₁', hF₁]
  refine ⟨by wram_simp, ?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · wram_simp; rw [k₁ res (by decide), g_res]
  · wram_simp
    exact Proj.vecListAt_mono (hL.mono_mem hm₁) hlo₁'
  · wram_simp; rw [hm₁ a (by omega), hmem a ha]
  · wram_simp; rw [k₁ beta (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide), g_half]
  · wram_simp; rw [k₁ px (by decide), g_px, hpX]
  · wram_simp; rw [k₁ ptb (by decide), g_ptb, hpT]
  · wram_simp; rw [k₁ dd (by decide), g_dd]

/-- **The dimension of the restrictions on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 149 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {Tb : List (Vec d)} {Xs : List (Mat d)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hXs : IsoMat.MatListAt w x.mem (x.regs (g px)) Xs f)
    (hTb : VecListAt w x.mem (x.regs (g ptb)) Tb.get f)
    (hXb : ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) (hXd : ∀ X ∈ Xs, ∀ i j, ratDigits w (X i j) ≤ ℓ)
    (hTbb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β) (hTbd : ∀ t ∈ Tb, ∀ j, ratDigits w (t j) ≤ ℓ)
    (hfit : Fits w (f + alloc Xs.length Tb.length d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Xs.length Tb.length d β ℓ) ∧
      y.regs (g rk) = resRank Tb Xs ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (Xs.map (resVec Tb)).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc Xs.length Tb.length d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g ptb) = x.regs (g ptb) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hXs hTb hXb hXd hTbb hTbd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end ResRankW

end SingleExponentialLIP.WordRAM.HalvingToolsW
