import ShortestVectorLIP.Bab16.ColoredEntry
import ShortestVectorLIP.Algorithm.Oracles

/-!
# [Bab16]: the graph-isomorphism oracle, from graph-iso-lean

The cited algorithm [Bab16] of Step 1 of `Shell_D` (the base case, `spherical.tex`) is used as a
decision procedure for isomorphism of vertex-colored graphs (`Algorithm.GraphIsoOracle`). This
file gives the oracle `babOracle` and the closed program of graph-iso-lean's cost language that
computes it within the quasipolynomial bound (`babEntry_runs`), from which the word-RAM code is
compiled (`ShortestVectorLIP/WordRAM/Bab16/`).

* **The input** `babInput Γ Δ`: for each graph, its number of vertices and its colored string
  `babStr` (`ColoredEntry.lean`): the `n` color keys, then the `n²` adjacency bits in the order
  `u n + v` (the order of `WordRAM.ColoredGraphAt`). The key of a color is the index of its first
  occurrence in `colorList Γ Δ` (the colors of `Γ`, then those of `Δ`), so it is computed by
  equality comparisons of colors only, and two colors are equal exactly when their keys are
  (`colorKey_eq_iff`). Layout and magnitudes: `size_babStr`, `get_babStr_vertex`,
  `get_babStr_pair`, `get_babStr_of_le`, `babInput_le` (every number of the input is at most
  `Γ.n + Δ.n`).
* **The oracle** `babOracle`: `run Γ Δ` decides whether a colored isomorphism `Fin Γ.n ≃ Fin Δ.n`
  exists (`babRun`), for all graphs, simple or not; its specification `run_iff` holds for all
  graphs (`babOracle_run_iff`).
* **The program** (`babEntry_runs`): there is `c` such that for all colored graphs `Γ`, `Δ`, the
  closed entry `babEntry` on `babInput Γ Δ`, inside graph-iso-lean's closed solver
  `qpSolver 192 181`, runs over the empty signature to `babOracle.run Γ Δ` with local cost at
  most `2^{c (⌊log₂ (Γ.n + Δ.n)⌋ + 1)⁸}`. Its correctness is graph-iso-lean's
  `GraphIso.Wielandt.mainSolve_final` with the colored reduction `iso_cStr`. The constant comes
  from the existential of `mainSolve_final` (as `256 c + 23`), so it is not computed here.
-/

namespace ShortestVectorLIP.Bab16

open Equiv GraphIso GraphIso.Cost GraphIso.Main GraphIso.Sims Algorithm

/-! ### Color keys -/

section Keys

variable (Γ Δ : ColoredGraph)

/-- The colors of `Γ`, then those of `Δ`. -/
def colorList : List ℕ := List.ofFn Γ.color ++ List.ofFn Δ.color

/-- The key of a color: the index of its first occurrence in `colorList Γ Δ`. -/
def colorKey (c : ℕ) : ℕ := (colorList Γ Δ).idxOf c

theorem length_colorList : (colorList Γ Δ).length = Γ.n + Δ.n := by
  simp [colorList]

theorem color_mem_colorList_left (u : Fin Γ.n) : Γ.color u ∈ colorList Γ Δ :=
  List.mem_append_left _ (List.mem_ofFn.2 ⟨u, rfl⟩)

theorem color_mem_colorList_right (v : Fin Δ.n) : Δ.color v ∈ colorList Γ Δ :=
  List.mem_append_right _ (List.mem_ofFn.2 ⟨v, rfl⟩)

variable {Γ Δ}

theorem colorKey_lt {c : ℕ} (hc : c ∈ colorList Γ Δ) : colorKey Γ Δ c < Γ.n + Δ.n := by
  rw [← length_colorList]
  exact List.idxOf_lt_length_of_mem hc

/-- Two listed colors are equal exactly when their keys are. -/
theorem colorKey_eq_iff {c d : ℕ} (hc : c ∈ colorList Γ Δ) (hd : d ∈ colorList Γ Δ) :
    colorKey Γ Δ c = colorKey Γ Δ d ↔ c = d := by
  constructor
  · intro h
    have hc' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)
    have hd' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hd)
    simp only [colorKey] at h
    simp only [h] at hc'
    exact hc'.symm.trans hd'
  · rintro rfl
    rfl

end Keys

/-! ### The input -/

section Input

/-- The colored string of `Γ` with the color keys `k`: `k (Γ.color u)` at the vertex `u`, and the
adjacency bit of `(u, v)` at `Γ.n + (u Γ.n + v)`. -/
def babStr (Γ : ColoredGraph) (k : ℕ → ℕ) : StrData := cStr Γ.n Γ.adj fun u => k (Γ.color u)

/-- **The input of the closed entry**: for each graph, its number of vertices and its colored
string, with the color keys of `colorKey Γ Δ`. -/
def babInput (Γ Δ : ColoredGraph) : Ty.babInput.denote :=
  ((Γ.n, babStr Γ (colorKey Γ Δ)), (Δ.n, babStr Δ (colorKey Γ Δ)))

variable (Γ : ColoredGraph) (k : ℕ → ℕ)

theorem size_babStr : (babStr Γ k).size = Γ.n + Γ.n * Γ.n := size_cStr _ _

theorem get_babStr_vertex (u : Fin Γ.n) : GraphIso.get (babStr Γ k) u = k (Γ.color u) :=
  get_cStr_vertex _ _ u

theorem get_babStr_pair (u v : Fin Γ.n) :
    GraphIso.get (babStr Γ k) (Γ.n + ((u : ℕ) * Γ.n + v)) = (Γ.adj u v).toNat :=
  get_cStr_pair _ _ u v

theorem get_babStr_of_le {p : ℕ} (hp : Γ.n + Γ.n * Γ.n ≤ p) : GraphIso.get (babStr Γ k) p = 0 :=
  get_cStr_of_le _ _ hp

/-- Every entry of a colored string is at most `m` when every key is and `1 ≤ m` (if there is a
vertex). -/
theorem get_cStr_le {n : ℕ} (adj : Fin n → Fin n → Bool) (key : Fin n → ℕ) {m : ℕ}
    (hkey : ∀ u, key u ≤ m) (hm : 0 < n → 1 ≤ m) (i : ℕ) : GraphIso.get (cStr n adj key) i ≤ m := by
  by_cases hi : i < n + n * n
  · obtain ⟨s, hs⟩ := (ptEquiv n).surjective ⟨i, hi⟩
    have h := denote_cStr_pt adj key s
    rw [hs] at h
    change GraphIso.get _ i = _ at h
    rw [h]
    rcases s with u | ⟨u, v⟩
    · exact hkey u
    · have := hm (Nat.lt_of_le_of_lt (Nat.zero_le _) u.2)
      show (adj u v).toNat ≤ m
      exact (Bool.toNat_le _).trans this
  · rw [get_cStr_of_le adj key (by omega)]
    exact Nat.zero_le _

/-- **Magnitudes of the input**: both vertex counts and every entry of both strings are at most
`Γ.n + Δ.n`. -/
theorem babInput_le (Γ Δ : ColoredGraph) :
    (babInput Γ Δ).1.1 ≤ Γ.n + Δ.n ∧ (babInput Γ Δ).2.1 ≤ Γ.n + Δ.n ∧
      (∀ i, GraphIso.get (babInput Γ Δ).1.2 i ≤ Γ.n + Δ.n) ∧
      ∀ i, GraphIso.get (babInput Γ Δ).2.2 i ≤ Γ.n + Δ.n := by
  refine ⟨Nat.le_add_right _ _, Nat.le_add_left _ _, fun i => ?_, fun i => ?_⟩
  · exact get_cStr_le _ _ (fun u => (colorKey_lt (color_mem_colorList_left Γ Δ u)).le)
      (fun h => by omega) i
  · exact get_cStr_le _ _ (fun v => (colorKey_lt (color_mem_colorList_right Γ Δ v)).le)
      (fun h => by omega) i

end Input

/-! ### The oracle -/

section Oracle

/-- Colored isomorphism is decidable (by enumeration). -/
instance decidableIsIso (Γ Δ : ColoredGraph) (e : Fin Γ.n ≃ Fin Δ.n) :
    Decidable (Γ.IsIso Δ e) :=
  inferInstanceAs
    (Decidable ((∀ u v, Δ.adj (e u) (e v) = Γ.adj u v) ∧ ∀ u, Δ.color (e u) = Γ.color u))

/-- The decision: is there a colored isomorphism from `Γ` to `Δ`? -/
def babRun (Γ Δ : ColoredGraph) : Bool := decide (∃ e : Fin Γ.n ≃ Fin Δ.n, Γ.IsIso Δ e)

/-- **[Bab16] as an oracle**: the decision `babRun`, computed by the closed program `babEntry`
(`babEntry_runs`). -/
def babOracle : GraphIsoOracle where
  run := babRun
  run_iff _ _ _ _ := decide_eq_true_iff

/-- The specification holds for all colored graphs, simple or not. -/
theorem babOracle_run_iff (Γ Δ : ColoredGraph) :
    babOracle.run Γ Δ = true ↔ ∃ e : Fin Γ.n ≃ Fin Δ.n, Γ.IsIso Δ e :=
  decide_eq_true_iff

/-- On equal vertex sets, the colored isomorphisms of the strings are the colored isomorphisms
of the graphs. -/
theorem exists_cIso_iff {n : ℕ} (a b : Fin n → Fin n → Bool) (col col' : Fin n → ℕ) :
    (∃ φ, CIso n a b (fun u => colorKey ⟨n, a, col⟩ ⟨n, b, col'⟩ (col u))
        (fun u => colorKey ⟨n, a, col⟩ ⟨n, b, col'⟩ (col' u)) φ) ↔
      ∃ e : Fin n ≃ Fin n, ColoredGraph.IsIso ⟨n, a, col⟩ ⟨n, b, col'⟩ e := by
  refine exists_congr fun φ => and_congr Iff.rfl (forall_congr' fun u => ?_)
  exact colorKey_eq_iff (color_mem_colorList_right ⟨n, a, col⟩ ⟨n, b, col'⟩ (φ u))
    (color_mem_colorList_left ⟨n, a, col⟩ ⟨n, b, col'⟩ u)

/-- `10 ≤ 2^{(256 c + 23) (L + 1)⁸}`. -/
theorem ten_le_bound (c L : ℕ) : 10 ≤ 2 ^ ((256 * c + 23) * (L + 1) ^ 8) := by
  have h1 : 1 ≤ (L + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h2 : 4 ≤ (256 * c + 23) * (L + 1) ^ 8 := by nlinarith
  calc 10 ≤ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ ((256 * c + 23) * (L + 1) ^ 8) := Nat.pow_le_pow_right (by norm_num) h2

/-- **The entry computes the oracle**, before substitution, within
`2^{(256 c + 23) (⌊log₂ (Γ.n + Δ.n)⌋ + 1)⁸}` for a constant `c` of `MainBound`. -/
theorem babEntryPre_runs {c : ℕ} (hc : MainBound c) (Γ Δ : ColoredGraph) :
    RunsWithin ssCtx (mainBody (thrQP 192 181) Ty.denote)
      (babEntryPre Ty.unit Ty.denote (babInput Γ Δ)) (babOracle.run Γ Δ)
      (2 ^ ((256 * c + 23) * (Nat.log 2 (Γ.n + Δ.n) + 1) ^ 8)) := by
  by_cases h : Γ.n = Δ.n
  · rcases Γ with ⟨n, a, col⟩
    rcases Δ with ⟨m, b, col'⟩
    dsimp only at h
    subst h
    obtain ⟨ans, hrun, hok⟩ := babEntryPre_runs_eq hc n
      (babStr ⟨n, a, col⟩ (colorKey ⟨n, a, col⟩ ⟨n, b, col'⟩))
      (babStr ⟨n, b, col'⟩ (colorKey ⟨n, a, col⟩ ⟨n, b, col'⟩))
    have hv : ans.isSome = babOracle.run ⟨n, a, col⟩ ⟨n, b, col'⟩ := by
      rw [Bool.eq_iff_iff, isSome_iff_cIso hok, babOracle_run_iff]
      exact exists_cIso_iff a b col col'
    refine (hv ▸ hrun).mono ?_
    dsimp only
    have h1 := babOverhead_le_encCost n
    have h2 := gi_cost_le n c
    have h3 : 2 ^ ((256 * c + 23) * (Recursion.lam n + 1) ^ 8) ≤
        2 ^ ((256 * c + 23) * (Nat.log 2 (n + n) + 1) ^ 8) := by
      refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_)
      exact Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.le_add_right n n)) 1) 8
    omega
  · have hv : babOracle.run Γ Δ = false := by
      rw [Bool.eq_false_iff, ne_eq, babOracle_run_iff]
      rintro ⟨e, -⟩
      exact h (Fin.equiv_iff_eq.1 ⟨e⟩)
    rw [hv]
    exact (babEntryPre_runs_ne h _ _).mono (ten_le_bound c _)

/-- **[Bab16] by graph-iso-lean, in its cost language.** There is `c` such that for all
vertex-colored graphs `Γ`, `Δ` (simple or not, of any sizes), the closed entry `babEntry` on
`babInput Γ Δ`, inside the closed solver `qpSolver 192 181` (Schreier–Sims substituted, over the
empty signature), runs to `babOracle.run Γ Δ` with local cost at most
`2^{c (⌊log₂ (Γ.n + Δ.n)⌋ + 1)⁸}`. -/
theorem babEntry_runs :
    ∃ c, ∀ Γ Δ : ColoredGraph, ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O ((qpSolver 192 181).proc Ty.denote) (babEntry Ty.denote (babInput Γ Δ))
          (babOracle.run Γ Δ) tr ∧
        Trace.localCost tr ≤ 2 ^ (c * (Nat.log 2 (Γ.n + Δ.n) + 1) ^ 8) := by
  obtain ⟨c, hc⟩ := exists_mainBound
  exact ⟨256 * c + 23, fun Γ Δ => babEntry_runs_of (babEntryPre_runs hc Γ Δ)⟩

end Oracle

end ShortestVectorLIP.Bab16
