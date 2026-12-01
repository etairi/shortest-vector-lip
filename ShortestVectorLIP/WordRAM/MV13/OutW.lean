import ShortestVectorLIP.WordRAM.MV13.Basic
import ShortestVectorLIP.WordRAM.OracleContracts

/-!
# [MV13] on the word RAM: the output table of a list of records

The word-RAM implementation of the Voronoi cell algorithm of Micciancio–Voulgaris ([MV13],
`ShortestVectorLIP.MV13.mv13Run`) keeps its lists of vectors as arrays of records (`VNListAt`: a
pointer to the vector and a pointer to its squared norm), while the contract `VoronoiCode`
(`WordRAM/OracleContracts.lean`) returns the list as the integer table of its rows
(`IntVecListAt`). The program `OutW` converts the first representation into the second: the header
cells `n, m` at the frontier, then, for every record `i`, the `m` entry pointers of its vector
copied into row `i` (`ArrayCopy`, via `copy_exec`). Every cell is written once, at a fresh
address; the integers are shared with the input. It works for the empty list too (the header
`0, m`). It proves no numbered lemma of the paper.

* `OutW.exec`: the table of `V` within `time n m = n (7 m + 16) + 12` instructions and cells
  (`n = |V|`), with `time_le : time n m ≤ 16 (n + 1) (m + 1)`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

namespace OutW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 40 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 40 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 40 := 2
/-- Constant one. -/
abbrev one : Fin 40 := 7
/-- Constant two. -/
abbrev two : Fin 40 := 8
/-- The loop index: the number of rows written. -/
abbrev idx : Fin 40 := 9
/-- The address of the next row. -/
abbrev dst : Fin 40 := 10
/-- Scratch. -/
abbrev tmp : Fin 40 := 11
/-- Input: the list of records (preserved). -/
abbrev pl : Fin 40 := 30
/-- Input: its length `n` (preserved). -/
abbrev nl : Fin 40 := 31
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 40 := 32
/-- The frontier. -/
abbrev frontier : Fin 40 := 33
/-- Output: the integer table. -/
abbrev res : Fin 40 := 34

/-- One row: the address of the vector of record `idx`, then its `m` entry pointers copied to
`dst`. -/
def body : Code .standard 40 := ram[
  tmp ← pl + idx; tmp ← *tmp; tmp ← *tmp;
  cSrc ← tmp; cDst ← dst; cLen ← len;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  dst ← dst + len; idx ← idx + one ]

/-- The loop over the records. -/
def loop : Code .standard 40 := .loop (.lt idx nl) body

/-- **A list of records as an integer table**: the header `n, m` at the frontier, then the rows. -/
def program : Code .standard 40 := ram[
  one ← #1; two ← #2;
  res ← frontier; *res ← nl; tmp ← res + one; *tmp ← len;
  dst ← res + two; idx ← #0;
  ⟪loop⟫;
  frontier ← dst ]

/-- The instruction bound of one row. -/
def bodyTime (m : ℕ) : ℕ := 7 * m + 12

/-- The instruction bound, also a bound on the cells allocated (`2 + n m`), for `n` records of
vectors of length `m`. -/
def time (n m : ℕ) : ℕ := n * (7 * m + 16) + 12

/-- `time` is monotone. -/
theorem time_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : time n m ≤ time n' m' := by
  unfold time
  gcongr

/-- **The closed form** of `time`. -/
theorem time_le (n m : ℕ) : time n m ≤ 16 * (n + 1) * (m + 1) := by
  unfold time
  nlinarith

/-- The entry `(i, j)` of the table of a list of vectors (`0` out of range). -/
def tabEntry {m : ℕ} (V : List (Fin m → ℤ)) (i j : ℕ) : ℤ := ext (V.getD i 0) j

/-- The entries of the table of `V` in range are those of the vectors of `V`. -/
theorem tabEntry_of_lt {m : ℕ} (V : List (Fin m → ℤ)) {i j : ℕ} (hi : i < V.length)
    (hj : j < m) : tabEntry V i j = V[i] ⟨j, hj⟩ := by
  rw [tabEntry, List.getD_eq_getElem _ _ hi, ext_of_lt _ hj]

/-- The invariant after `j` rows, for the data `x₀` at the start of the loop: the registers
outside the body's are those of `x₀`, the next row starts at `F + 2 + j m`, the cells below
`F + 2` are those of `x₀`, and row `i < j` holds the entry pointers of the vector of record `i`. -/
def Inv (x x₀ : Data 40) (F P m : ℕ) (j : ℕ) (y : Data 40) : Prop :=
  (∀ q : Fin 40, 7 ≤ q.val → q ≠ idx → q ≠ dst → q ≠ tmp → y.regs q = x₀.regs q) ∧
    y.regs dst = F + 2 + j * m ∧ (∀ a < F + 2, y.mem a = x₀.mem a) ∧
    ∀ i < j, ∀ c < m, y.mem (F + 2 + (i * m + c)) = x.mem (x.mem (x.mem (P + i)) + c)

/-- **One row.** -/
theorem body_step {w : ℕ} (x x₀ : Data 40) {m F P n : ℕ} {V : List (Fin m → ℤ)}
    (hV : VNListAt w x.mem P V F) (hn : V.length = n) (hx₀pl : x₀.regs pl = P)
    (hx₀len : x₀.regs len = m) (hx₀one : x₀.regs one = 1)
    (hx₀mem : ∀ a < F, x₀.mem a = x.mem a) (hfit : Fits w (F + 2 + n * m)) (h1 : Fits w 1)
    (y : Data 40) (hy : Inv x x₀ F P m (y.regs idx) y) (hlt : y.regs idx < n) :
    ∃ y', ExecWithin w body y y' (bodyTime m) ∧ Inv x x₀ F P m (y.regs idx + 1) y' ∧
      y'.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hreg, hdst, hlow, hrows⟩ := hy
  have e_pl : y.regs pl = P := by
    rw [hreg pl (by decide) (by decide) (by decide) (by decide), hx₀pl]
  have e_len : y.regs len = m := by
    rw [hreg len (by decide) (by decide) (by decide) (by decide), hx₀len]
  have e_one : y.regs one = 1 := by
    rw [hreg one (by decide) (by decide) (by decide) (by decide), hx₀one]
  have hjV : j < V.length := by omega
  obtain ⟨hR2, hRv, -⟩ := hV.get hjV
  have hPj : P + j < F := by have := hV.1; omega
  have hm1 : y.mem (P + j) = x.mem (P + j) := by rw [hlow _ (by omega), hx₀mem _ hPj]
  have hm2 : y.mem (x.mem (P + j)) = x.mem (x.mem (P + j)) := by
    rw [hlow _ (by omega), hx₀mem _ (by omega)]
  have hQ : x.mem (x.mem (P + j)) + m ≤ F := hRv.1
  have hjm : (j + 1) * m ≤ n * m := Nat.mul_le_mul_right _ hlt
  have hjm' : (j + 1) * m = j * m + m := Nat.succ_mul j m
  have hfP : Fits w (P + j) := hfit.of_le (by omega)
  have hfD : Fits w (F + 2 + j * m + m) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by have := hV.1; omega)
  unfold body
  wram_exec [e_pl, hj, hm1, hm2, hdst, e_len]
  refine WP.name fun y₁ hy₁ => ?_
  refine WP.of_spec (copy_exec (r := 40) (by norm_num) y₁ (S := x.mem (x.mem (P + j)))
    (D := F + 2 + j * m) (k := m) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hdst])
    (by subst hy₁; wram_simp [e_len]) h1 hfD (by omega)) ?_
  rintro y₂ ⟨hc₂, ho₂, hr₂⟩
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₂ : y₂.regs dst = F + 2 + j * m ∧ y₂.regs len = m ∧ y₂.regs idx = j ∧
      y₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hr₂ _ (by decide)]; subst hy₁; wram_simp [hdst, e_len, hj, e_one])
  obtain ⟨k₂d, k₂l, k₂i, k₂o⟩ := k₂
  wram_exec [k₂d, k₂l, k₂i, k₂o]
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · intro q hq h₁ h₂ h₃
    have c₁ : q ≠ cSrc := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ cDst := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ cLen := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp
    rw [hr₂ q hq]
    subst hy₁
    wram_simp
    exact hreg q hq h₁ h₂ h₃
  · wram_simp
    rw [hjm']
    ring
  · intro a ha
    wram_simp
    rw [ho₂ a (Or.inl (by omega)), em₁, hlow a ha]
  · intro i hi c hc
    wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hij | hij
    · have h₁ : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right _ hij
      have h₂ : (i + 1) * m = i * m + m := Nat.succ_mul i m
      rw [ho₂ _ (Or.inl (by omega)), em₁, hrows i hij c hc]
    · subst hij
      rw [show F + 2 + (i * m + c) = F + 2 + i * m + c by ring, hc₂ c hc, em₁,
        hlow _ (by omega), hx₀mem _ (by omega)]

/-- **A list of records as an integer table on the word RAM.** For a list of records of
`V : List (Fin m → ℤ)` at `pl` below the frontier `F` (`VNListAt`), its length in `nl` and `m` in
`len`, the program writes the integer table of the rows of `V` (`IntVecListAt`, the header
`|V|, m` and the shared entry pointers) at `F`, leaves its address in `res`, within
`time |V| m` instructions and cells. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 40) {m F P : ℕ} {V : List (Fin m → ℤ)}
    (hf : x.regs frontier = F) (hpl : x.regs pl = P) (hnl : x.regs nl = V.length)
    (hlen : x.regs len = m) (hV : VNListAt w x.mem P V F)
    (hfit : Fits w (F + time V.length m)) :
    ∃ y, ExecWithin w program x y (time V.length m) ∧
      IntVecListAt w y.mem (y.regs res) V (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time V.length m ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pl = P ∧ y.regs nl = V.length ∧
      y.regs len = m := by
  obtain ⟨n, hn⟩ : ∃ n, V.length = n := ⟨_, rfl⟩
  rw [hn] at hnl hfit ⊢
  have htime : time n m = 7 * (n * m) + 16 * n + 12 := by unfold time; ring
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfnm : Fits w (F + 2 + n * m) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hnl, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : x₁.regs pl = P ∧ x₁.regs len = m ∧ x₁.regs one = 1 ∧ x₁.regs idx = 0 ∧
      x₁.regs nl = n ∧ x₁.regs res = F ∧ x₁.regs frontier = F ∧ x₁.regs dst = F + 2 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpl, hlen, hnl, hf]
  obtain ⟨k₁pl, k₁len, k₁one, k₁idx, k₁nl, k₁res, k₁f, k₁dst⟩ := k₁
  have c₁ : x₁.mem F = n ∧ x₁.mem (F + 1) = m ∧ ∀ a < F, x₁.mem a = x.mem a := by
    subst hx₁
    refine ⟨?_, ?_, fun a ha => ?_⟩ <;> wram_simp [hf, hnl, hlen]
  obtain ⟨c₁F, c₁F1, c₁low⟩ := c₁
  have hI : Inv x x₁ F P m (x₁.regs idx) x₁ := by
    rw [k₁idx]
    refine ⟨fun _ _ _ _ _ => rfl, by rw [k₁dst]; ring, fun _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := nl) (N := n)
    (T := bodyTime m) (body := body) (Inv x x₁ F P m)
    (fun y hy => by rw [hy.1 nl (by decide) (by decide) (by decide) (by decide), k₁nl])
    (fun y hy hlt => body_step x x₁ hV hn k₁pl k₁len k₁one c₁low hfnm h1 y hy hlt)
    (by omega) hI
  rw [k₁idx, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hreg, hdst, hlow, hrows⟩ := hyI
  have e : y.regs res = F ∧ y.regs pl = P ∧ y.regs nl = n ∧ y.regs len = m := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rwa [hreg _ (by decide) (by decide) (by decide) (by decide)])
  obtain ⟨e_res, e_pl, e_nl, e_len⟩ := e
  wram_exec [hdst]
  have hbt : n * (bodyTime m + 2) = 7 * (n * m) + 14 * n := by unfold bodyTime; ring
  refine ⟨by rw [hbt, htime]; omega, ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hlow a (by omega), c₁low a ha],
    by wram_simp [e_pl], by wram_simp [e_nl], by wram_simp [e_len]⟩
  wram_simp [e_res, hdst]
  refine ⟨⟨n, m, Cslib.tabulateTable n m (tabEntry V)⟩,
    ⟨Cslib.isTableShape_tabulateTable _ _ _, by show F + 2 + n * m ≤ _; omega,
      by show y.mem F = n; rw [hlow F (by omega), c₁F],
      by show y.mem (F + 1) = m; rw [hlow (F + 1) (by omega), c₁F1], fun i hi j hj => ?_⟩,
    by rw [hn], rfl, fun i j => ?_⟩
  · have hi' : i < n := hi
    have hj' : j < m := hj
    have hiV : i < V.length := by omega
    show IntAt w y.mem (y.mem (F + 2 + (i * m + j)))
      (Cslib.rowEntry (Cslib.tabulateTable n m (tabEntry V)) i j) (F + 2 + n * m)
    rw [Cslib.rowEntry_tabulateTable_of_lt _ hi' hj', tabEntry_of_lt V hiV hj',
      hrows i hi' j hj']
    obtain ⟨hR2, hRv, -⟩ := hV.get hiV
    have hQ : x.mem (x.mem (P + i)) + m ≤ F := hRv.1
    have hlowx : ∀ a < F, y.mem a = x.mem a := fun a ha => by
      rw [hlow a (by omega), c₁low a ha]
    exact ((hRv.2 ⟨j, hj'⟩).mono_mem hlowx).mono (show F ≤ F + 2 + n * m by omega)
  · show Cslib.rowEntry (Cslib.tabulateTable n m (tabEntry V)) i j = V[i] j
    have hi' : (i : ℕ) < n := by have := i.2; omega
    rw [Cslib.rowEntry_tabulateTable_of_lt _ hi' j.2, tabEntry_of_lt V i.2 j.2]
    rfl

/-- `OutW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (x : Data r)
    {m F P : ℕ} {V : List (Fin m → ℤ)} (hf : x.regs (g frontier) = F)
    (hpl : x.regs (g pl) = P) (hnl : x.regs (g nl) = V.length) (hlen : x.regs (g len) = m)
    (hV : VNListAt w x.mem P V F) (hfit : Fits w (F + time V.length m)) :
    ∃ y, ExecWithin w (program.rename g) x y (time V.length m) ∧
      IntVecListAt w y.mem (y.regs (g res)) V (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + time V.length m ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g pl) = P ∧ y.regs (g nl) = V.length ∧
      y.regs (g len) = m ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hpl hnl hlen hV hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end OutW

end ShortestVectorLIP.WordRAM.MV13W

