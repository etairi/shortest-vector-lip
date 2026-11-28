import SingleExponentialLIP.WordRAM.Machine.AsmPhase

/-!
# Lemma 18 on the word RAM: the distinct entries of a list of vectors

Continuation of `AsmPhase.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here.

* `listDigits w L`: the largest digit count of an entry of a list of vectors (a size in digit
  counts, as the time bounds require).
* **`DedupW`** (`DedupW.exec`): the list `L.dedup` of a list of vectors (`VecListAt`, the vectors
  shared), by the duplicate flags of `Step4CoW.KeyFilterW` (an entry is kept iff it does not occur
  later, `Step4CoW.dedupUpTo_length`). Used for the counts `|T.pts.dedup|`, `|T.pts'.dedup|` of the
  tests of the assembly and for the new labels `(Y.map π₁).dedup`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-! ### Sizes -/

section Sizes

/-- The largest digit count of an entry of a vector. -/
def vecDigits (w : ℕ) {k : ℕ} (v : Vec k) : ℕ := Finset.univ.sup fun i => ratDigits w (v i)

/-- The largest digit count of an entry of a vector of the list. -/
def listDigits (w : ℕ) {k : ℕ} (L : List (Vec k)) : ℕ := (L.map (vecDigits w)).foldr max 0

/-- An entry has at most `vecDigits` digits. -/
theorem ratDigits_le_vecDigits (w : ℕ) {k : ℕ} (v : Vec k) (i : Fin k) :
    ratDigits w (v i) ≤ vecDigits w v :=
  Finset.le_sup (f := fun i => ratDigits w (v i)) (Finset.mem_univ i)

/-- A value of the list is at most the maximum. -/
theorem le_foldr_max {γ : Type*} (g : γ → ℕ) : ∀ {L : List γ} {a : γ}, a ∈ L →
    g a ≤ (L.map g).foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | b :: L, a, h => by
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact le_max_left _ _
    · exact (le_foldr_max g h').trans (le_max_right _ _)

/-- An entry of a vector of the list has at most `listDigits` digits. -/
theorem ratDigits_le_listDigits (w : ℕ) {k : ℕ} {L : List (Vec k)} {u : Vec k} (hu : u ∈ L)
    (i : Fin k) : ratDigits w (u i) ≤ listDigits w L :=
  (ratDigits_le_vecDigits w u i).trans (le_foldr_max (vecDigits w) hu)

end Sizes

/-! ### The distinct entries -/

namespace DedupW

open Step4CoW

/-- Input: the list (preserved). -/
abbrev pl : Fin 120 := 102
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 120 := 103
/-- The first free address. -/
abbrev frontier : Fin 120 := 104
/-- Output: the address of the list of distinct entries. -/
abbrev res : Fin 120 := 105
/-- Constant one. -/
abbrev one : Fin 120 := 106
/-- Constant two. -/
abbrev two : Fin 120 := 107
/-- The length of the list. -/
abbrev len : Fin 120 := 108
/-- The loop index. -/
abbrev ii : Fin 120 := 109
/-- The head of the chain. -/
abbrev hd : Fin 120 := 110
/-- The number of entries kept. -/
abbrev cnt : Fin 120 := 111
/-- Scratch. -/
abbrev t : Fin 120 := 112
/-- Scratch. -/
abbrev s : Fin 120 := 113
/-- Scratch. -/
abbrev u : Fin 120 := 114
/-- The dimension of the vectors. -/
abbrev dim : Fin 120 := 115

/-- Bank register `KeyFilterW.px`. -/
abbrev kPx : Fin 120 := 87
/-- Bank register `KeyFilterW.pk`. -/
abbrev kPk : Fin 120 := 88
/-- Bank register `KeyFilterW.ii`. -/
abbrev kIi : Fin 120 := 89
/-- Bank register `KeyFilterW.beta`. -/
abbrev kBeta : Fin 120 := 90
/-- Bank register `KeyFilterW.frontier`. -/
abbrev kFrontier : Fin 120 := 91
/-- Bank register `KeyFilterW.dup`. -/
abbrev kDup : Fin 120 := 99
/-- Bank register `ChainToArray.hd`. -/
abbrev aHd : Fin 120 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt : Fin 120 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier : Fin 120 := 2

/-- The bank of `KeyFilterW`. -/
abbrev bK : Fin 102 → Fin 120 := natBank (by norm_num)
/-- The bank of `ChainToArray`. -/
abbrev bZ : Fin 10 → Fin 120 := natBank (by norm_num)

/-- One entry `L[i]`: whether it occurs later (`KeyFilterW`, whose output is discarded), and if
not, its pointer pushed on the chain. -/
def body : Code .standard 120 := ram[
  kPx ← pl; kPk ← pl; kIi ← ii; kBeta ← beta; kFrontier ← frontier;
  ⟪KeyFilterW.program.rename bK⟫;
  t ← kDup;
  if t = one then [ t ← t ] else [
    t ← pl + two; t ← t + ii; s ← *t;
    t ← frontier; *t ← s; u ← t + one; *u ← hd; hd ← t; frontier ← u + one;
    cnt ← cnt + one ];
  ii ← ii + one ]

/-- **The distinct entries**: the entries that do not occur later, on a chain, then the list
`[cnt, dim, …]` from the chain. -/
def program : Code .standard 120 := ram[
  one ← #1; two ← #2; len ← *pl; t ← pl + one; dim ← *t; hd ← #0; cnt ← #0; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  res ← frontier; *res ← cnt; t ← res + one; *t ← dim; frontier ← res + two;
  aHd ← hd; aCnt ← cnt; aFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename bZ⟫;
  frontier ← aFrontier ]

/-- The instruction bound of one entry (also a bound on its cells). -/
def stepTime (k N ℓ : ℕ) : ℕ := KeyFilterW.time k N ℓ + KeyFilterW.alloc N ℓ + 30

/-- **The instruction bound** (also a bound on the cells), for `N` entries of dimension `k` and
at most `ℓ` digits. -/
def time (k N ℓ : ℕ) : ℕ := N * (stepTime k N ℓ + 12) + 40

/-- **The invariant of the loop** after `i` entries: the registers, the frontier `f + 2 cnt`, the
memory below `f`, and a chain of the entries of `dedupUpTo L i`. -/
def Inv {k : ℕ} (w : ℕ) (x : Data 120) (L : List (Vec k)) (f i : ℕ) (y : Data 120) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs len = L.length ∧ y.regs dim = k ∧ y.regs cnt = (dedupUpTo L i).length ∧
    y.regs frontier = f + 2 * (dedupUpTo L i).length ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem (y.regs cnt) (y.regs hd) v (y.regs frontier) ∧
      ∀ (e : ℕ) (he : e < (dedupUpTo L i).length), VecAt w x.mem (v e) (dedupUpTo L i)[e] f

/-- A repeated entry adds nothing. -/
theorem dedupUpTo_succ_of_mem {γ : Type*} [DecidableEq γ] {L : List γ} {i : ℕ}
    (hi : i < L.length) (h : L[i] ∈ L.drop (i + 1)) : dedupUpTo L (i + 1) = dedupUpTo L i := by
  rw [dedupUpTo_succ L hi, ite_eq_left h, List.append_nil]

/-- An entry that does not occur later is kept. -/
theorem dedupUpTo_succ_of_not_mem {γ : Type*} [DecidableEq γ] {L : List γ} {i : ℕ}
    (hi : i < L.length) (h : L[i] ∉ L.drop (i + 1)) :
    dedupUpTo L (i + 1) = dedupUpTo L i ++ [L[i]] := by
  rw [dedupUpTo_succ L hi, ite_eq_right h]

/-- A repeated entry keeps the invariant. -/
theorem inv_dup {w k : ℕ} {x : Data 120} {L : List (Vec k)} {f i : ℕ} (hi : i < L.length)
    (h : L[i] ∈ L.drop (i + 1)) {y y' : Data 120} (hy : Inv w x L f i y)
    (r_pl : y'.regs pl = y.regs pl) (r_beta : y'.regs beta = y.regs beta)
    (r_one : y'.regs one = y.regs one) (r_two : y'.regs two = y.regs two)
    (r_len : y'.regs len = y.regs len) (r_dim : y'.regs dim = y.regs dim)
    (r_cnt : y'.regs cnt = y.regs cnt) (r_fr : y'.regs frontier = y.regs frontier)
    (r_hd : y'.regs hd = y.regs hd) (hmem : ∀ a < y.regs frontier, y'.mem a = y.mem a) :
    Inv w x L f (i + 1) y' := by
  obtain ⟨g_pl, g_beta, g_one, g_two, g_len, g_dim, g_cnt, g_fr, g_mem, v, hcv, hent⟩ := hy
  unfold Inv
  rw [dedupUpTo_succ_of_mem hi h]
  refine ⟨r_pl.trans g_pl, r_beta.trans g_beta, r_one.trans g_one, r_two.trans g_two,
    r_len.trans g_len, r_dim.trans g_dim, r_cnt.trans g_cnt, r_fr.trans g_fr,
    fun a ha => by rw [hmem a (by omega), g_mem a ha], v, ?_, hent⟩
  rw [r_cnt, r_hd, r_fr]
  exact hcv.mono_mem hmem

/-- A new entry, its pointer `P` pushed at the frontier, keeps the invariant. -/
theorem inv_new {w k : ℕ} {x : Data 120} {L : List (Vec k)} {f i : ℕ} (hi : i < L.length)
    (h : L[i] ∉ L.drop (i + 1)) {y y' : Data 120} {P : ℕ} (hy : Inv w x L f i y)
    (hP : VecAt w x.mem P L[i] f)
    (r_pl : y'.regs pl = y.regs pl) (r_beta : y'.regs beta = y.regs beta)
    (r_one : y'.regs one = y.regs one) (r_two : y'.regs two = y.regs two)
    (r_len : y'.regs len = y.regs len) (r_dim : y'.regs dim = y.regs dim)
    (r_cnt : y'.regs cnt = y.regs cnt + 1) (r_fr : y'.regs frontier = y.regs frontier + 2)
    (r_hd : y'.regs hd = y.regs frontier) (c₀ : y'.mem (y.regs frontier) = P)
    (c₁ : y'.mem (y.regs frontier + 1) = y.regs hd)
    (hmem : ∀ a < y.regs frontier, y'.mem a = y.mem a) :
    Inv w x L f (i + 1) y' := by
  obtain ⟨g_pl, g_beta, g_one, g_two, g_len, g_dim, g_cnt, g_fr, g_mem, v, hcv, hent⟩ := hy
  have hL := dedupUpTo_succ_of_not_mem hi h
  have hlen : (dedupUpTo L (i + 1)).length = (dedupUpTo L i).length + 1 := by
    rw [hL, List.length_append, List.length_singleton]
  refine ⟨r_pl.trans g_pl, r_beta.trans g_beta, r_one.trans g_one, r_two.trans g_two,
    r_len.trans g_len, r_dim.trans g_dim, by rw [r_cnt, g_cnt, hlen], by rw [r_fr, g_fr, hlen]; ring,
    fun a ha => by rw [hmem a (by omega), g_mem a ha],
    Function.update v (dedupUpTo L i).length P, ?_, fun e he => ?_⟩
  · rw [r_cnt, r_hd, r_fr, g_cnt]
    exact DichotomyW.ChainAt.push (by rw [← g_cnt]; exact hcv) (le_refl _) hmem c₀ c₁ (by omega)
  · rw [hlen] at he
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he' | he'
    · rw [Function.update_of_ne (Nat.ne_of_lt he')]
      have h₁ : (dedupUpTo L (i + 1))[e]'(by rw [hlen]; omega) = (dedupUpTo L i)[e] := by
        simp only [hL]
        exact List.getElem_append_left he'
      rw [h₁]; exact hent e he'
    · subst he'
      rw [Function.update_self]
      have h₁ : (dedupUpTo L (i + 1))[(dedupUpTo L i).length]'(by rw [hlen]; omega) = L[i] := by
        simp only [hL]
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
      rw [h₁]; exact hP

set_option maxHeartbeats 4000000 in
/-- **One entry.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) {k : ℕ} (x : Data 120) {L : List (Vec k)} {f : ℕ}
    (hL : VecListAt w x.mem (x.regs pl) L.get f)
    (hfit : Fits w (f + time k L.length (listDigits w L))) (y : Data 120)
    (hy : Inv w x L f (y.regs ii) y) (hlt : y.regs ii < L.length) :
    ∃ y', ExecWithin w body y y' (stepTime k L.length (listDigits w L)) ∧
      Inv w x L f (y.regs ii + 1) y' ∧ y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hInv := hy
  obtain ⟨g_pl, g_beta, g_one, g_two, g_len, g_dim, g_cnt, g_fr, g_mem, v, hcv, hent⟩ := hy
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hL g_pl
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hdl : (dedupUpTo L i).length ≤ i := length_dedupUpTo_le L i
  have hFF : F = f + 2 * (dedupUpTo L i).length := by rw [← hF, g_fr]
  have hst : stepTime k L.length (listDigits w L) = KeyFilterW.time k L.length (listDigits w L) +
      KeyFilterW.alloc L.length (listDigits w L) + 30 := rfl
  have htm : time k L.length (listDigits w L) =
      L.length * (stepTime k L.length (listDigits w L) + 12) + 40 := rfl
  have hNS : (i + 1) * (stepTime k L.length (listDigits w L) + 12) ≤
      L.length * (stepTime k L.length (listDigits w L) + 12) :=
    Nat.mul_le_mul_right _ (by omega)
  have h12 : i * 12 ≤ i * (stepTime k L.length (listDigits w L) + 12) :=
    Nat.mul_le_mul_left i (by omega)
  have hsucc : (i + 1) * (stepTime k L.length (listDigits w L) + 12) =
      i * (stepTime k L.length (listDigits w L) + 12) +
        (stepTime k L.length (listDigits w L) + 12) := Nat.succ_mul _ _
  have hfitK : Fits w (F + KeyFilterW.alloc L.length (listDigits w L)) :=
    hfit.of_le (by omega)
  have hLy : VecListAt w y.mem PL L.get F := Proj.vecListAt_mono (hL.mono_mem g_mem) (by omega)
  have hPf : PL + 1 + L.length < f := hL.1
  have hyP : y.mem (PL + 2 + i) = x.mem (PL + 2 + i) := g_mem _ (by omega)
  have hPi : VecAt w x.mem (x.mem (PL + 2 + i)) L[i] f := hL.2.2.2 ⟨i, hlt⟩
  unfold body
  wram_exec [g_pl, hi, g_beta, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK KeyFilterW.px) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bK KeyFilterW.pk) = PL := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bK KeyFilterW.ii) = i := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bK KeyFilterW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bK KeyFilterW.frontier) = F := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 120, 102 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ kPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ kPk := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ kIi := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (KeyFilterW.exec_rename bK (natBank_injective _) hw x₁ (X := L) (K := L) (i := i)
    (f := F) (ℓ := listDigits w L) rfl hlt a₄ a₅ a₃ (by rw [a₁, em₁]; exact hLy)
    (by rw [a₂, em₁]; exact hLy) (fun u hu j => ratDigits_le_listDigits w hu j) hfitK)
    with y₁ ⟨-, -, hdup₁, -, hmem₁, -, -, -, -, hout₁⟩
  have k₁ : ∀ q : Fin 120, 102 ≤ q.val → y₁.regs q = y.regs q :=
    fun q hq => (hout₁ q (natBank_ne _ hq)).trans (g₁ q hq)
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pl : y₁.regs pl = PL := by rw [k₁ pl (by decide), g_pl]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), g_one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), g_two]
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide), hi]
  have y₁fr : y₁.regs frontier = F := by rw [k₁ frontier (by decide), hF]
  have y₁hd : y₁.regs hd = y.regs hd := k₁ hd (by decide)
  have y₁cnt : y₁.regs cnt = y.regs cnt := k₁ cnt (by decide)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  by_cases hdup : L[i] ∈ L.drop (i + 1)
  · have hd₁ : y₁.regs kDup = 1 := by
      have := hdup₁
      simp only [ite_eq_left hdup] at this
      exact this
    wram_exec [hd₁, y₁one, y₁ii]
    refine ⟨inv_dup hlt hdup hInv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun a ha => ?_), by wram_simp⟩
    all_goals wram_simp [k₁ beta (by decide), k₁ len (by decide), k₁ dim (by decide), y₁pl,
      y₁one, y₁two, y₁fr, y₁hd, y₁cnt, g_pl, g_one, g_two, hF]
    exact hm₁ a (by rw [← hF]; exact ha)
  · have hd₁ : y₁.regs kDup ≠ 1 := by
      have := hdup₁
      simp only [ite_eq_right hdup] at this
      have h0 : y₁.regs kDup = 0 := this
      omega
    have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
    have fF2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
    have fP2 : Fits w (PL + 2) := hfit.of_le (by omega)
    have fP3 : Fits w (PL + 2 + i) := hfit.of_le (by omega)
    have fc : Fits w (y.regs cnt + 1) := hfit.of_le (by omega)
    have hyP₁ : y₁.mem (PL + 2 + i) = x.mem (PL + 2 + i) := by
      rw [hm₁ _ (by omega), hyP]
    wram_exec [hd₁, y₁one, y₁ii, y₁pl, y₁two, hyP₁, y₁fr, y₁hd, y₁cnt]
    refine ⟨inv_new hlt hdup hInv hPi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun a ha => ?_),
      by wram_simp⟩
    all_goals wram_simp [k₁ beta (by decide), k₁ len (by decide), k₁ dim (by decide), y₁pl,
      y₁one, y₁two, y₁fr, y₁hd, y₁cnt, g_pl, g_one, g_two, hF]
    exact hm₁ a (by rw [← hF]; exact ha)

set_option maxHeartbeats 4000000 in
/-- **The distinct entries on the word RAM.** For `w ≥ 2` and a list `L` of vectors at `pl`
(`VecListAt`) below the frontier `f`, with `f + time k |L| (listDigits w L)` fitting a word, the
program leaves at `res` the list `L.dedup` (`VecListAt`, sharing the vectors of `L`), within
`time k |L| (listDigits w L)` instructions; in the shape `CitedRun` (`pl`, `beta` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) {k : ℕ} (x : Data 120) {L : List (Vec k)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hL : VecListAt w x.mem (x.regs pl) L.get f)
    (hfit : Fits w (f + time k L.length (listDigits w L))) :
    CitedRun w program x frontier [pl, beta] f (time k L.length (listDigits w L)) fun y =>
      VecListAt w y.mem (y.regs res) L.dedup.get (y.regs frontier) := by
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  have hL' := hL
  rw [hPL] at hL'
  obtain ⟨hL0, hL1, hL2, -⟩ := hL'
  have htm : time k L.length (listDigits w L) =
      L.length * (stepTime k L.length (listDigits w L) + 12) + 40 := rfl
  have hB : L.length * (stepTime k L.length (listDigits w L) + 2) + 10 * L.length =
      L.length * (stepTime k L.length (listDigits w L) + 12) := by ring
  have h12 : L.length * 12 ≤ L.length * (stepTime k L.length (listDigits w L) + 12) :=
    Nat.mul_le_mul_left _ (by omega)
  have hdl : L.dedup.length ≤ L.length := (List.dedup_sublist L).length_le
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have fp1 : Fits w (PL + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPL, hL1, hL2]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hd0 : dedupUpTo L 0 = [] := rfl
  have hI₀ : Inv w x L f (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold Inv
    rw [hd0]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => 0, ?_, fun e he => ?_⟩
    · wram_simp
    · wram_simp; exact hbeta
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp; rfl
    · wram_simp; rw [hf]; rfl
    · wram_simp
    · wram_simp; trivial
    · exact absurd he (by simp)
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := L.length) (body := body) (Inv w x L f) (fun y hy => hy.2.2.2.2.1)
    (body_exec hw x hL hfit) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pl, g_beta, g_one, g_two, g_len, g_dim, g_cnt, g_fr, g_mem₂, v, hcv, hent⟩ := hPy
  rw [dedupUpTo_length] at g_cnt g_fr hent
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hcv g_fr
  rw [g_cnt] at hcv
  have f₃ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F₂ + 2) := hfit.of_le (by omega)
  wram_exec [hF₂, g_one, g_two, g_dim]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
  have c₀ : x₃.mem F₂ = L.dedup.length := by subst hx₃; wram_simp [g_cnt]
  have c₁ : x₃.mem (F₂ + 1) = k := by subst hx₃; wram_simp [g_dim]
  have r₃ : ∀ q : Fin 120, 102 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier →
      x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ aHd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have x₃res : x₃.regs res = F₂ := by subst hx₃; wram_simp [hF₂]
  have b₁ : x₃.regs (bZ DichotomyW.ChainToArray.hd) = y₂.regs hd := by subst hx₃; wram_simp
  have b₂ : x₃.regs (bZ DichotomyW.ChainToArray.cnt) = L.dedup.length := by
    subst hx₃; wram_simp [g_cnt]
  have b₃ : x₃.regs (bZ DichotomyW.ChainToArray.frontier) = F₂ + 2 := by
    subst hx₃; wram_simp [hF₂]
  have hct : DichotomyW.ChainToArray.time L.dedup.length = L.dedup.length * 10 + 8 := rfl
  wram_call (DichotomyW.ChainToArray.exec (x₃.comap bZ) (v := v) (h := y₂.regs hd)
    (N := L.dedup.length) (f := F₂ + 2) b₁ b₂ b₃
    ((hcv.mono_mem fun a ha => em₃ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨-, hfr₃, hval₃, hmem₃⟩, hout₃⟩
  have hfr₃' : y₃.regs aFrontier = F₂ + 2 + L.dedup.length := hfr₃
  have k₃ : ∀ q : Fin 120, 102 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₃ : ∀ a < F₂ + 2, y₃.mem a = x₃.mem a := hmem₃
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), em₃ a (by omega), g_mem₂ a ha]
  have y₃res : y₃.regs res = F₂ := by rw [k₃ res (by decide), x₃res]
  have hV : VecListAt w y₃.mem F₂ L.dedup.get (F₂ + 2 + L.dedup.length) := by
    refine vecListAt_iff.2 ⟨⟨by omega, le_refl _, by rw [hm₃ F₂ (by omega), c₀],
      fun j hj => ?_⟩, by rw [hm₃ (F₂ + 1) (by omega), c₁]⟩
    rw [hval₃ j hj]
    exact (vecRep k).mono ((vecRep k).mono_mem (hent j hj) hmx) (by omega)
  wram_exec [hfr₃']
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · wram_simp; rw [y₃res]; exact hV
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp
      rw [k₃ pl (by decide), r₃ pl (by decide) (by decide) (by decide) (by decide), g_pl]
    · wram_simp
      rw [k₃ beta (by decide), r₃ beta (by decide) (by decide) (by decide) (by decide), g_beta,
        hbeta]

end DedupW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
