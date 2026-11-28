import SingleExponentialLIP.WordRAM.Machine.AsmPhase4

/-!
# Lemma 18 on the word RAM: looking up a piece

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

* `lookup_append_singleton`: one more entry of an association list.
* **`PieceGetW`** (`PieceGetW.exec`): `asmPieceGet t y = (t.lookup y).getD []` for a piece table
  `t` (`Step4CoW.PieceTabAt`) and a key `y` (`VecAt`): the entries are compared with `y`
  (`ShellW.VecEqW`) until the first match, whose piece is returned (shared); without a match, the
  fresh empty list `[0, dimv]`. The result is an array after two header cells
  (`ArrAt (vecRep m) 2`), a `VecListAt` when `dimv` holds the dimension `m` (or when the key is
  found).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-- **One more entry of an association list**: the earlier entries take precedence. -/
theorem lookup_append_singleton {α β : Type*} [DecidableEq α] (l : List (α × β)) (p : α × β)
    (a : α) : (l ++ [p]).lookup a = (l.lookup a).or (if a = p.1 then some p.2 else none) := by
  induction l with
  | nil =>
    obtain ⟨k, b⟩ := p
    by_cases h : a = k
    · subst h; simp [List.lookup]
    · have hb : (a == k) = false := by simpa using h
      simp [List.lookup, hb, h]
  | cons q l ih =>
    obtain ⟨k, b⟩ := q
    by_cases h : a = k
    · subst h; simp [List.lookup]
    · have hb : (a == k) = false := by simpa using h
      simp [List.lookup, hb, ih]

namespace PieceGetW

/-- Input: the piece table (preserved). -/
abbrev pt : Fin 110 := 87
/-- Input: the key (preserved). -/
abbrev py : Fin 110 := 88
/-- Input: the dimension written into an empty result (preserved). -/
abbrev dimv : Fin 110 := 89
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 110 := 90
/-- The first free address. -/
abbrev frontier : Fin 110 := 91
/-- Output: the piece. -/
abbrev res : Fin 110 := 92
/-- Constant one. -/
abbrev one : Fin 110 := 93
/-- Constant zero. -/
abbrev zero : Fin 110 := 94
/-- Constant two. -/
abbrev two : Fin 110 := 95
/-- The number of entries. -/
abbrev len : Fin 110 := 96
/-- The loop index. -/
abbrev ii : Fin 110 := 97
/-- Whether the key was found. -/
abbrev found : Fin 110 := 98
/-- Scratch. -/
abbrev t : Fin 110 := 99
/-- The current entry. -/
abbrev e : Fin 110 := 100

/-- Bank register `VecEqW.pa`. -/
abbrev qPa : Fin 110 := 77
/-- Bank register `VecEqW.pb`. -/
abbrev qPb : Fin 110 := 78
/-- Bank register `VecEqW.beta`. -/
abbrev qBeta : Fin 110 := 79
/-- Bank register `VecEqW.frontier`. -/
abbrev qFrontier : Fin 110 := 80
/-- Bank register `VecEqW.flag`. -/
abbrev qFlag : Fin 110 := 81

/-- The bank of `VecEqW`. -/
abbrev bQ : Fin 87 → Fin 110 := natBank (by norm_num)

/-- One entry: while the key is not found, compare the key of the entry (`VecEqW`). -/
def body : Code .standard 110 := ram[
  if found = zero then [
    t ← pt + one; t ← t + ii; e ← *t; t ← *e;
    qPa ← t; qPb ← py; qBeta ← beta; qFrontier ← frontier;
    ⟪ShellW.VecEqW.program.rename bQ⟫;
    t ← qFlag;
    if t = one then [ found ← one; t ← e + one; res ← *t ] else [ t ← t ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- **The lookup**: the entries in order, then the empty piece `[0, dimv]` if none matched. -/
def program : Code .standard 110 := ram[
  zero ← #0; one ← #1; two ← #2; len ← *pt; found ← #0; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  if found = zero then [
    res ← frontier; *res ← zero; t ← res + one; *t ← dimv; frontier ← res + two ]
  else [ t ← t ] ]

variable {k m : ℕ}

/-- The digit bound of the comparisons. -/
def digits (w : ℕ) (tb : List (Vec k × List (Vec m))) (y : Vec k) : ℕ :=
  max (listDigits w (tb.map Prod.fst)) (vecDigits w y)

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (tb : List (Vec k × List (Vec m))) (y : Vec k) : ℕ :=
  tb.length * (ShellW.VecEqW.time k (digits w tb y) + 30) +
    ShellW.VecEqW.alloc (digits w tb y) + 30

/-- **The invariant of the loop** after `i` entries: the registers, the memory below `f`, and the
first match among the first `i` entries (`found`, and the piece at `res`). -/
def Inv (w : ℕ) (x : Data 110) (tb : List (Vec k × List (Vec m))) (y : Vec k) (f i : ℕ)
    (z : Data 110) : Prop :=
  z.regs pt = x.regs pt ∧ z.regs py = x.regs py ∧ z.regs dimv = x.regs dimv ∧
    z.regs beta = x.regs beta ∧ z.regs frontier = f ∧ z.regs one = 1 ∧ z.regs zero = 0 ∧
    z.regs two = 2 ∧ z.regs len = tb.length ∧ (∀ a < f, z.mem a = x.mem a) ∧
    ((tb.take i).lookup y = none → z.regs found = 0) ∧
    ∀ P, (tb.take i).lookup y = some P → z.regs found = 1 ∧ VecListAt w x.mem (z.regs res) P.get f

/-- The first `i + 1` entries. -/
theorem take_succ_eq {γ : Type*} {l : List γ} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

/-- The empty list at `p` as an array after two header cells. -/
theorem arrAt_nil_of {α : Type*} {R : MemRep α} {w : ℕ} {m : ℕ → ℕ} {p F p' F' : ℕ}
    (hp : p' = p) (hF : F' = F) (h0 : m p = 0) (hpF : p + 2 ≤ F) : ArrAt R 2 w m p' [] F' := by
  subst hp hF
  exact ⟨by omega, by simp; omega, h0, fun i hi => absurd hi (by simp)⟩

set_option maxHeartbeats 4000000 in
/-- **One entry** of the lookup. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 110) {tb : List (Vec k × List (Vec m))}
    {y : Vec k} {f : ℕ} (htb : Step4CoW.PieceTabAt w x.mem (x.regs pt) tb f)
    (hy : VecAt w x.mem (x.regs py) y f) (hbeta : x.regs beta = radix w)
    (hfit : Fits w (f + time w tb y)) (z : Data 110) (hz : Inv w x tb y f (z.regs ii) z)
    (hlt : z.regs ii < tb.length) :
    ∃ z', ExecWithin w body z z' (ShellW.VecEqW.time k (digits w tb y) + 25) ∧
      Inv w x tb y f (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, z.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hz hlt ⊢
  obtain ⟨g_pt, g_py, g_dimv, g_beta, g_fr, g_one, g_zero, g_two, g_len, g_mem, hnone, hsome⟩ :=
    hz
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.regs py = p := ⟨_, rfl⟩
  rw [hPT] at htb
  rw [hPY] at hy
  have hzpt : z.regs pt = PT := g_pt.trans hPT
  have hzpy : z.regs py = PY := g_py.trans hPY
  obtain ⟨htb0, htb1, htb2⟩ := htb
  have htm : time w tb y = tb.length * (ShellW.VecEqW.time k (digits w tb y) + 30) +
      ShellW.VecEqW.alloc (digits w tb y) + 30 := rfl
  have hsucc : (tb.take (i + 1)).lookup y =
      ((tb.take i).lookup y).or (if y = tb[i].1 then some tb[i].2 else none) := by
    rw [take_succ_eq hlt, lookup_append_singleton]
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  rcases hL : (tb.take i).lookup y with _ | P
  · -- no match so far: compare the key of the entry
    have hfd : z.regs found = 0 := hnone hL
    obtain ⟨E, hE⟩ : ∃ p, x.mem (PT + 1 + i) = p := ⟨_, rfl⟩
    have hpc : Step4CoW.PieceAt w x.mem E tb[i] f := by rw [← hE]; exact htb2 i hlt
    obtain ⟨hpc0, hpc1, hpc2⟩ := hpc
    have hzE : z.mem (PT + 1 + i) = E := by rw [g_mem _ (by omega), hE]
    obtain ⟨K, hK⟩ : ∃ p, x.mem E = p := ⟨_, rfl⟩
    have hzK : z.mem E = K := by rw [g_mem _ (by omega), hK]
    rw [hK] at hpc1
    obtain ⟨PP, hPP⟩ : ∃ p, x.mem (E + 1) = p := ⟨_, rfl⟩
    rw [hPP] at hpc2
    have f1 : Fits w (PT + 1) := hfit.of_le (by omega)
    have f2 : Fits w (PT + 1 + i) := hfit.of_le (by omega)
    have f3 : Fits w (E + 1) := hfit.of_le (by omega)
    unfold body
    wram_exec [hfd, g_zero, hzpt, g_one, hi, hzE, hzK, hzpy, g_beta, hbeta, g_fr]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
    have a₁ : x₁.regs (bQ ShellW.VecEqW.pa) = K := by subst hx₁; wram_simp
    have a₂ : x₁.regs (bQ ShellW.VecEqW.pb) = PY := by subst hx₁; wram_simp
    have a₃ : x₁.regs (bQ ShellW.VecEqW.beta) = radix w := by subst hx₁; wram_simp
    have a₄ : x₁.regs (bQ ShellW.VecEqW.frontier) = f := by subst hx₁; wram_simp
    have g₁ : ∀ q : Fin 110, 87 ≤ q.val → q ≠ t → q ≠ e → x₁.regs q = z.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ qPa := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ qPb := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₁; wram_simp
    have x₁e : x₁.regs e = E := by subst hx₁; wram_simp
    have hKV : VecAt w x₁.mem (x₁.regs (bQ ShellW.VecEqW.pa)) tb[i].1 f := by
      rw [a₁, em₁]; exact hpc1.mono_mem g_mem
    have hYV : VecAt w x₁.mem (x₁.regs (bQ ShellW.VecEqW.pb)) y f := by
      rw [a₂, em₁]; exact hy.mono_mem g_mem
    have hud : ∀ j, ratDigits w (tb[i].1 j) ≤ digits w tb y := fun j =>
      (ratDigits_le_listDigits w (List.mem_map.2 ⟨tb[i], List.getElem_mem hlt, rfl⟩) j).trans
        (le_max_left _ _)
    have hvd : ∀ j, ratDigits w (y j) ≤ digits w tb y := fun j =>
      (ratDigits_le_vecDigits w y j).trans (le_max_right _ _)
    wram_call (ShellW.VecEqW.exec_rename bQ (natBank_injective _) hw x₁ (u := tb[i].1) (v := y)
      (f := f) (ℓ := digits w tb y) a₃ a₄ hKV hYV hud hvd (hfit.of_le (by omega)))
      with y₁ ⟨hfl₁, -, hmem₁, -, -, -, hout₁⟩
    have k₁ : ∀ q : Fin 110, 87 ≤ q.val → q ≠ t → q ≠ e → y₁.regs q = z.regs q :=
      fun q hq h₁ h₂ => (hout₁ q (natBank_ne _ hq)).trans (g₁ q hq h₁ h₂)
    have hfl : y₁.regs qFlag = if tb[i].1 = y then 1 else 0 := hfl₁
    have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁, g_mem a ha]
    have y₁e : y₁.regs e = E := by rw [hout₁ e (natBank_ne _ (by decide)), x₁e]
    have y₁pt : y₁.regs pt = x.regs pt := by
      rw [k₁ pt (by decide) (by decide) (by decide), g_pt]
    have y₁py : y₁.regs py = x.regs py := by
      rw [k₁ py (by decide) (by decide) (by decide), g_py]
    have y₁dimv : y₁.regs dimv = x.regs dimv := by
      rw [k₁ dimv (by decide) (by decide) (by decide), g_dimv]
    have y₁beta : y₁.regs beta = x.regs beta := by
      rw [k₁ beta (by decide) (by decide) (by decide), g_beta]
    have y₁fr : y₁.regs frontier = f := by
      rw [k₁ frontier (by decide) (by decide) (by decide), g_fr]
    have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide) (by decide), g_one]
    have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide) (by decide), g_zero]
    have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide) (by decide), g_two]
    have y₁len : y₁.regs len = tb.length := by
      rw [k₁ len (by decide) (by decide) (by decide), g_len]
    have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide) (by decide), hi]
    have y₁found : y₁.regs found = 0 := by
      rw [k₁ found (by decide) (by decide) (by decide), hfd]
    have hyP : y₁.mem (E + 1) = PP := by rw [hm₁ _ (by omega), hPP]
    by_cases hk : tb[i].1 = y
    · have hfl' : y₁.regs qFlag = 1 := by rw [hfl, ite_eq_left hk]
      wram_exec [hfl', y₁one, y₁e, hyP, y₁ii]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun h => ?_, fun P' hP' => ?_⟩,
        by wram_simp⟩
      all_goals (try (wram_simp [y₁pt, y₁py, y₁dimv, y₁beta, y₁fr, y₁one, y₁zero, y₁two,
                                 y₁len]; done))
      · wram_simp; exact hm₁ a ha
      · rw [hsucc, hL, ite_eq_left hk.symm] at h; exact absurd h (by simp)
      · rw [hsucc, hL, ite_eq_left hk.symm] at hP'
        simp only [Option.none_or, Option.some.injEq] at hP'
        subst hP'
        refine ⟨by wram_simp, ?_⟩
        wram_simp
        exact hpc2
    · have hfl' : y₁.regs qFlag ≠ 1 := by rw [hfl, ite_eq_right hk]; omega
      wram_exec [hfl', y₁one, y₁ii]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => ?_, fun P' hP' => ?_⟩,
        by wram_simp⟩
      all_goals (try (wram_simp [y₁pt, y₁py, y₁dimv, y₁beta, y₁fr, y₁one, y₁zero, y₁two,
                                 y₁len, y₁found]; done))
      · wram_simp; exact hm₁ a ha
      · rw [hsucc, hL, ite_eq_right (fun h => hk h.symm)] at hP'
        simp at hP'
  · -- already found
    obtain ⟨hfd, hres⟩ := hsome P hL
    have hfd' : z.regs found ≠ z.regs zero := by rw [hfd, g_zero]; omega
    unfold body
    wram_exec [hfd', hi, g_one]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun h => ?_, fun P' hP' => ?_⟩,
      by wram_simp⟩
    all_goals (try (wram_simp [g_pt, g_py, g_dimv, g_beta, g_fr, g_one, g_zero, g_two,
                               g_len]; done))
    · wram_simp; exact g_mem a ha
    · rw [hsucc, hL] at h; simp at h
    · rw [hsucc, hL] at hP'
      simp only [Option.some_or, Option.some.injEq] at hP'
      subst hP'
      refine ⟨by wram_simp; exact hfd, ?_⟩
      wram_simp
      exact hres

set_option maxHeartbeats 4000000 in
/-- **The lookup of a piece on the word RAM.** For `w ≥ 2`, a piece table `tb` at `pt`
(`Step4CoW.PieceTabAt`) and a key `y` at `py` (`VecAt`), below the frontier `f`, with
`f + time w tb y` fitting a word, the program leaves at `res` the piece `asmPieceGet tb y` as an
array after two header cells (`ArrAt (vecRep m) 2`), whose second cell holds `m` when `dimv` does,
within `time w tb y` instructions; in the shape `CitedRun` (`pt`, `py`, `dimv`, `beta`
preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 110) {tb : List (Vec k × List (Vec m))} {y : Vec k}
    {f : ℕ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (htb : Step4CoW.PieceTabAt w x.mem (x.regs pt) tb f) (hy : VecAt w x.mem (x.regs py) y f)
    (hfit : Fits w (f + time w tb y)) :
    CitedRun w program x frontier [pt, py, dimv, beta] f (time w tb y) fun z =>
      ArrAt (vecRep m) 2 w z.mem (z.regs res) (asmPieceGet tb y) (z.regs frontier) ∧
        (x.regs dimv = m → z.mem (z.regs res + 1) = m) := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  have htb' := htb
  rw [hPT] at htb'
  have hl : x.mem PT = tb.length := htb'.2.1
  have htm : time w tb y = tb.length * (ShellW.VecEqW.time k (digits w tb y) + 30) +
      ShellW.VecEqW.alloc (digits w tb y) + 30 := rfl
  have hB : tb.length * (ShellW.VecEqW.time k (digits w tb y) + 25 + 2) + 3 * tb.length =
      tb.length * (ShellW.VecEqW.time k (digits w tb y) + 30) := by ring
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPT, hl]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : Inv w x tb y f (x₀.regs ii) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => ?_, fun P hP => ?_⟩
    all_goals (try (wram_simp [hf]; done))
    · simp at hP
  obtain ⟨z₂, hrun, hPz, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := tb.length) (body := body) (Inv w x tb y f) (fun z hz => hz.2.2.2.2.2.2.2.2.1)
    (body_exec hw x htb hy hbeta hfit) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pt, g_py, g_dimv, g_beta, g_fr, g_one, g_zero, g_two, g_len, g_mem, hnone, hsome⟩ :=
    hPz
  rw [List.take_length] at hnone hsome
  rcases hL : tb.lookup y with _ | P
  · have hfd : z₂.regs found = 0 := hnone hL
    have hget : asmPieceGet tb y = [] := by rw [asmPieceGet, hL]; rfl
    wram_exec [hfd, g_zero, g_fr, g_one, g_two, g_dimv]
    refine ⟨⟨?_, fun h => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact g_mem a ha, fun q hq => ?_⟩
    · rw [hget]
      exact arrAt_nil_of (p := f) (F := f + 2) (by wram_simp) (by wram_simp) (by wram_simp)
        (by omega)
    · wram_simp; exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; exact g_pt
      · wram_simp; exact g_py
      · wram_simp; exact g_dimv
      · wram_simp; exact g_beta
  · obtain ⟨hfd, hres⟩ := hsome P hL
    have hget : asmPieceGet tb y = P := by rw [asmPieceGet, hL]; rfl
    have hfd' : z₂.regs found ≠ z₂.regs zero := by rw [hfd, g_zero]; omega
    wram_exec [hfd']
    refine ⟨⟨?_, fun _ => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact g_mem a ha, fun q hq => ?_⟩
    · wram_simp
      rw [hget, g_fr]
      exact (arrAt_of_vecListAt hres).mono_mem g_mem
    · wram_simp
      rw [g_mem _ (by have := hres.1; omega)]
      exact hres.2.2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; exact g_pt
      · wram_simp; exact g_py
      · wram_simp; exact g_dimv
      · wram_simp; exact g_beta

end PieceGetW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
