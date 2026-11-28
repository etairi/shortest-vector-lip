import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet3

/-!
# Lemma 18 on the word RAM: looking up a pair coset

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

* `pairFirst tb y z`: the coset of the first row of `tb` with the key `(y, z)` (`none` if there is
  none); `asmLookup_eq_pairFirst` (definitional) and `step4LookupF_eq_pairFirst`: both lookups of
  the pair tables of `AsmPairTab` are `pairFirst`.
* **`PairGetW`** (`PairGetW.exec`): `pairFirst tb y z` for a pair table `tb`
  (`Step4CoW.PairTabAt`) and keys `y`, `z` (`VecAt`): the rows are compared with `(y, z)`
  (`ShellW.VecEqW`, twice) until the first match, whose optional coset is returned (shared);
  without a match, the fresh empty coset `[0, 0]`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-! ### Level F -/

section LevelF

/-- **The first row with the key `(y, z)`**, its optional coset. -/
def pairFirst {k l : ℕ} (tb : List ((Vec k × Vec l) × Option (CosetF n n'))) (y : Vec k)
    (z : Vec l) : Option (CosetF n n') :=
  (tb.find? fun e => decide (e.1 = (y, z))).bind Prod.snd

/-- The lookup of the first calls' answers is `pairFirst`. -/
theorem asmLookup_eq_pairFirst (tb : List ((Vec n × Vec n) × Option (CosetF n n'))) (y z : Vec n) :
    asmLookup tb y z = pairFirst tb y z :=
  rfl

/-- The lookup of Step 4's fiber comparisons is `pairFirst`. -/
theorem step4LookupF_eq_pairFirst (tb : List ((Vec n × Vec n') × Option (CosetF n n')))
    (y : Vec n) (z : Vec n') : step4LookupF tb y z = pairFirst tb y z := by
  unfold step4LookupF pairFirst
  induction tb with
  | nil => rfl
  | cons e tb ih =>
    obtain ⟨⟨a, b⟩, c⟩ := e
    by_cases h : (y, z) = (a, b)
    · have hb : ((y, z) == (a, b)) = true := by simpa using h
      simp only [List.lookup, hb, List.find?_cons]
      simp [h]
    · have hb : ((y, z) == (a, b)) = false := by simpa using h
      have h' : ¬(a, b) = (y, z) := fun h'' => h h''.symm
      simp only [List.lookup, hb, List.find?_cons]
      simp only [h', decide_false]
      exact ih

/-- One more row. -/
theorem find?_take_succ {γ : Type*} (q : γ → Bool) {l : List γ} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).find? q = ((l.take i).find? q).or (if q l[i] then some l[i] else none) := by
  rw [PieceGetW.take_succ_eq hi, List.find?_append, List.find?_singleton]

end LevelF

/-! ### The lookup on the word RAM -/

namespace PairGetW

/-- Input: the pair table (preserved). -/
abbrev pt : Fin 115 := 87
/-- Input: the first key (preserved). -/
abbrev py : Fin 115 := 88
/-- Input: the second key (preserved). -/
abbrev pz : Fin 115 := 89
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 115 := 90
/-- The first free address. -/
abbrev frontier : Fin 115 := 91
/-- Output: the optional coset. -/
abbrev res : Fin 115 := 92
/-- Constant one. -/
abbrev one : Fin 115 := 93
/-- Constant zero. -/
abbrev zero : Fin 115 := 94
/-- Constant two. -/
abbrev two : Fin 115 := 95
/-- The number of rows. -/
abbrev len : Fin 115 := 96
/-- The loop index. -/
abbrev ii : Fin 115 := 97
/-- Whether the key was found. -/
abbrev found : Fin 115 := 98
/-- Scratch. -/
abbrev t : Fin 115 := 99
/-- The current row. -/
abbrev e : Fin 115 := 100

/-- Bank register `VecEqW.pa`. -/
abbrev qPa : Fin 115 := 77
/-- Bank register `VecEqW.pb`. -/
abbrev qPb : Fin 115 := 78
/-- Bank register `VecEqW.beta`. -/
abbrev qBeta : Fin 115 := 79
/-- Bank register `VecEqW.frontier`. -/
abbrev qFrontier : Fin 115 := 80
/-- Bank register `VecEqW.flag`. -/
abbrev qFlag : Fin 115 := 81

/-- The bank of `VecEqW`. -/
abbrev bQ : Fin 87 → Fin 115 := natBank (by norm_num)

/-- One row: while the key is not found, compare the first and then the second key. -/
def body : Code .standard 115 := ram[
  if found = zero then [
    t ← pt + one; t ← t + ii; e ← *t; t ← *e;
    qPa ← t; qPb ← py; qBeta ← beta; qFrontier ← frontier;
    ⟪ShellW.VecEqW.program.rename bQ⟫;
    t ← qFlag;
    if t = one then [
      t ← e + one; t ← *t;
      qPa ← t; qPb ← pz; qBeta ← beta; qFrontier ← frontier;
      ⟪ShellW.VecEqW.program.rename bQ⟫;
      t ← qFlag;
      if t = one then [ found ← one; t ← e + two; res ← *t ] else [ t ← t ] ]
    else [ t ← t ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- **The lookup**: the rows in order, then the empty coset `[0, 0]` if none matched. -/
def program : Code .standard 115 := ram[
  zero ← #0; one ← #1; two ← #2; len ← *pt; found ← #0; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  if found = zero then [
    res ← frontier; *res ← zero; t ← res + one; *t ← zero; frontier ← res + two ]
  else [ t ← t ] ]

variable {k l : ℕ}

/-- The digit bound of the comparisons of the first keys. -/
def digits₁ (w : ℕ) (tb : List ((Vec k × Vec l) × Option (CosetF n n'))) (y : Vec k) : ℕ :=
  max (listDigits w (tb.map fun e => e.1.1)) (vecDigits w y)

/-- The digit bound of the comparisons of the second keys. -/
def digits₂ (w : ℕ) (tb : List ((Vec k × Vec l) × Option (CosetF n n'))) (z : Vec l) : ℕ :=
  max (listDigits w (tb.map fun e => e.1.2)) (vecDigits w z)

/-- The instruction bound of one row. -/
def stepTime (w : ℕ) (tb : List ((Vec k × Vec l) × Option (CosetF n n'))) (y : Vec k)
    (z : Vec l) : ℕ :=
  ShellW.VecEqW.time k (digits₁ w tb y) + ShellW.VecEqW.time l (digits₂ w tb z) + 40

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (tb : List ((Vec k × Vec l) × Option (CosetF n n'))) (y : Vec k) (z : Vec l) :
    ℕ :=
  tb.length * (stepTime w tb y z + 5) + ShellW.VecEqW.alloc (digits₁ w tb y) +
    ShellW.VecEqW.alloc (digits₂ w tb z) + 30

/-- The test of a row. -/
abbrev rowTest (y : Vec k) (z : Vec l) (en : (Vec k × Vec l) × Option (CosetF n n')) : Bool :=
  decide (en.1 = (y, z))

/-- **The invariant of the loop** after `i` rows. -/
def Inv (w : ℕ) (x : Data 115) (tb : List ((Vec k × Vec l) × Option (CosetF n n'))) (y : Vec k)
    (z : Vec l) (f i : ℕ) (u : Data 115) : Prop :=
  u.regs pt = x.regs pt ∧ u.regs py = x.regs py ∧ u.regs pz = x.regs pz ∧
    u.regs beta = x.regs beta ∧ u.regs frontier = f ∧ u.regs one = 1 ∧ u.regs zero = 0 ∧
    u.regs two = 2 ∧ u.regs len = tb.length ∧ (∀ a < f, u.mem a = x.mem a) ∧
    ((tb.take i).find? (rowTest y z) = none → u.regs found = 0) ∧
    ∀ E, (tb.take i).find? (rowTest y z) = some E →
      u.regs found = 1 ∧ OptCosetAt w x.mem (u.regs res) E.2 f

set_option maxHeartbeats 8000000 in
/-- **One row** of the lookup. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 115)
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {y : Vec k} {z : Vec l} {f : ℕ}
    (htb : Step4CoW.PairTabAt w x.mem (x.regs pt) tb f) (hy : VecAt w x.mem (x.regs py) y f)
    (hz : VecAt w x.mem (x.regs pz) z f) (hbeta : x.regs beta = radix w)
    (hfit : Fits w (f + time w tb y z)) (u : Data 115) (hu : Inv w x tb y z f (u.regs ii) u)
    (hlt : u.regs ii < tb.length) :
    ∃ u', ExecWithin w body u u' (stepTime w tb y z) ∧ Inv w x tb y z f (u.regs ii + 1) u' ∧
      u'.regs ii = u.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, u.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hu hlt ⊢
  obtain ⟨g_pt, g_py, g_pz, g_beta, g_fr, g_one, g_zero, g_two, g_len, g_mem, hnone, hsome⟩ :=
    hu
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.regs py = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPT] at htb
  rw [hPY] at hy
  rw [hPZ] at hz
  have hupt : u.regs pt = PT := g_pt.trans hPT
  have hupy : u.regs py = PY := g_py.trans hPY
  have hupz : u.regs pz = PZ := g_pz.trans hPZ
  obtain ⟨htb0, htb1, htb2⟩ := htb
  have htm : time w tb y z = tb.length * (stepTime w tb y z + 5) +
      ShellW.VecEqW.alloc (digits₁ w tb y) + ShellW.VecEqW.alloc (digits₂ w tb z) + 30 := rfl
  have hst : stepTime w tb y z = ShellW.VecEqW.time k (digits₁ w tb y) +
      ShellW.VecEqW.time l (digits₂ w tb z) + 40 := rfl
  have hsucc := find?_take_succ (rowTest y z) hlt
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  rcases hL : (tb.take i).find? (rowTest y z) with _ | E₀
  · -- no match so far: compare the keys of the row
    have hfd : u.regs found = 0 := hnone hL
    obtain ⟨E, hE⟩ : ∃ p, x.mem (PT + 1 + i) = p := ⟨_, rfl⟩
    have hpe : Step4CoW.PairEntryAt w x.mem E tb[i] f := by rw [← hE]; exact htb2 i hlt
    obtain ⟨hpe0, hpe1, hpe2, hpe3⟩ := hpe
    have huE : u.mem (PT + 1 + i) = E := by rw [g_mem _ (by omega), hE]
    obtain ⟨K₁, hK₁⟩ : ∃ p, x.mem E = p := ⟨_, rfl⟩
    obtain ⟨K₂, hK₂⟩ : ∃ p, x.mem (E + 1) = p := ⟨_, rfl⟩
    obtain ⟨PC, hPC⟩ : ∃ p, x.mem (E + 2) = p := ⟨_, rfl⟩
    rw [hK₁] at hpe1
    rw [hK₂] at hpe2
    rw [hPC] at hpe3
    have huK₁ : u.mem E = K₁ := by rw [g_mem _ (by omega), hK₁]
    have f1 : Fits w (PT + 1) := hfit.of_le (by omega)
    have f2 : Fits w (PT + 1 + i) := hfit.of_le (by omega)
    have f3 : Fits w (E + 1) := hfit.of_le (by omega)
    have f4 : Fits w (E + 2) := hfit.of_le (by omega)
    unfold body
    wram_exec [hfd, g_zero, hupt, g_one, hi, huE, huK₁, hupy, g_beta, hbeta, g_fr]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = u.mem := by subst hx₁; rfl
    have a₁ : x₁.regs (bQ ShellW.VecEqW.pa) = K₁ := by subst hx₁; wram_simp
    have a₂ : x₁.regs (bQ ShellW.VecEqW.pb) = PY := by subst hx₁; wram_simp
    have a₃ : x₁.regs (bQ ShellW.VecEqW.beta) = radix w := by subst hx₁; wram_simp
    have a₄ : x₁.regs (bQ ShellW.VecEqW.frontier) = f := by subst hx₁; wram_simp
    have g₁ : ∀ q : Fin 115, 87 ≤ q.val → q ≠ t → q ≠ e → x₁.regs q = u.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ qPa := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ qPb := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₁; wram_simp
    have x₁e : x₁.regs e = E := by subst hx₁; wram_simp
    have hV₁ : VecAt w x₁.mem (x₁.regs (bQ ShellW.VecEqW.pa)) tb[i].1.1 f := by
      rw [a₁, em₁]; exact hpe1.mono_mem g_mem
    have hY₁ : VecAt w x₁.mem (x₁.regs (bQ ShellW.VecEqW.pb)) y f := by
      rw [a₂, em₁]; exact hy.mono_mem g_mem
    have hud₁ : ∀ j, ratDigits w (tb[i].1.1 j) ≤ digits₁ w tb y := fun j =>
      (ratDigits_le_listDigits w (L := tb.map fun e => e.1.1)
        (List.mem_map.2 ⟨tb[i], List.getElem_mem hlt, rfl⟩) j).trans (le_max_left _ _)
    have hvd₁ : ∀ j, ratDigits w (y j) ≤ digits₁ w tb y := fun j =>
      (ratDigits_le_vecDigits w y j).trans (le_max_right _ _)
    wram_call (ShellW.VecEqW.exec_rename bQ (natBank_injective _) hw x₁ (u := tb[i].1.1) (v := y)
      (f := f) (ℓ := digits₁ w tb y) a₃ a₄ hV₁ hY₁ hud₁ hvd₁ (hfit.of_le (by omega)))
      with y₁ ⟨hfl₁, -, hmem₁, -, -, -, hout₁⟩
    have k₁ : ∀ q : Fin 115, 87 ≤ q.val → q ≠ t → q ≠ e → y₁.regs q = u.regs q :=
      fun q hq h₁ h₂ => (hout₁ q (natBank_ne _ hq)).trans (g₁ q hq h₁ h₂)
    have hfl : y₁.regs qFlag = if tb[i].1.1 = y then 1 else 0 := hfl₁
    have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁, g_mem a ha]
    have y₁e : y₁.regs e = E := by rw [hout₁ e (natBank_ne _ (by decide)), x₁e]
    have y₁pt : y₁.regs pt = x.regs pt := by
      rw [k₁ pt (by decide) (by decide) (by decide), g_pt]
    have y₁py : y₁.regs py = x.regs py := by
      rw [k₁ py (by decide) (by decide) (by decide), g_py]
    have y₁pz : y₁.regs pz = x.regs pz := by
      rw [k₁ pz (by decide) (by decide) (by decide), g_pz]
    have y₁pz' : y₁.regs pz = PZ := y₁pz.trans hPZ
    have y₁beta : y₁.regs beta = x.regs beta := by
      rw [k₁ beta (by decide) (by decide) (by decide), g_beta]
    have y₁beta' : y₁.regs beta = radix w := y₁beta.trans hbeta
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
    have hyK₂ : y₁.mem (E + 1) = K₂ := by rw [hm₁ _ (by omega), hK₂]
    by_cases hk1 : tb[i].1.1 = y
    · have hfl' : y₁.regs qFlag = 1 := by rw [hfl, ite_eq_left hk1]
      wram_exec [hfl', y₁one, y₁e, hyK₂, y₁pz', y₁beta', y₁fr]
      refine WP.name fun x₂ hx₂ => ?_
      have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
      have b₁ : x₂.regs (bQ ShellW.VecEqW.pa) = K₂ := by subst hx₂; wram_simp
      have b₂ : x₂.regs (bQ ShellW.VecEqW.pb) = PZ := by subst hx₂; wram_simp
      have b₃ : x₂.regs (bQ ShellW.VecEqW.beta) = radix w := by subst hx₂; wram_simp
      have b₄ : x₂.regs (bQ ShellW.VecEqW.frontier) = f := by subst hx₂; wram_simp
      have g₂ : ∀ q : Fin 115, 87 ≤ q.val → q ≠ t → x₂.regs q = y₁.regs q := by
        intro q hq h₁
        have n₁ : q ≠ qPa := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ qPb := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
        have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
        subst hx₂; wram_simp
      have hV₂ : VecAt w x₂.mem (x₂.regs (bQ ShellW.VecEqW.pa)) tb[i].1.2 f := by
        rw [b₁, em₂]; exact hpe2.mono_mem hm₁
      have hZ₂ : VecAt w x₂.mem (x₂.regs (bQ ShellW.VecEqW.pb)) z f := by
        rw [b₂, em₂]; exact hz.mono_mem hm₁
      have hud₂ : ∀ j, ratDigits w (tb[i].1.2 j) ≤ digits₂ w tb z := fun j =>
        (ratDigits_le_listDigits w (L := tb.map fun e => e.1.2)
          (List.mem_map.2 ⟨tb[i], List.getElem_mem hlt, rfl⟩) j).trans (le_max_left _ _)
      have hvd₂ : ∀ j, ratDigits w (z j) ≤ digits₂ w tb z := fun j =>
        (ratDigits_le_vecDigits w z j).trans (le_max_right _ _)
      wram_call (ShellW.VecEqW.exec_rename bQ (natBank_injective _) hw x₂ (u := tb[i].1.2)
        (v := z) (f := f) (ℓ := digits₂ w tb z) b₃ b₄ hV₂ hZ₂ hud₂ hvd₂
        (hfit.of_le (by omega))) with y₂ ⟨hfl₂, -, hmem₂, -, -, -, hout₂⟩
      have k₂ : ∀ q : Fin 115, 87 ≤ q.val → q ≠ t → y₂.regs q = y₁.regs q :=
        fun q hq h₁ => (hout₂ q (natBank_ne _ hq)).trans (g₂ q hq h₁)
      have hfl2 : y₂.regs qFlag = if tb[i].1.2 = z then 1 else 0 := hfl₂
      have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₂, hm₁ a ha]
      have z₂pt : y₂.regs pt = x.regs pt := by rw [k₂ pt (by decide) (by decide), y₁pt]
      have z₂py : y₂.regs py = x.regs py := by rw [k₂ py (by decide) (by decide), y₁py]
      have z₂pz : y₂.regs pz = x.regs pz := by rw [k₂ pz (by decide) (by decide), y₁pz]
      have z₂beta : y₂.regs beta = x.regs beta := by rw [k₂ beta (by decide) (by decide), y₁beta]
      have z₂fr : y₂.regs frontier = f := by rw [k₂ frontier (by decide) (by decide), y₁fr]
      have z₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide), y₁one]
      have z₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide) (by decide), y₁zero]
      have z₂two : y₂.regs two = 2 := by rw [k₂ two (by decide) (by decide), y₁two]
      have z₂len : y₂.regs len = tb.length := by rw [k₂ len (by decide) (by decide), y₁len]
      have z₂ii : y₂.regs ii = i := by rw [k₂ ii (by decide) (by decide), y₁ii]
      have z₂e : y₂.regs e = E := by rw [k₂ e (by decide) (by decide), y₁e]
      have z₂found : y₂.regs found = 0 := by rw [k₂ found (by decide) (by decide), y₁found]
      have hyPC : y₂.mem (E + 2) = PC := by rw [hm₂ _ (by omega), hPC]
      by_cases hk2 : tb[i].1.2 = z
      · have hfl2' : y₂.regs qFlag = 1 := by rw [hfl2, ite_eq_left hk2]
        have hrow : rowTest y z tb[i] = true := by
          simp only [rowTest, decide_eq_true_eq]
          exact Prod.ext hk1 hk2
        wram_exec [hfl2', z₂one, z₂e, z₂two, hyPC, z₂ii]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun h => ?_,
          fun E' hE' => ?_⟩, by wram_simp⟩
        all_goals (try (wram_simp [z₂pt, z₂py, z₂pz, z₂beta, z₂fr, z₂one, z₂zero, z₂two,
                                   z₂len]; done))
        · wram_simp; exact hm₂ a ha
        · rw [hsucc, hL, hrow] at h; simp at h
        · rw [hsucc, hL, hrow] at hE'
          simp only [Option.none_or, ite_true, Option.some.injEq] at hE'
          subst hE'
          refine ⟨by wram_simp, ?_⟩
          wram_simp
          exact hpe3
      · have hfl2' : y₂.regs qFlag ≠ 1 := by rw [hfl2, ite_eq_right hk2]; omega
        have hrow : rowTest y z tb[i] = false := by
          simp only [rowTest, decide_eq_false_iff_not]
          exact fun h => hk2 (congrArg Prod.snd h)
        wram_exec [hfl2', z₂ii, z₂one]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => ?_,
          fun E' hE' => ?_⟩, by wram_simp⟩
        all_goals (try (wram_simp [z₂pt, z₂py, z₂pz, z₂beta, z₂fr, z₂one, z₂zero, z₂two,
                                   z₂len, z₂found]; done))
        · wram_simp; exact hm₂ a ha
        · rw [hsucc, hL, hrow] at hE'; simp at hE'
    · have hfl' : y₁.regs qFlag ≠ 1 := by rw [hfl, ite_eq_right hk1]; omega
      have hrow : rowTest y z tb[i] = false := by
        simp only [rowTest, decide_eq_false_iff_not]
        exact fun h => hk1 (congrArg Prod.fst h)
      wram_exec [hfl', y₁ii, y₁one]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => ?_,
        fun E' hE' => ?_⟩, by wram_simp⟩
      all_goals (try (wram_simp [y₁pt, y₁py, y₁pz, y₁beta, y₁fr, y₁one, y₁zero, y₁two,
                                 y₁len, y₁found]; done))
      · wram_simp; exact hm₁ a ha
      · rw [hsucc, hL, hrow] at hE'; simp at hE'
  · -- already found
    obtain ⟨hfd, hres⟩ := hsome E₀ hL
    have hfd' : u.regs found ≠ u.regs zero := by rw [hfd, g_zero]; omega
    unfold body
    wram_exec [hfd', hi, g_one]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun h => ?_, fun E' hE' => ?_⟩,
      by wram_simp⟩
    all_goals (try (wram_simp [g_pt, g_py, g_pz, g_beta, g_fr, g_one, g_zero, g_two,
                               g_len]; done))
    · wram_simp; exact g_mem a ha
    · rw [hsucc, hL] at h; simp at h
    · rw [hsucc, hL] at hE'
      simp only [Option.some_or, Option.some.injEq] at hE'
      subst hE'
      refine ⟨by wram_simp; exact hfd, ?_⟩
      wram_simp
      exact hres

set_option maxHeartbeats 4000000 in
/-- **The lookup of a pair coset on the word RAM.** For `w ≥ 2`, a pair table `tb` at `pt`
(`Step4CoW.PairTabAt`) and keys `y`, `z` at `py`, `pz` (`VecAt`), below the frontier `f`, with
`f + time w tb y z` fitting a word, the program leaves at `res` the optional coset
`pairFirst tb y z` (`OptCosetAt`), within `time w tb y z` instructions; in the shape `CitedRun`
(`pt`, `py`, `pz`, `beta` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 115)
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {y : Vec k} {z : Vec l} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (htb : Step4CoW.PairTabAt w x.mem (x.regs pt) tb f) (hy : VecAt w x.mem (x.regs py) y f)
    (hz : VecAt w x.mem (x.regs pz) z f) (hfit : Fits w (f + time w tb y z)) :
    CitedRun w program x frontier [pt, py, pz, beta] f (time w tb y z) fun u =>
      OptCosetAt w u.mem (u.regs res) (pairFirst tb y z) (u.regs frontier) := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  have htb' := htb
  rw [hPT] at htb'
  have hl : x.mem PT = tb.length := htb'.2.1
  have htm : time w tb y z = tb.length * (stepTime w tb y z + 5) +
      ShellW.VecEqW.alloc (digits₁ w tb y) + ShellW.VecEqW.alloc (digits₂ w tb z) + 30 := rfl
  have hB : tb.length * (stepTime w tb y z + 2) + 3 * tb.length =
      tb.length * (stepTime w tb y z + 5) := by ring
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPT, hl]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : Inv w x tb y z f (x₀.regs ii) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => ?_, fun E hE => ?_⟩
    all_goals (try (wram_simp [hf]; done))
    · simp at hE
  obtain ⟨u₂, hrun, hPu, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := tb.length) (body := body) (Inv w x tb y z f) (fun u hu => hu.2.2.2.2.2.2.2.2.1)
    (body_exec hw x htb hy hz hbeta hfit) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pt, g_py, g_pz, g_beta, g_fr, g_one, g_zero, g_two, g_len, g_mem, hnone, hsome⟩ :=
    hPu
  rw [List.take_length] at hnone hsome
  rcases hL : tb.find? (rowTest y z) with _ | E
  · have hfd : u₂.regs found = 0 := hnone hL
    have hget : pairFirst tb y z = none := by
      unfold pairFirst
      rw [show (fun e : (Vec k × Vec l) × Option (CosetF n n') => decide (e.1 = (y, z))) =
        rowTest y z from rfl, hL]
      rfl
    wram_exec [hfd, g_zero, g_fr, g_one, g_two]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact g_mem a ha, fun q hq => ?_⟩
    · rw [hget]
      refine ⟨by wram_simp; omega, by wram_simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; exact g_pt
      · wram_simp; exact g_py
      · wram_simp; exact g_pz
      · wram_simp; exact g_beta
  · obtain ⟨hfd, hres⟩ := hsome E hL
    have hget : pairFirst tb y z = E.2 := by
      unfold pairFirst
      rw [show (fun e : (Vec k × Vec l) × Option (CosetF n n') => decide (e.1 = (y, z))) =
        rowTest y z from rfl, hL]
      rfl
    have hfd' : u₂.regs found ≠ u₂.regs zero := by rw [hfd, g_zero]; omega
    wram_exec [hfd']
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact g_mem a ha, fun q hq => ?_⟩
    · wram_simp
      rw [hget, g_fr]
      exact OptCosetAt.mono_mem hres g_mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; exact g_pt
      · wram_simp; exact g_py
      · wram_simp; exact g_pz
      · wram_simp; exact g_beta

end PairGetW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
