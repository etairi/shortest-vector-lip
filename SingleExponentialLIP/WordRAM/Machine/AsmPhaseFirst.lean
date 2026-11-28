import SingleExponentialLIP.WordRAM.Machine.AsmPhase7

/-!
# Lemma 18 on the word RAM: the first calls

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

* `asmSlice_eq_keyFilter`: the slice `Y_a = π₂ {y ∈ Y : π₁ y = a}` is the key filter of the
  projections `Y.map π₂` by the keys `Y.map π₁`.
* **`FirstW`** (`FirstW.exec`): the first call `asmCoFirstReq G fr T' (π₁Y[i], π₁Z[j])` of a
  relabeled node `T'` with its pair data: the two slices (`KeySliceW`), the translations
  `[0, →a]`, `[0, →a']` pushed on the pending maps (`ConsW`), and the ten-cell record (label basis
  `B₂` and generators `gens₂` of the frame; the tables shared with `T'`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-- **The slices are key filters**: `asmSlice π₁ π₂ Y a = keyFilter (Y.map π₂) (Y.map π₁) a`. -/
theorem asmSlice_eq_keyFilter (π₁ π₂ : Vec n → Vec n) (Y : List (Vec n)) (a : Vec n) :
    asmSlice π₁ π₂ Y a = Step4CoW.keyFilter (Y.map π₂) (Y.map π₁) a := by
  unfold asmSlice Step4CoW.keyFilter
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.filter_cons, List.filter_cons]
    by_cases h : π₁ y = a
    · rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h), List.map_cons,
        List.map_cons, ih]
    · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h), ih]

/-- **The record of a first call**, cell by cell: the label basis `B₂` and the generators of the
frame, the slices (`SY`, `SZ`), the tables of the node, and the new pending maps (`KY`, `KZ`). -/
theorem firstCall_at {w : ℕ} {m mx : ℕ → ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {HO : HermiteOracle}
    {fr : AsmCoFrame n n'} {T' : AsmTab n n'} {a a' : Vec n}
    {PF PT F₀ R F R' F' SY SZ KY KZ : ℕ}
    (hfr : AsmCoW.FrameAt HO w mx PF fr F₀) (hT : Step4CoW.AsmTabAt w mx PT T' F₀)
    (hm : ∀ b < F₀, m b = mx b) (hF₀ : F₀ ≤ F) (hRF : R + 9 < F)
    (c0 : m R = fr.B₂.length) (c1 : m (R + 1) = mx (PF + 4)) (c2 : m (R + 2) = mx (PF + 6))
    (c3 : m (R + 3) = SY) (c4 : m (R + 4) = SZ) (c5 : m (R + 5) = mx (PT + 5))
    (c6 : m (R + 6) = mx (PT + 6)) (c7 : m (R + 7) = mx (PT + 7)) (c8 : m (R + 8) = KY)
    (c9 : m (R + 9) = KZ)
    (hSY : VecListAt w m SY (asmSlice (projF G fr.B₁) (projF G fr.B₂) T'.Y a).get F)
    (hSZ : VecListAt w m SZ (asmSlice (projF G fr.B₁) (projF G fr.B₂) T'.Z a').get F)
    (hKY : Step4CoW.AsmKeysAt w m KY (AsmKey.shift a :: T'.keysY) F)
    (hKZ : Step4CoW.AsmKeysAt w m KZ (AsmKey.shift a' :: T'.keysZ) F)
    (hR' : R' = R) (hF' : F' = F) :
    Step4CoW.AsmTabAt w m R' (asmCoFirstReq G fr T' (a, a')) F' := by
  subst hR' hF'
  obtain ⟨-, -, -, -, -, hB2, -, hg2, -⟩ := hfr
  obtain ⟨-, -, -, -, -, -, hTP, hTP', hTC, -, -⟩ := hT
  refine ⟨hRF, c0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c1]; exact Proj.vecListAt_mono (hB2.mono_mem hm) hF₀
  · rw [c2]; exact (hg2.mono_mem hm).mono hF₀
  · rw [c3]; exact hSY
  · rw [c4]; exact hSZ
  · rw [c5]; exact (hTP.mono_mem hm).mono hF₀
  · rw [c6]; exact (hTP'.mono_mem hm).mono hF₀
  · rw [c7]; exact (hTC.mono_mem hm).mono hF₀
  · rw [c8]; exact hKY
  · rw [c9]; exact hKZ

namespace FirstW

/-- Input: `G` (not read). -/
abbrev pg : Fin 180 := 172
/-- Input: the frame (preserved). -/
abbrev pfr : Fin 180 := 150
/-- Input: the relabeled node (preserved). -/
abbrev pt : Fin 180 := 151
/-- Input: its pair data (preserved). -/
abbrev pd : Fin 180 := 152
/-- Input: the index of the source label (preserved). -/
abbrev pi : Fin 180 := 153
/-- Input: the index of the target label (preserved). -/
abbrev pj : Fin 180 := 154
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 180 := 155
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 180 := 156
/-- The first free address. -/
abbrev frontier : Fin 180 := 157
/-- Output: the first call. -/
abbrev res : Fin 180 := 158
/-- Constant one. -/
abbrev one : Fin 180 := 159
/-- Constant two. -/
abbrev two : Fin 180 := 160
/-- Scratch. -/
abbrev t : Fin 180 := 161
/-- Scratch. -/
abbrev s : Fin 180 := 162
/-- The source label `a`. -/
abbrev pa : Fin 180 := 163
/-- The target label `a'`. -/
abbrev pa2 : Fin 180 := 164
/-- The source slice. -/
abbrev sy : Fin 180 := 165
/-- The target slice. -/
abbrev sz : Fin 180 := 166
/-- The new pending maps of the source labels. -/
abbrev ky : Fin 180 := 167
/-- The new pending maps of the target labels. -/
abbrev kz : Fin 180 := 168
/-- The record. -/
abbrev rec : Fin 180 := 169
/-- Scratch. -/
abbrev u : Fin 180 := 170
/-- Constant zero. -/
abbrev zero : Fin 180 := 171

/-- Bank register `KeySliceW.px`. -/
abbrev kPx : Fin 180 := 134
/-- Bank register `KeySliceW.pk`. -/
abbrev kPk : Fin 180 := 135
/-- Bank register `KeySliceW.pv`. -/
abbrev kPv : Fin 180 := 136
/-- Bank register `KeySliceW.beta`. -/
abbrev kBeta : Fin 180 := 137
/-- Bank register `KeySliceW.half`. -/
abbrev kHalf : Fin 180 := 138
/-- Bank register `KeySliceW.frontier`. -/
abbrev kFrontier : Fin 180 := 139
/-- Bank register `KeySliceW.res`. -/
abbrev kRes : Fin 180 := 140
/-- Bank register `ConsW.pl`. -/
abbrev cPl : Fin 180 := 0
/-- Bank register `ConsW.pq`. -/
abbrev cPq : Fin 180 := 1
/-- Bank register `ConsW.frontier`. -/
abbrev cFrontier : Fin 180 := 2
/-- Bank register `ConsW.res`. -/
abbrev cRes : Fin 180 := 3

/-- The bank of `KeySliceW`. -/
abbrev bK : Fin 150 → Fin 180 := natBank (by norm_num)
/-- The bank of `ConsW`. -/
abbrev bC : Fin 12 → Fin 180 := natBank (by norm_num)

/-- **The first call**: the labels `a = π₁Y[i]`, `a' = π₁Z[j]`, the slices (`KeySliceW`), the
translations pushed on the pending maps (`ConsW`), and the record. -/
def program : Code .standard 180 := ram[
  one ← #1; two ← #2; zero ← #0;
  t ← *pd; t ← t + two; t ← t + pi; pa ← *t;
  t ← pd + one; t ← *t; t ← t + two; t ← t + pj; pa2 ← *t;
  t ← #3; t ← pd + t; t ← *t; kPx ← t; t ← pd + two; t ← *t; kPk ← t; kPv ← pa;
  kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪KeySliceW.program.rename bK⟫;
  sy ← kRes; frontier ← kFrontier;
  t ← #5; t ← pd + t; t ← *t; kPx ← t; t ← #4; t ← pd + t; t ← *t; kPk ← t; kPv ← pa2;
  kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪KeySliceW.program.rename bK⟫;
  sz ← kRes; frontier ← kFrontier;
  u ← frontier; *u ← zero; t ← u + one; *t ← pa; frontier ← u + two;
  t ← #8; t ← pt + t; t ← *t; cPl ← t; cPq ← u; cFrontier ← frontier;
  ⟪ConsW.program.rename bC⟫;
  ky ← cRes; frontier ← cFrontier;
  u ← frontier; *u ← zero; t ← u + one; *t ← pa2; frontier ← u + two;
  t ← #9; t ← pt + t; t ← *t; cPl ← t; cPq ← u; cFrontier ← frontier;
  ⟪ConsW.program.rename bC⟫;
  kz ← cRes; frontier ← cFrontier;
  rec ← frontier;
  t ← #4; t ← pfr + t; t ← *t; s ← *t; *rec ← s; u ← rec + one; *u ← t;
  t ← #6; t ← pfr + t; t ← *t; u ← rec + two; *u ← t;
  t ← #3; u ← rec + t; *u ← sy;
  t ← #4; u ← rec + t; *u ← sz;
  t ← #5; s ← pt + t; s ← *s; u ← rec + t; *u ← s;
  t ← #6; s ← pt + t; s ← *s; u ← rec + t; *u ← s;
  t ← #7; s ← pt + t; s ← *s; u ← rec + t; *u ← s;
  t ← #8; u ← rec + t; *u ← ky;
  t ← #9; u ← rec + t; *u ← kz;
  t ← #10; frontier ← rec + t;
  res ← rec ]

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (q : Vec n × Vec n) : ℕ :=
  KeySliceW.time w (T'.Y.map (projF G fr.B₂)) (T'.Y.map (projF G fr.B₁)) q.1 +
    KeySliceW.time w (T'.Z.map (projF G fr.B₂)) (T'.Z.map (projF G fr.B₁)) q.2 +
    ConsW.time T'.keysY.length + ConsW.time T'.keysZ.length + 140

set_option maxHeartbeats 8000000 in
/-- **The first call on the word RAM.** For `w ≥ 2`, a frame `fr` at `pfr` (`FrameAt`), a relabeled
node `T'` at `pt` (`AsmTabAt`) and its pair data at `pd` (`PairDataAt`), below the frontier `f`,
indices `i < |π₁Y|`, `j < |π₁Z|` in `pi`, `pj`, and `a = π₁Y[i]`, `a' = π₁Z[j]`, with
`f + time w G fr T' (a, a')` fitting a word, the program leaves at `res` the first call
`asmCoFirstReq G fr T' (a, a')` (`AsmTabAt`), within `time w G fr T' (a, a')` instructions; in
the shape `CitedRun` (`beta`, `half` preserved). -/
theorem exec {HO : HermiteOracle} {w : ℕ} (hw : 2 ≤ w) (x : Data 180)
    {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {T' : AsmTab n n'} {i j f : ℕ}
    {a a' : Vec n} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hfr : AsmCoW.FrameAt HO w x.mem (x.regs pfr) fr f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T' f)
    (hpd : AsmCoW.PairDataAt G w x.mem (x.regs pd) fr T' f) (hi : x.regs pi = i)
    (hj : x.regs pj = j) (hil : i < (AsmCoW.labsY G fr T').length)
    (hjl : j < (AsmCoW.labsZ G fr T').length) (ha : a = (AsmCoW.labsY G fr T')[i])
    (ha' : a' = (AsmCoW.labsZ G fr T')[j]) (hfit : Fits w (f + time w G fr T' (a, a'))) :
    CitedRun w program x frontier [beta, half] f (time w G fr T' (a, a')) fun y =>
      Step4CoW.AsmTabAt w y.mem (y.regs res) (asmCoFirstReq G fr T' (a, a')) (y.regs frontier) := by
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  rw [hPF] at hfr
  rw [hPT] at hT
  rw [hPD] at hpd
  have hfrc := hfr
  have hTc := hT
  obtain ⟨hpd5, hLY, hLZ, hY1, hY2, hZ1, hZ2⟩ := hpd
  obtain ⟨LYp, hLYp⟩ : ∃ p, x.mem PD = p := ⟨_, rfl⟩
  obtain ⟨LZp, hLZp⟩ : ∃ p, x.mem (PD + 1) = p := ⟨_, rfl⟩
  obtain ⟨Y1p, hY1p⟩ : ∃ p, x.mem (PD + 2) = p := ⟨_, rfl⟩
  obtain ⟨Y2p, hY2p⟩ : ∃ p, x.mem (PD + 3) = p := ⟨_, rfl⟩
  obtain ⟨Z1p, hZ1p⟩ : ∃ p, x.mem (PD + 4) = p := ⟨_, rfl⟩
  obtain ⟨Z2p, hZ2p⟩ : ∃ p, x.mem (PD + 5) = p := ⟨_, rfl⟩
  rw [hLYp] at hLY
  rw [hLZp] at hLZ
  rw [hY1p] at hY1
  rw [hY2p] at hY2
  rw [hZ1p] at hZ1
  rw [hZ2p] at hZ2
  obtain ⟨Pa, hPa⟩ : ∃ p, x.mem (LYp + 2 + i) = p := ⟨_, rfl⟩
  obtain ⟨Pa', hPa'⟩ : ∃ p, x.mem (LZp + 2 + j) = p := ⟨_, rfl⟩
  have hva : VecAt w x.mem Pa a f := by
    rw [← hPa, ha]; exact hLY.2.2.2 ⟨i, hil⟩
  have hva' : VecAt w x.mem Pa' a' f := by
    rw [← hPa', ha']; exact hLZ.2.2.2 ⟨j, hjl⟩
  have hLYf : LYp + 1 + (AsmCoW.labsY G fr T').length < f := hLY.1
  have hLZf : LZp + 1 + (AsmCoW.labsZ G fr T').length < f := hLZ.1
  have htm : time w G fr T' (a, a') =
      KeySliceW.time w (T'.Y.map (projF G fr.B₂)) (T'.Y.map (projF G fr.B₁)) a +
      KeySliceW.time w (T'.Z.map (projF G fr.B₂)) (T'.Z.map (projF G fr.B₁)) a' +
      ConsW.time T'.keysY.length + ConsW.time T'.keysZ.length + 140 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h10 : Fits w 10 := hfit.of_le (by omega)
  have h3 : Fits w 3 := h10.of_le (by omega)
  have h4 : Fits w 4 := h10.of_le (by omega)
  have h5 : Fits w 5 := h10.of_le (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  have fd : ∀ c, c ≤ 5 → Fits w (PD + c) := fun c hc => hfit.of_le (by omega)
  have fd1 := fd 1 (by omega)
  have fd2 := fd 2 (by omega)
  have fd3 := fd 3 (by omega)
  have fd4 := fd 4 (by omega)
  have fd5 := fd 5 (by omega)
  have fa1 : Fits w (LYp + 2) := hfit.of_le (by omega)
  have fa2 : Fits w (LYp + 2 + i) := hfit.of_le (by omega)
  have fb1 : Fits w (LZp + 2) := hfit.of_le (by omega)
  have fb2 : Fits w (LZp + 2 + j) := hfit.of_le (by omega)
  have hlenY : (T'.Y.map (projF G fr.B₂)).length = (T'.Y.map (projF G fr.B₁)).length := by
    simp only [List.length_map]
  have hlenZ : (T'.Z.map (projF G fr.B₂)).length = (T'.Z.map (projF G fr.B₁)).length := by
    simp only [List.length_map]
  -- the source slice
  unfold CitedRun program
  wram_exec [hPD, hLYp, hi, hPa, hLZp, hj, hPa', hY2p, hY1p, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK KeySliceW.px) = Y2p := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bK KeySliceW.pk) = Y1p := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bK KeySliceW.pv) = Pa := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bK KeySliceW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bK KeySliceW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bK KeySliceW.frontier) = f := by subst hx₁; wram_simp
  have x₁pa2 : x₁.regs pa2 = Pa' := by subst hx₁; wram_simp
  have x₁pd : x₁.regs pd = PD := by subst hx₁; wram_simp [hPD]
  have x₁pt : x₁.regs pt = PT := by subst hx₁; wram_simp [hPT]
  have x₁pfr : x₁.regs pfr = PF := by subst hx₁; wram_simp [hPF]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁pa : x₁.regs pa = Pa := by subst hx₁; wram_simp
  have hX₁ : VecListAt w (x₁.comap bK).mem ((x₁.comap bK).regs KeySliceW.px)
      (T'.Y.map (projF G fr.B₂)).get f := by
    show VecListAt w x₁.mem (x₁.regs (bK KeySliceW.px)) _ f; rw [a₁, em₁]; exact hY2
  have hK₁ : VecListAt w (x₁.comap bK).mem ((x₁.comap bK).regs KeySliceW.pk)
      (T'.Y.map (projF G fr.B₁)).get f := by
    show VecListAt w x₁.mem (x₁.regs (bK KeySliceW.pk)) _ f; rw [a₂, em₁]; exact hY1
  have hv₁ : VecAt w (x₁.comap bK).mem ((x₁.comap bK).regs KeySliceW.pv) a f := by
    show VecAt w x₁.mem (x₁.regs (bK KeySliceW.pv)) a f; rw [a₃, em₁]; exact hva
  wram_call ((KeySliceW.exec hw (x₁.comap bK) (X := T'.Y.map (projF G fr.B₂))
    (K := T'.Y.map (projF G fr.B₁)) (v := a) (f := f) hlenY a₄ a₅ a₆ hX₁ hK₁ hv₁
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hS₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨SY, hSY⟩ : ∃ p, y₁.regs kRes = p := ⟨_, rfl⟩
  have hS₁' : VecListAt w y₁.mem SY (asmSlice (projF G fr.B₁) (projF G fr.B₂) T'.Y a).get F₁ := by
    rw [asmSlice_eq_keyFilter, ← hSY, ← hF₁]; exact hS₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + KeySliceW.time w (T'.Y.map (projF G fr.B₂)) (T'.Y.map (projF G fr.B₁)) a :=
    by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 180, 150 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b ha => by rw [hmem₁ b ha, em₁]
  have y₁pa2 : y₁.regs pa2 = Pa' := by rw [k₁ pa2 (by decide), x₁pa2]
  have y₁pd : y₁.regs pd = PD := by rw [k₁ pd (by decide), x₁pd]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  have y₁Z2 : y₁.mem (PD + 5) = Z2p := by rw [hm₁ _ (by omega), hZ2p]
  have y₁Z1 : y₁.mem (PD + 4) = Z1p := by rw [hm₁ _ (by omega), hZ1p]
  -- the target slice
  wram_exec [hSY, hF₁, y₁pd, y₁Z2, y₁Z1, y₁pa2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bK KeySliceW.px) = Z2p := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bK KeySliceW.pk) = Z1p := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bK KeySliceW.pv) = Pa' := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bK KeySliceW.beta) = radix w := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bK KeySliceW.half) = w / 2 := by subst hx₂; wram_simp
  have b₆ : x₂.regs (bK KeySliceW.frontier) = F₁ := by subst hx₂; wram_simp
  have hX₂ : VecListAt w (x₂.comap bK).mem ((x₂.comap bK).regs KeySliceW.px)
      (T'.Z.map (projF G fr.B₂)).get F₁ := by
    show VecListAt w x₂.mem (x₂.regs (bK KeySliceW.px)) _ F₁
    rw [b₁, em₂]; exact Proj.vecListAt_mono (hZ2.mono_mem hm₁) hlo₁'
  have hK₂ : VecListAt w (x₂.comap bK).mem ((x₂.comap bK).regs KeySliceW.pk)
      (T'.Z.map (projF G fr.B₁)).get F₁ := by
    show VecListAt w x₂.mem (x₂.regs (bK KeySliceW.pk)) _ F₁
    rw [b₂, em₂]; exact Proj.vecListAt_mono (hZ1.mono_mem hm₁) hlo₁'
  have hv₂ : VecAt w (x₂.comap bK).mem ((x₂.comap bK).regs KeySliceW.pv) a' F₁ := by
    show VecAt w x₂.mem (x₂.regs (bK KeySliceW.pv)) a' F₁
    rw [b₃, em₂]; exact RatVec.vecAt_mono (hva'.mono_mem hm₁) hlo₁'
  have x₂sy : x₂.regs sy = SY := by subst hx₂; wram_simp
  have x₂pt : x₂.regs pt = PT := by subst hx₂; wram_simp [k₁ pt (by decide), x₁pt]
  have x₂pfr : x₂.regs pfr = PF := by subst hx₂; wram_simp [k₁ pfr (by decide), x₁pfr]
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp [k₁ one (by decide), x₁one]
  have x₂two : x₂.regs two = 2 := by subst hx₂; wram_simp [k₁ two (by decide), x₁two]
  have x₂zero : x₂.regs zero = 0 := by subst hx₂; wram_simp [k₁ zero (by decide), x₁zero]
  have x₂pa : x₂.regs pa = Pa := by subst hx₂; wram_simp [k₁ pa (by decide), x₁pa]
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  wram_call ((KeySliceW.exec hw (x₂.comap bK) (X := T'.Z.map (projF G fr.B₂))
    (K := T'.Z.map (projF G fr.B₁)) (v := a') (f := F₁) hlenZ b₄ b₅ b₆ hX₂ hK₂ hv₂
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨hS₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨SZ, hSZ⟩ : ∃ p, y₂.regs kRes = p := ⟨_, rfl⟩
  have hS₂' : VecListAt w y₂.mem SZ (asmSlice (projF G fr.B₁) (projF G fr.B₂) T'.Z a').get F₂ := by
    rw [asmSlice_eq_keyFilter, ← hSZ, ← hF₂]; exact hS₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ +
      KeySliceW.time w (T'.Z.map (projF G fr.B₂)) (T'.Z.map (projF G fr.B₁)) a' := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 180, 150 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ b < F₁, y₂.mem b = y₁.mem b := fun b hb => by rw [hmem₂ b hb, em₂]
  have hm₂x : ∀ b < f, y₂.mem b = x.mem b := fun b hb => by rw [hm₂ b (by omega), hm₁ b hb]
  have y₂sy : y₂.regs sy = SY := by rw [k₂ sy (by decide), x₂sy]
  have y₂pt : y₂.regs pt = PT := by rw [k₂ pt (by decide), x₂pt]
  have y₂pfr : y₂.regs pfr = PF := by rw [k₂ pfr (by decide), x₂pfr]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), x₂one]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by decide), x₂two]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide), x₂zero]
  have y₂pa : y₂.regs pa = Pa := by rw [k₂ pa (by decide), x₂pa]
  have y₂pa2 : y₂.regs pa2 = Pa' := by rw [k₂ pa2 (by decide)]; subst hx₂; wram_simp [y₁pa2]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide), x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide), x₂half]
  obtain ⟨hT9, -, -, -, -, -, -, -, -, hTkY, hTkZ⟩ := hT
  obtain ⟨KYp, hKYp⟩ : ∃ p, x.mem (PT + 8) = p := ⟨_, rfl⟩
  obtain ⟨KZp, hKZp⟩ : ∃ p, x.mem (PT + 9) = p := ⟨_, rfl⟩
  rw [hKYp] at hTkY
  rw [hKZp] at hTkZ
  have y₂KY : y₂.mem (PT + 8) = KYp := by rw [hm₂x _ (by omega), hKYp]
  have fF : ∀ c, c ≤ 2 → Fits w (F₂ + c) := fun c hc => hfit.of_le (by omega)
  have fF1 := fF 1 (by omega)
  have fF2 := fF 2 (by omega)
  have fP8 : Fits w (PT + 8) := hfit.of_le (by omega)
  have h8 : Fits w 8 := h10.of_le (by omega)
  -- the translation by `a` pushed on the pending maps of the source labels
  wram_exec [hSZ, hF₂, y₂zero, y₂one, y₂pa, y₂two, y₂pt, y₂KY]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ b < F₂, x₃.mem b = y₂.mem b := fun b hb => by subst hx₃; wram_simp
  have hkey : Step4CoW.AsmKeyAt w x₃.mem F₂ (AsmKey.shift a) (F₂ + 2) := by
    refine ⟨by omega, by subst hx₃; wram_simp, ?_⟩
    have e : x₃.mem (F₂ + 1) = Pa := by subst hx₃; wram_simp
    rw [e]
    exact RatVec.vecAt_mono (hva.mono_mem fun b hb => by rw [em₃ b (by omega), hm₂x b hb])
      (by omega)
  have c₁ : x₃.regs (bC ConsW.pl) = KYp := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bC ConsW.pq) = F₂ := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bC ConsW.frontier) = F₂ + 2 := by subst hx₃; wram_simp
  have hlC : ArrAt (asmKeyRep n) 1 w (x₃.comap bC).mem ((x₃.comap bC).regs ConsW.pl) T'.keysY
      (F₂ + 2) := by
    have e : (x₃.comap bC).regs ConsW.pl = KYp := c₁
    rw [e]
    exact ((asmKeysAt_iff.1 hTkY).mono_mem fun b hb => by
      rw [show (x₃.comap bC).mem b = x₃.mem b from rfl, em₃ b (by omega), hm₂x b hb]).mono
      (by omega)
  have hqC : (asmKeyRep n).At w (x₃.comap bC).mem ((x₃.comap bC).regs ConsW.pq) (AsmKey.shift a)
      (F₂ + 2) := by
    have e : (x₃.comap bC).regs ConsW.pq = F₂ := c₂
    rw [e]; exact hkey
  have x₃sy : x₃.regs sy = SY := by subst hx₃; wram_simp [y₂sy]
  have x₃sz : x₃.regs sz = SZ := by subst hx₃; wram_simp
  have x₃pt : x₃.regs pt = PT := by subst hx₃; wram_simp [y₂pt]
  have x₃pfr : x₃.regs pfr = PF := by subst hx₃; wram_simp [y₂pfr]
  have x₃one : x₃.regs one = 1 := by subst hx₃; wram_simp [y₂one]
  have x₃two : x₃.regs two = 2 := by subst hx₃; wram_simp [y₂two]
  have x₃zero : x₃.regs zero = 0 := by subst hx₃; wram_simp [y₂zero]
  have x₃pa2 : x₃.regs pa2 = Pa' := by subst hx₃; wram_simp [y₂pa2]
  have x₃beta : x₃.regs beta = radix w := by subst hx₃; wram_simp [y₂beta]
  have x₃half : x₃.regs half = w / 2 := by subst hx₃; wram_simp [y₂half]
  wram_call ((ConsW.exec hw (x₃.comap bC) (R := asmKeyRep n) (l := T'.keysY)
    (a := AsmKey.shift a) (f := F₂ + 2) c₃ hlC hqC (hfit.of_le (by omega))).rename
    (natBank_injective _)) with y₃ ⟨⟨hK₃, hres₃⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs cFrontier = F := ⟨_, rfl⟩
  have hres₃' : y₃.regs cRes = F₂ + 2 := hres₃
  have hK₃' : ArrAt (asmKeyRep n) 1 w y₃.mem (F₂ + 2) (AsmKey.shift a :: T'.keysY) F₃ := by
    rw [← hres₃', ← hF₃]; exact hK₃
  have hlo₃' : F₂ + 2 ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + 2 + ConsW.time T'.keysY.length := by rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin 180, 150 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₃ : ∀ b < F₂ + 2, y₃.mem b = x₃.mem b := hmem₃
  have hm₃x : ∀ b < f, y₃.mem b = x.mem b := fun b hb => by
    rw [hm₃ b (by omega), em₃ b (by omega), hm₂x b hb]
  have y₃sy : y₃.regs sy = SY := by rw [k₃ sy (by decide), x₃sy]
  have y₃sz : y₃.regs sz = SZ := by rw [k₃ sz (by decide), x₃sz]
  have y₃pt : y₃.regs pt = PT := by rw [k₃ pt (by decide), x₃pt]
  have y₃pfr : y₃.regs pfr = PF := by rw [k₃ pfr (by decide), x₃pfr]
  have y₃one : y₃.regs one = 1 := by rw [k₃ one (by decide), x₃one]
  have y₃two : y₃.regs two = 2 := by rw [k₃ two (by decide), x₃two]
  have y₃zero : y₃.regs zero = 0 := by rw [k₃ zero (by decide), x₃zero]
  have y₃pa2 : y₃.regs pa2 = Pa' := by rw [k₃ pa2 (by decide), x₃pa2]
  have y₃beta : y₃.regs beta = radix w := by rw [k₃ beta (by decide), x₃beta]
  have y₃half : y₃.regs half = w / 2 := by rw [k₃ half (by decide), x₃half]
  have y₃KZ : y₃.mem (PT + 9) = KZp := by rw [hm₃x _ (by omega), hKZp]
  have fG : ∀ c, c ≤ 2 → Fits w (F₃ + c) := fun c hc => hfit.of_le (by omega)
  have fG1 := fG 1 (by omega)
  have fG2 := fG 2 (by omega)
  have fP9 : Fits w (PT + 9) := hfit.of_le (by omega)
  have h9 : Fits w 9 := h10.of_le (by omega)
  -- the translation by `a'` pushed on the pending maps of the target labels
  wram_exec [hres₃', hF₃, y₃zero, y₃one, y₃pa2, y₃two, y₃pt, y₃KZ]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : ∀ b < F₃, x₄.mem b = y₃.mem b := fun b hb => by subst hx₄; wram_simp
  have hkey' : Step4CoW.AsmKeyAt w x₄.mem F₃ (AsmKey.shift a') (F₃ + 2) := by
    refine ⟨by omega, by subst hx₄; wram_simp, ?_⟩
    have e : x₄.mem (F₃ + 1) = Pa' := by subst hx₄; wram_simp
    rw [e]
    exact RatVec.vecAt_mono (hva'.mono_mem fun b hb => by rw [em₄ b (by omega), hm₃x b hb])
      (by omega)
  have d₁ : x₄.regs (bC ConsW.pl) = KZp := by subst hx₄; wram_simp
  have d₂ : x₄.regs (bC ConsW.pq) = F₃ := by subst hx₄; wram_simp
  have d₃ : x₄.regs (bC ConsW.frontier) = F₃ + 2 := by subst hx₄; wram_simp
  have hlC' : ArrAt (asmKeyRep n) 1 w (x₄.comap bC).mem ((x₄.comap bC).regs ConsW.pl) T'.keysZ
      (F₃ + 2) := by
    have e : (x₄.comap bC).regs ConsW.pl = KZp := d₁
    rw [e]
    exact ((asmKeysAt_iff.1 hTkZ).mono_mem fun b hb => by
      rw [show (x₄.comap bC).mem b = x₄.mem b from rfl, em₄ b (by omega), hm₃x b hb]).mono
      (by omega)
  have hqC' : (asmKeyRep n).At w (x₄.comap bC).mem ((x₄.comap bC).regs ConsW.pq)
      (AsmKey.shift a') (F₃ + 2) := by
    have e : (x₄.comap bC).regs ConsW.pq = F₃ := d₂
    rw [e]; exact hkey'
  have x₄sy : x₄.regs sy = SY := by subst hx₄; wram_simp [y₃sy]
  have x₄sz : x₄.regs sz = SZ := by subst hx₄; wram_simp [y₃sz]
  have x₄ky : x₄.regs ky = F₂ + 2 := by subst hx₄; wram_simp
  have x₄pt : x₄.regs pt = PT := by subst hx₄; wram_simp [y₃pt]
  have x₄pfr : x₄.regs pfr = PF := by subst hx₄; wram_simp [y₃pfr]
  have x₄one : x₄.regs one = 1 := by subst hx₄; wram_simp [y₃one]
  have x₄two : x₄.regs two = 2 := by subst hx₄; wram_simp [y₃two]
  have x₄beta : x₄.regs beta = radix w := by subst hx₄; wram_simp [y₃beta]
  have x₄half : x₄.regs half = w / 2 := by subst hx₄; wram_simp [y₃half]
  wram_call ((ConsW.exec hw (x₄.comap bC) (R := asmKeyRep n) (l := T'.keysZ)
    (a := AsmKey.shift a') (f := F₃ + 2) d₃ hlC' hqC' (hfit.of_le (by omega))).rename
    (natBank_injective _)) with y₄ ⟨⟨hK₄, hres₄⟩, hlo₄, hhi₄, hmem₄, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs cFrontier = F := ⟨_, rfl⟩
  have hres₄' : y₄.regs cRes = F₃ + 2 := hres₄
  have hK₄' : ArrAt (asmKeyRep n) 1 w y₄.mem (F₃ + 2) (AsmKey.shift a' :: T'.keysZ) F₄ := by
    rw [← hres₄', ← hF₄]; exact hK₄
  have hlo₄' : F₃ + 2 ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + 2 + ConsW.time T'.keysZ.length := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ q : Fin 180, 150 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₄ : ∀ b < F₃ + 2, y₄.mem b = x₄.mem b := hmem₄
  have hm₄x : ∀ b < f, y₄.mem b = x.mem b := fun b hb => by
    rw [hm₄ b (by omega), em₄ b (by omega), hm₃x b hb]
  have y₄sy : y₄.regs sy = SY := by rw [k₄ sy (by decide), x₄sy]
  have y₄sz : y₄.regs sz = SZ := by rw [k₄ sz (by decide), x₄sz]
  have y₄ky : y₄.regs ky = F₂ + 2 := by rw [k₄ ky (by decide), x₄ky]
  have y₄pt : y₄.regs pt = PT := by rw [k₄ pt (by decide), x₄pt]
  have y₄pfr : y₄.regs pfr = PF := by rw [k₄ pfr (by decide), x₄pfr]
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by decide), x₄one]
  have y₄two : y₄.regs two = 2 := by rw [k₄ two (by decide), x₄two]
  have y₄beta : y₄.regs beta = radix w := by rw [k₄ beta (by decide), x₄beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by decide), x₄half]
  obtain ⟨hp7, -, -, -, -, hB2, -, -, -⟩ := hfr
  obtain ⟨PB2, hPB2⟩ : ∃ p, x.mem (PF + 4) = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.mem (PF + 6) = p := ⟨_, rfl⟩
  have hB2' : VecListAt w x.mem PB2 fr.B₂.get f := by rw [← hPB2]; exact hB2
  have y₄B : y₄.mem (PF + 4) = PB2 := by rw [hm₄x _ (by omega), hPB2]
  have y₄G : y₄.mem (PF + 6) = PG2 := by rw [hm₄x _ (by omega), hPG2]
  have y₄Bl : y₄.mem PB2 = fr.B₂.length := by rw [hm₄x _ (by have := hB2'.1; omega)]; exact hB2'.2.1
  have r5 : y₄.mem (PT + 5) = x.mem (PT + 5) := hm₄x _ (by omega)
  have r6 : y₄.mem (PT + 6) = x.mem (PT + 6) := hm₄x _ (by omega)
  have r7 : y₄.mem (PT + 7) = x.mem (PT + 7) := hm₄x _ (by omega)
  have fq : ∀ c, c ≤ 10 → Fits w (F₄ + c) := fun c hc => hfit.of_le (by omega)
  have g1 := fq 1 (by omega)
  have g2 := fq 2 (by omega)
  have g3 := fq 3 (by omega)
  have g4 := fq 4 (by omega)
  have g5 := fq 5 (by omega)
  have g6 := fq 6 (by omega)
  have g7 := fq 7 (by omega)
  have g8 := fq 8 (by omega)
  have g9 := fq 9 (by omega)
  have g10 := fq 10 (by omega)
  have fp : ∀ c, c ≤ 7 → Fits w (PT + c) := fun c hc => hfit.of_le (by omega)
  have fp5 := fp 5 (by omega)
  have fp6 := fp 6 (by omega)
  have fp7 := fp 7 (by omega)
  have ff4 : Fits w (PF + 4) := hfit.of_le (by omega)
  have ff6 : Fits w (PF + 6) := hfit.of_le (by omega)
  have h6 : Fits w 6 := h10.of_le (by omega)
  have h7 : Fits w 7 := h10.of_le (by omega)
  -- the record
  wram_exec [hres₄', hF₄, y₄pfr, y₄B, y₄Bl, y₄G, y₄sy, y₄sz, y₄pt, r5, r6, r7, y₄ky, y₄one,
    y₄two]
  have hT' : Step4CoW.AsmTabAt w x.mem PT T' f := hTc
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun b hb => by wram_simp; exact hm₄x b hb,
    fun q hq => ?_⟩
  · refine firstCall_at (R := F₄) (F := F₄ + 10) (SY := SY) (SZ := SZ) (KY := F₂ + 2)
      (KZ := F₃ + 2) (hfr := hfrc) (hT := hT') (fun b hb => ?_)
      (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · wram_simp; exact hm₄x b hb
    all_goals (try (wram_simp [hPB2, hPG2]; done))
    · exact Proj.vecListAt_mono (hS₁'.mono_mem fun b hb => by
        wram_simp; rw [hm₄ b (by omega), em₄ b (by omega), hm₃ b (by omega),
          em₃ b (by omega), hm₂ b hb]) (by omega)
    · exact Proj.vecListAt_mono (hS₂'.mono_mem fun b hb => by
        wram_simp; rw [hm₄ b (by omega), em₄ b (by omega), hm₃ b (by omega), em₃ b hb])
        (by omega)
    · exact asmKeysAt_iff.2 ((hK₃'.mono_mem fun b hb => by
        wram_simp; rw [hm₄ b (by omega), em₄ b hb]).mono (by omega))
    · exact asmKeysAt_iff.2 ((hK₄'.mono_mem fun b hb => by wram_simp).mono (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp; rw [y₄beta, hbeta]
    · wram_simp; rw [y₄half, hhalf]

end FirstW

/-- **The phase `FirstCode`** (the first call at a label pair), for every Hermite oracle. -/
def firstCodeOf (HO : HermiteOracle) : AsmCoW.FirstCode HO where
  r := 180
  code := FirstW.program
  pg := FirstW.pg
  pfr := FirstW.pfr
  pt := FirstW.pt
  pd := FirstW.pd
  pi := FirstW.pi
  pj := FirstW.pj
  beta := FirstW.beta
  half := FirstW.half
  frontier := FirstW.frontier
  res := FirstW.res
  roles_nodup := by decide
  time := fun w {_ _} G fr T' q => FirstW.time w G fr T' q
  exec := fun {_} x {_ _ _ _ _ _ _ _ q} hw hbeta hhalf hf _ _ hfr hT hpd hi hj hil hjl hq hfit => by
    subst hq
    exact FirstW.exec hw x hbeta hhalf hf hfr hT hpd hi hj hil hjl rfl rfl hfit

/-- **One fixed program**: the program of `firstCodeOf HO` is `FirstW.program` (proof `rfl`). -/
theorem firstCodeOf_code (HO : HermiteOracle) : (firstCodeOf HO).code = FirstW.program :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
