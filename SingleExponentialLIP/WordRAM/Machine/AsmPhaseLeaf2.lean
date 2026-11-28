import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter2

/-!
# Lemma 18 on the word RAM: the label maps of a leaf and the environment of its candidates

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.
The leaf `asmTabLeaf PF MO HO G G' T` merges the candidates `asmTabLeafCand … T g` for `g` in
`1 :: T.gens`.

* `leafEnvRep G G' T`: the environment `[→G, →G', →T]` of the candidates (a `MemRep` of `Unit`
  for the given data).
* **`LeafPrepW`** (`LeafPrepW.exec`): the list `1 :: T.gens` (the identity by `GLOneW`, then
  `ConsW`) and the environment record.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-- **The environment of the leaf candidates**: the record `[→G, →G', →T]`. -/
def leafEnvRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (T : AsmTab n n') : MemRep Unit :=
  ⟨fun w m p _ f => p + 2 < f ∧ MatAt w m (m p) G f ∧ MatAt w m (m (p + 1)) G' f ∧
      Step4CoW.AsmTabAt w m (m (p + 2)) T f,
    fun h hm => ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.1.mono_mem hm,
      by rw [hm _ (by have := h.1; omega)]; exact h.2.2.1.mono_mem hm,
      by rw [hm _ h.1]; exact h.2.2.2.mono_mem hm⟩,
    fun h hf => ⟨by have := h.1; omega, RatVec.matAt_mono h.2.1 hf, RatVec.matAt_mono h.2.2.1 hf,
      h.2.2.2.mono hf⟩⟩

/-- An array read in a memory agreeing below its bound, at a larger bound. -/
theorem arrAt_congr {α : Type*} {R : MemRep α} {o w : ℕ} {m m' : ℕ → ℕ} {p p' : ℕ} {l : List α}
    {F F' : ℕ} (h : ArrAt R o w m p l F) (hm : ∀ a < F, m' a = m a) (hp : p' = p) (hF : F ≤ F') :
    ArrAt R o w m' p' l F' := by
  subst hp
  exact (h.mono_mem hm).mono hF

/-- **The environment record**, cell by cell. -/
theorem leafEnv_at {w : ℕ} {m mx : ℕ → ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'} {P F F₀ PG PG2 PT P' F' : ℕ}
    (hG : MatAt w mx PG G F₀) (hG' : MatAt w mx PG2 G' F₀)
    (hT : Step4CoW.AsmTabAt w mx PT T F₀) (hm : ∀ a < F₀, m a = mx a) (hF₀ : F₀ ≤ F)
    (hPF : P + 2 < F) (c0 : m P = PG) (c1 : m (P + 1) = PG2) (c2 : m (P + 2) = PT)
    (hP' : P' = P) (hF' : F' = F) : (leafEnvRep G G' T).At w m P' () F' := by
  subst hP' hF'
  exact ⟨hPF, by rw [c0]; exact RatVec.matAt_mono (hG.mono_mem hm) hF₀,
    by rw [c1]; exact RatVec.matAt_mono (hG'.mono_mem hm) hF₀,
    by rw [c2]; exact (hT.mono_mem hm).mono hF₀⟩

namespace LeafPrepW

/-- Input: `G` (preserved). -/
abbrev pg : Fin 40 := 16
/-- Input: `G'` (preserved). -/
abbrev pg2 : Fin 40 := 17
/-- Input: the instance (preserved). -/
abbrev pt : Fin 40 := 18
/-- The first free address. -/
abbrev frontier : Fin 40 := 19
/-- Output: the list `1 :: T.gens`. -/
abbrev gl : Fin 40 := 20
/-- Output: the environment record. -/
abbrev env : Fin 40 := 21
/-- Constant one. -/
abbrev one : Fin 40 := 22
/-- Constant two. -/
abbrev two : Fin 40 := 23
/-- Scratch. -/
abbrev t : Fin 40 := 24
/-- The identity matrix. -/
abbrev idm : Fin 40 := 25
/-- The generators. -/
abbrev pgens : Fin 40 := 26
/-- The label dimension. -/
abbrev dw : Fin 40 := 27

/-- Bank register `GLOneW.dd`. -/
abbrev oDd : Fin 40 := 0
/-- Bank register `GLOneW.frontier`. -/
abbrev oFrontier : Fin 40 := 1
/-- Bank register `GLOneW.res`. -/
abbrev oRes : Fin 40 := 2
/-- Bank register `ConsW.pl`. -/
abbrev cPl : Fin 40 := 0
/-- Bank register `ConsW.pq`. -/
abbrev cPq : Fin 40 := 1
/-- Bank register `ConsW.frontier`. -/
abbrev cFrontier : Fin 40 := 2
/-- Bank register `ConsW.res`. -/
abbrev cRes : Fin 40 := 3

/-- The bank of `GLOneW`. -/
abbrev bO : Fin 16 → Fin 40 := natBank (by norm_num)
/-- The bank of `ConsW`. -/
abbrev bC : Fin 12 → Fin 40 := natBank (by norm_num)

/-- **The label maps of the leaf and the environment**: the identity (`GLOneW`), `1 :: T.gens`
(`ConsW`) and the record `[→G, →G', →T]`. -/
def program : Code .standard 40 := ram[
  one ← #1; two ← #2;
  dw ← *pt; oDd ← dw; oFrontier ← frontier;
  ⟪GLOneW.program.rename bO⟫;
  t ← oRes; idm ← *t; frontier ← oFrontier;
  t ← pt + two; pgens ← *t;
  cPl ← pgens; cPq ← idm; cFrontier ← frontier;
  ⟪ConsW.program.rename bC⟫;
  gl ← cRes; frontier ← cFrontier;
  env ← frontier; *env ← pg; t ← env + one; *t ← pg2; t ← env + two; *t ← pt; t ← #3;
  frontier ← env + t ]

/-- The instruction bound (also a bound on the cells). -/
def time (T : AsmTab n n') : ℕ :=
  GLOneW.time T.w + GLOneW.alloc T.w +
    ConsW.time T.gens.length + 30

set_option maxHeartbeats 4000000 in
/-- **The label maps of the leaf and the environment on the word RAM.** For `w ≥ 2`, `G` at `pg`,
`G'` at `pg2` (`MatAt`) and an instance `T` at `pt` (`AsmTabAt`), below the frontier `f`, with
`f + time T` fitting a word, the program leaves at `gl` the list `1 :: T.gens`
(`ArrAt (glRep T.w) 1`) and at `env` the record of the environment (`leafEnvRep G G' T`), within
`time T` instructions; in the shape `CitedRun` (`pg`, `pg2`, `pt` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'} {f : ℕ} (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg2) G' f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T f) (hfit : Fits w (f + time T)) :
    CitedRun w program x frontier [pg, pg2, pt] f (time T) fun y =>
      ArrAt (glRep T.w) 1 w y.mem (y.regs gl) (1 :: T.gens) (y.regs frontier) ∧
        (leafEnvRep G G' T).At w y.mem (y.regs env) () (y.regs frontier) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPG2] at hG'
  rw [hPT] at hT
  have hTc := hT
  obtain ⟨hT9, hTw, hTb, hTg, -, -, -, -, -, -, -⟩ := hT
  obtain ⟨PGS, hPGS⟩ : ∃ p, x.mem (PT + 2) = p := ⟨_, rfl⟩
  rw [hPGS] at hTg
  have hwf : T.w < f := by have := hTb.1; have := hTb.2.1; omega
  have htm : time T = GLOneW.time T.w + GLOneW.alloc T.w +
      ConsW.time T.gens.length + 30 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have fp2 : Fits w (PT + 2) := hfit.of_le (by omega)
  have fw : Fits w T.w := hfit.of_le (by omega)
  -- the identity
  unfold CitedRun program
  wram_exec [hPT, hTw, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bO GLOneW.dd) = T.w := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bO GLOneW.frontier) = f := by subst hx₁; wram_simp
  have x₁pt : x₁.regs pt = PT := by subst hx₁; wram_simp [hPT]
  have x₁pg : x₁.regs pg = PG := by subst hx₁; wram_simp [hPG]
  have x₁pg2 : x₁.regs pg2 = PG2 := by subst hx₁; wram_simp [hPG2]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  wram_call (GLOneW.exec_rename bO (natBank_injective _) hw x₁ (dim := T.w)
    (f := f) a₁ a₂ (hfit.of_le (by omega))) with y₁ ⟨hres₁, hgl₁, hfr₁, hmem₁, -, hout₁⟩
  have hres₁' : y₁.regs oRes = f := hres₁
  have hfr₁' : y₁.regs oFrontier = f + GLOneW.alloc T.w := hfr₁
  have hP₁ : TupleTransporterW.GLPairAt w y₁.mem f (1 : GL (Fin T.w) ℤ) (f + GLOneW.alloc T.w) :=
    hgl₁ y₁.mem fun _ _ _ => rfl
  have k₁ : ∀ q : Fin 40, 16 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  obtain ⟨ID, hID⟩ : ∃ p, y₁.mem f = p := ⟨_, rfl⟩
  have hI₁ : IntMatTableAt w y₁.mem ID (1 : GL (Fin T.w) ℤ).1
      (f + GLOneW.alloc T.w) := by rw [← hID]; exact hP₁.2.1
  have y₁pt : y₁.regs pt = PT := by rw [k₁ pt (by decide), x₁pt]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁gs : y₁.mem (PT + 2) = PGS := by rw [hm₁ _ (by omega), hPGS]
  -- `1 :: T.gens`
  wram_exec [hres₁', hID, hfr₁', y₁pt, y₁two, y₁gs]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bC ConsW.pl) = PGS := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bC ConsW.pq) = ID := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bC ConsW.frontier) = f + GLOneW.alloc T.w := by
    subst hx₂; wram_simp
  have x₂pt : x₂.regs pt = PT := by subst hx₂; wram_simp [y₁pt]
  have x₂pg : x₂.regs pg = PG := by subst hx₂; wram_simp [k₁ pg (by decide), x₁pg]
  have x₂pg2 : x₂.regs pg2 = PG2 := by subst hx₂; wram_simp [k₁ pg2 (by decide), x₁pg2]
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp [k₁ one (by decide), x₁one]
  have x₂two : x₂.regs two = 2 := by subst hx₂; wram_simp [y₁two]
  have hlC : ArrAt (glRep T.w) 1 w (x₂.comap bC).mem ((x₂.comap bC).regs ConsW.pl) T.gens
      (f + GLOneW.alloc T.w) := by
    have e : (x₂.comap bC).regs ConsW.pl = PGS := b₁
    rw [e]
    exact ((glListAt_iff.1 hTg).mono_mem fun b hb => by
      rw [show (x₂.comap bC).mem b = x₂.mem b from rfl, em₂, hm₁ b hb]).mono (by omega)
  have hqC : (glRep T.w).At w (x₂.comap bC).mem ((x₂.comap bC).regs ConsW.pq) 1
      (f + GLOneW.alloc T.w) := by
    have e : (x₂.comap bC).regs ConsW.pq = ID := b₂
    rw [e]
    show IntMatTableAt w x₂.mem ID _ _
    rw [em₂]; exact hI₁
  wram_call ((ConsW.exec hw (x₂.comap bC) (R := glRep T.w) (l := T.gens) (a := 1)
    (f := f + GLOneW.alloc T.w) b₃ hlC hqC (hfit.of_le (by omega))).rename
    (natBank_injective _)) with y₂ ⟨⟨hK₂, hres₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cFrontier = F := ⟨_, rfl⟩
  have hres₂' : y₂.regs cRes = f + GLOneW.alloc T.w := hres₂
  have hK₂' : ArrAt (glRep T.w) 1 w y₂.mem (f + GLOneW.alloc T.w)
      (1 :: T.gens) F₂ := by rw [← hres₂', ← hF₂]; exact hK₂
  have hlo₂' : f + GLOneW.alloc T.w ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + GLOneW.alloc T.w + ConsW.time T.gens.length := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 40, 16 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₂ : ∀ b < f + GLOneW.alloc T.w, y₂.mem b = x₂.mem b := hmem₂
  have hmx : ∀ b < f, y₂.mem b = x.mem b := fun b hb => by
    rw [hm₂ b (by omega), em₂, hm₁ b hb]
  have y₂pt : y₂.regs pt = PT := by rw [k₂ pt (by decide), x₂pt]
  have y₂pg : y₂.regs pg = PG := by rw [k₂ pg (by decide), x₂pg]
  have y₂pg2 : y₂.regs pg2 = PG2 := by rw [k₂ pg2 (by decide), x₂pg2]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), x₂one]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by decide), x₂two]
  have fq : ∀ c, c ≤ 3 → Fits w (F₂ + c) := fun c hc => hfit.of_le (by omega)
  have g1 := fq 1 (by omega)
  have g2 := fq 2 (by omega)
  have g3 := fq 3 (by omega)
  -- the environment record
  wram_exec [hres₂', hF₂, y₂pt, y₂pg, y₂pg2, y₂one, y₂two]
  refine ⟨⟨arrAt_congr hK₂' (fun b hb => ?_) ?_ ?_,
    leafEnv_at (P := F₂) (F := F₂ + 3) hG hG' hTc (fun b hb => ?_) (by omega) (by omega) ?_ ?_ ?_
      ?_ ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun b hb => by wram_simp; exact hmx b hb, fun q hq => ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp; omega
  · wram_simp; exact hmx b hb
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · wram_simp; rw [y₂pg, hPG]
    · wram_simp; rw [y₂pg2, hPG2]
    · wram_simp; rw [y₂pt, hPT]

end LeafPrepW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
