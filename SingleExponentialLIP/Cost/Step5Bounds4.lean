import SingleExponentialLIP.Cost.Step5Bounds3
import SingleExponentialLIP.WordRAM.CostMono3

/-!
# The table routine of Step 5 at the uniform bounds (Eq. (16), Lemmas 4, 5)

The table of the cosets `M_{z,z'}` of Eq. (16) of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* (§3.3, "Spanning stars") is computed on the word RAM by
`Step5TuplesW.MTabW` (`WordRAM/Machine/Step5Tuples10.lean`), whose instruction bound
`MTabW.time K G G' w fr ans` is stated at the actual data: for every pair `(z, z')` of a pivot and
an eligible target pivot (`pairT`), the level test, the pieces of `M_{z,z'}` (the pivot line
`PairCosetW`; for every level value, the levels, the tests of `R_D` (`RDPreW`), the lookup of the
centered levels in the stored answers (`LookupW`) and the extension by the centers (`RDPostW`)) and
their gluing (`GlueFoldW`, Lemma 5).

This module discharges the hypothesis `MTabTimeLe` of `Cost/Step5Bounds3.lean` for the table
routine `mtabSpec K G G'`: **`mtabTimeLe_mtabSpec`** gives the explicit bound `mtabBound` at

* `A = blockA n` points per side, data of height `H = shellHt c n n' b₀`, at most `A³` stored
  answers (`length_step5Answers_le`), keys and centered levels of at most `A` vectors with at most
  `dB = max (cdF n A (2H)) (cdF n' A (2H))` digits per entry (`Step5TriplesW.sizes_centered_le`);
* stored answers of rank at most `n` with at most `4^{n+1} + 2 n²` generators (they are answers of
  executed shell calls, `step5_lipExecCall_level`, `Cost/AnswerHeights.lean`);
* under the point filter hypothesis `Step5PointFilterTimeLe` (its `glue` field) and the Level-F
  hypothesis **`Step5TableHts`**: the gluings of the pieces of every `M_{z,z'}` of an executed
  Step 5 call meet `GlueHts`.

Then `subTimeLe_ofStep4_full` states `SubTimeLe` for the codes of the final theorem with no
hypothesis on the table routine.
-/

namespace SingleExponentialLIP.WordRAM.Step5Bounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.ShellStepBounds

variable {n n' : ℕ}

/-! ### Small facts -/

/-- `foldr max 0` from a bound on every element. -/
theorem step5_foldr_max_le {l : List ℕ} {P : ℕ} (h : ∀ x ∈ l, x ≤ P) : l.foldr max 0 ≤ P := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The digit bound `vdig` of a list of vectors from a bound on every entry. -/
theorem step5_vdig_le (w : ℕ) {k : ℕ} {L : List (Fin k → ℚ)} {D : ℕ}
    (h : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ D) : Step5TuplesW.LookupW.vdig w L ≤ D := by
  unfold Step5TuplesW.LookupW.vdig
  refine step5_foldr_max_le fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  refine step5_foldr_max_le fun y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact h v hv i

/-- The digit bound of the centered levels: at most `A` points of height at most `H` (with `G` of
height at most `H`), at word size `w ≥ 2`. -/
def centDig (n n' A H : ℕ) : ℕ := max (Step5TriplesW.cdF n A (2 * H)) (Step5TriplesW.cdF n' A (2 * H))

/-- **The centered levels** of a shell meeting the frame bounds: at most `A` vectors, with at most
`centDig n n' A H` digits per entry. -/
theorem step5_centered_levelF {w : ℕ} (hw : 2 ≤ w) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    {X : List (Vec m)} {rho2 a : ℚ} {z : Vec m} {A H : ℕ} (hXA : X.length ≤ A)
    (hM : ∀ i j, ht (M i j) ≤ H) (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H) {D : ℕ}
    (hD : Step5TriplesW.cdF m A (2 * H) ≤ D) :
    (centeredF M (levelF M X rho2 a z)).length ≤ A ∧
      Step5TuplesW.LookupW.vdig w (centeredF M (levelF M X rho2 a z)) ≤ D := by
  have hlen : (levelF M X rho2 a z).length ≤ A :=
    (Step5TriplesW.length_levelF_le X rho2 a z).trans hXA
  have hs := Step5TriplesW.sizes_centered_le hw (G := M) (Fl := levelF M X rho2 a z) (A := A)
    (β := 2 * H) (fun i j => step5_ratBits_le (hM i j))
    (fun v hv i => step5_ratBits_le (hX v (List.mem_of_mem_filter hv) i)) hlen
  refine ⟨by rw [centeredF, List.length_map]; exact hlen, step5_vdig_le w fun v hv i => ?_⟩
  exact (hs.2 v hv i).trans hD

/-! ### The lookup and the extension by the centers -/

/-- **The bound of the lookup of the stored answers** (`LookupW.time`): at most `NA` entries whose
keys and the argument have at most `A` vectors with at most `dB` digits per entry. -/
def lookupBound (n n' A NA dB : ℕ) : ℕ :=
  NA * (Step5TuplesW.VecListEqW.time n A dB + ShellW.VecEqW.alloc dB +
    Step5TuplesW.VecListEqW.time n' A dB + ShellW.VecEqW.alloc dB + 44) + 32

/-- The walk of the lookup from per-entry bounds. -/
theorem step5_lookupLoop_le (w : ℕ) {Y : List (Vec n)} {Y' : List (Vec n')} {A dB : ℕ} :
    ∀ ans : Step5CoAnswers n n', (∀ e ∈ ans, e.1.1.length ≤ A ∧ e.1.2.length ≤ A ∧
      Step5TuplesW.LookupW.dig2 w e.1.1 Y ≤ dB ∧ Step5TuplesW.LookupW.dig2 w e.1.2 Y' ≤ dB) →
      Step5TuplesW.LookupW.loopTime w Y Y' ans ≤
        ans.length * (Step5TuplesW.VecListEqW.time n A dB + ShellW.VecEqW.alloc dB +
          Step5TuplesW.VecListEqW.time n' A dB + ShellW.VecEqW.alloc dB + 44) + 2
  | [], _ => by simp [Step5TuplesW.LookupW.loopTime]
  | e :: es, h => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h e List.mem_cons_self
    have ih := step5_lookupLoop_le w es fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have c₁ := Step5TuplesW.VecListEqW.time_mono (le_refl n) h₁ h₃
    have c₂ := ShellW.VecEqW.alloc_mono h₃
    have c₃ := Step5TuplesW.VecListEqW.time_mono (le_refl n') h₂ h₄
    have c₄ := ShellW.VecEqW.alloc_mono h₄
    simp only [Step5TuplesW.LookupW.loopTime, Step5TuplesW.LookupW.entryTime, List.length_cons]
    rw [Nat.succ_mul]
    split_ifs <;> omega

/-- **The lookup at the uniform bounds.** -/
theorem lookupTime_le (w : ℕ) {Y : List (Vec n)} {Y' : List (Vec n')} {ans : Step5CoAnswers n n'}
    {A NA dB : ℕ} (hNA : ans.length ≤ NA) (hY : Step5TuplesW.LookupW.vdig w Y ≤ dB)
    (hY' : Step5TuplesW.LookupW.vdig w Y' ≤ dB)
    (hkeys : ∀ e ∈ ans, e.1.1.length ≤ A ∧ e.1.2.length ≤ A ∧
      Step5TuplesW.LookupW.vdig w e.1.1 ≤ dB ∧ Step5TuplesW.LookupW.vdig w e.1.2 ≤ dB) :
    Step5TuplesW.LookupW.time w Y Y' ans ≤ lookupBound n n' A NA dB := by
  have h := step5_lookupLoop_le w (Y := Y) (Y' := Y') (A := A) (dB := dB) ans fun e he =>
    ⟨(hkeys e he).1, (hkeys e he).2.1, max_le (hkeys e he).2.2.1 hY,
      max_le (hkeys e he).2.2.2 hY'⟩
  have h' : ans.length * (Step5TuplesW.VecListEqW.time n A dB + ShellW.VecEqW.alloc dB +
      Step5TuplesW.VecListEqW.time n' A dB + ShellW.VecEqW.alloc dB + 44) ≤
      NA * (Step5TuplesW.VecListEqW.time n A dB + ShellW.VecEqW.alloc dB +
      Step5TuplesW.VecListEqW.time n' A dB + ShellW.VecEqW.alloc dB + 44) :=
    Nat.mul_le_mul_right _ hNA
  unfold Step5TuplesW.LookupW.time lookupBound
  omega

/-- The coset found by the lookup is a stored answer. -/
theorem step5_solver_bd {ans : Step5CoAnswers n n'} {Y : List (Vec n)} {Y' : List (Vec n')}
    {d m : ℕ} (h : ∀ e ∈ ans, ∀ C, e.2 = some C → C.d ≤ d ∧ C.gens.length ≤ m) :
    ∀ C, step5CoSolver ans Y Y' = some C → C.d ≤ d ∧ C.gens.length ≤ m := by
  intro C hC
  unfold step5CoSolver at hC
  rcases hl : ans.lookup (Y, Y') with _ | o
  · rw [hl] at hC
    cases hC
  · rw [hl, Option.getD_some] at hC
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hl
    exact h ((Y, Y'), o) (by rw [e]; simp) C hC

/-- **The extension by the centers** (`RDPostW`) at the uniform bounds. -/
theorem rdPost_le {o : Option (CosetF n n')} {d m : ℕ}
    (h : ∀ C, o = some C → C.d ≤ d ∧ C.gens.length ≤ m) :
    BaseCosetsW.RDPostW.time n o ≤ BaseCosetsW.CenterExtendW.time n d m + 20 ∧
      BaseCosetsW.RDPostW.alloc o ≤ BaseCosetsW.CenterExtendW.alloc d m + 2 := by
  rcases o with _ | C
  · exact ⟨by simp [BaseCosetsW.RDPostW.time], by simp [BaseCosetsW.RDPostW.alloc]⟩
  · obtain ⟨hd, hm⟩ := h C rfl
    exact ⟨Nat.add_le_add_right (BaseCosetsW.CenterExtendW.time_mono (le_refl n) hd hm) 20,
      Nat.add_le_add_right (BaseCosetsW.CenterExtendW.alloc_mono hd hm) 2⟩

/-! ### The pieces of `M_{z,z'}` -/

/-- **The bound of one level piece** (`MTabW.levT`): the levels, the tests of `R_D`, the lookup
and the extension by the centers. -/
def levBound (n n' A H NA dB mL : ℕ) : ℕ :=
  Step5TriplesW.levelsTime n n' A A (2 * H) (Step5TriplesW.cL n n' (2 * H)) +
    Step5TriplesW.levelsAlloc A A (2 * H) (Step5TriplesW.cL n n' (2 * H)) +
    BaseCosetsW.RDPreW.time n n' A (2 * H) (2 * H) + BaseCosetsW.RDPreW.alloc n n' A (2 * H) (2 * H) +
    (lookupBound n n' A NA dB + (BaseCosetsW.CenterExtendW.time n n mL + 20) +
      (BaseCosetsW.CenterExtendW.alloc n mL + 2) + 20) + 60

/-- **The bound of the pivot line** (`PairCosetW.time`): the squared norms (`Form`) and their
comparison at the digits of the forms. -/
def pairCosetBound (n n' H : ℕ) : ℕ :=
  n * 12 + n' * 12 + (Form.time n (2 * H) (2 * H) + Form.time n' (2 * H) (2 * H) +
      RatEqW.time (valBits n n' H) (valBits n n' H) + 30) +
    Form.alloc n (2 * H) (2 * H) + Form.alloc n' (2 * H) (2 * H) + BaseCosetsW.ZeroCosetW.time +
    BaseCosetsW.ZeroCosetW.alloc + BaseCosetsW.LineCosetW.time + BaseCosetsW.LineCosetW.alloc + 80

/-- **The pivot line at the uniform bounds**, at word size `w ≥ 2`. -/
theorem pairCosetTime_le {w : ℕ} (hw : 2 ≤ w) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {z : Vec n} {z' : Vec n'} {β H : ℕ} (hβ : β ≤ 2 * H)
    (hG : ∀ i j, ht (G i j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H) (hz : ∀ k, ht (z k) ≤ H)
    (hz' : ∀ k, ht (z' k) ≤ H) :
    Step5TuplesW.PairCosetW.time w β β G G' z z' ≤ pairCosetBound n n' H := by
  have hn : n * n * (3 * H + 1) + 2 ≤ (n + n') * (n + n') * (3 * H + 1) + 2 := by gcongr <;> omega
  have hn' : n' * n' * (3 * H + 1) + 2 ≤ (n + n') * (n + n') * (3 * H + 1) + 2 := by
    gcongr <;> omega
  have d₁ : ratDigits w (form G z z) ≤ valBits n n' H :=
    (SectionsW.bits_of_ht hw ((ht_form_le hG hz hz).trans hn)).2
  have d₂ : ratDigits w (form G' z' z') ≤ valBits n n' H :=
    (SectionsW.bits_of_ht hw ((ht_form_le hG' hz' hz').trans hn')).2
  have f₁ := Form.time_mono (le_refl n) hβ hβ
  have f₂ := Form.time_mono (le_refl n') hβ hβ
  have f₃ := Form.alloc_mono (le_refl n) hβ hβ
  have f₄ := Form.alloc_mono (le_refl n') hβ hβ
  have f₅ := RatEqW.time_mono d₁ d₂
  unfold Step5TuplesW.PairCosetW.time Step5TuplesW.PairCosetW.formsTime pairCosetBound
  omega


/-- **One level piece at the uniform bounds** (`MTabW.levT`), for shells of at most `A` points,
the bit bound `β ≤ 2 H`, at most `NA` stored answers whose keys and the current centered levels
have at most `A` vectors with at most `dB` digits, and stored answers of rank at most `n` with at
most `mS` generators. -/
theorem levT_le (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ} {ans : Step5CoAnswers n n'}
    {β : ℕ} {z : Vec n} {z' : Vec n'} {a : ℚ} {A H NA dB mS : ℕ} (hXA : X.length ≤ A)
    (hX'A : X'.length ≤ A) (hβ : β ≤ 2 * H) (hNA : ans.length ≤ NA)
    (hcur : Step5TuplesW.LookupW.vdig w (centeredF G (levelF G X rho2 a z)) ≤ dB)
    (hcur' : Step5TuplesW.LookupW.vdig w (centeredF G' (levelF G' X' rho2' a z')) ≤ dB)
    (hkeys : ∀ e ∈ ans, e.1.1.length ≤ A ∧ e.1.2.length ≤ A ∧
      Step5TuplesW.LookupW.vdig w e.1.1 ≤ dB ∧ Step5TuplesW.LookupW.vdig w e.1.2 ≤ dB)
    (hans : ∀ e ∈ ans, ∀ C, e.2 = some C → C.d ≤ n ∧ C.gens.length ≤ mS) :
    Step5TuplesW.MTabW.levT w G G' X X' rho2 rho2' ans β z z' a ≤ levBound n n' A H NA dB mS := by
  have hL : Step5TriplesW.cL n n' β ≤ Step5TriplesW.cL n n' (2 * H) :=
    Step5TriplesW.cL_mono le_rfl le_rfl hβ
  have l₁ := Step5TriplesW.levelsTime_mono (le_refl n) (le_refl n') hXA hX'A hβ hL
  have l₂ := Step5TriplesW.levelsAlloc_mono hXA hX'A hβ hL
  have hF : (levelF G X rho2 a z).length ≤ A := (Step5TriplesW.length_levelF_le X rho2 a z).trans hXA
  have r₁ := BaseCosetsW.RDPreW.time_mono (le_refl n) (le_refl n') hF hβ hβ
  have r₂ := BaseCosetsW.RDPreW.alloc_mono (le_refl n) (le_refl n') hF hβ hβ
  have k₁ := lookupTime_le w hNA hcur hcur' hkeys
  obtain ⟨p₁, p₂⟩ := rdPost_le (n := n) (d := n) (m := mS)
    (step5_solver_bd (Y := centeredF G (levelF G X rho2 a z))
      (Y' := centeredF G' (levelF G' X' rho2' a z')) hans)
  unfold Step5TuplesW.MTabW.levT Step5TuplesW.MTabW.pieceCost levBound
  omega

/-- **The bound of the pieces of `M_{z,z'}`** (`MTabW.piecesT`): the pivot line, at most `A` level
pieces and the three arrays. -/
def piecesBound (n n' A H NA dB mS : ℕ) : ℕ :=
  pairCosetBound n n' H + 60 + (A * (levBound n n' A H NA dB mS + 2) + 4) +
    (3 * (DichotomyW.ChainToArray.time (A + 1) + 7) + 1)

/-- **The cell bound of the pieces of `M_{z,z'}`** (`MTabW.piecesA`). -/
def piecesABound (n n' A H NA dB mS : ℕ) : ℕ :=
  pairCosetBound n n' H + 12 + A * levBound n n' A H NA dB mS + 3 * (A + 3)

/-- The pieces of `M_{z,z'}` on the source side: `[z]`, then levels of `X`. -/
theorem pcP_facts {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 : ℚ} {LV : List ℚ}
    {z : Vec n} {A H : ℕ} (hXA : X.length ≤ A) (hz : ∀ k, ht (z k) ≤ H)
    (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H) (e : ℕ) :
    (Step5TuplesW.MTabW.pcP G X rho2 LV z e).length ≤ A + 1 ∧
      ∀ x ∈ Step5TuplesW.MTabW.pcP G X rho2 LV z e, ∀ k, ht (x k) ≤ H := by
  cases e with
  | zero =>
    refine ⟨by simp [Step5TuplesW.MTabW.pcP], fun x hx k => ?_⟩
    simp only [Step5TuplesW.MTabW.pcP, List.mem_singleton] at hx
    subst hx
    exact hz k
  | succ e =>
    show (levelF G X rho2 (LV.getD e 0) z).length ≤ A + 1 ∧
      ∀ x ∈ levelF G X rho2 (LV.getD e 0) z, ∀ k, ht (x k) ≤ H
    exact ⟨(Step5TriplesW.length_levelF_le X rho2 _ z).trans (by omega),
      fun x hx k => hX x (List.mem_of_mem_filter hx) k⟩

/-- The pieces of `M_{z,z'}` on the target side: `[z']`, then levels of `X'`. -/
theorem pcP2_facts {G' : Matrix (Fin n') (Fin n') ℚ} {X' : List (Vec n')} {rho2' : ℚ}
    {LV : List ℚ} {z' : Vec n'} {A H : ℕ} (hX'A : X'.length ≤ A) (hz' : ∀ k, ht (z' k) ≤ H)
    (hX' : ∀ x ∈ X', ∀ k, ht (x k) ≤ H) (e : ℕ) :
    (Step5TuplesW.MTabW.pcP2 G' X' rho2' LV z' e).length ≤ A + 1 ∧
      ∀ x ∈ Step5TuplesW.MTabW.pcP2 G' X' rho2' LV z' e, ∀ k, ht (x k) ≤ H := by
  cases e with
  | zero =>
    refine ⟨by simp [Step5TuplesW.MTabW.pcP2], fun x hx k => ?_⟩
    simp only [Step5TuplesW.MTabW.pcP2, List.mem_singleton] at hx
    subst hx
    exact hz' k
  | succ e =>
    show (levelF G' X' rho2' (LV.getD e 0) z').length ≤ A + 1 ∧
      ∀ x ∈ levelF G' X' rho2' (LV.getD e 0) z', ∀ k, ht (x k) ≤ H
    exact ⟨(Step5TriplesW.length_levelF_le X' rho2' _ z').trans (by omega),
      fun x hx k => hX' x (List.mem_of_mem_filter hx) k⟩

/-- **The bound of one pair of the table** (`MTabW.pairT`): the level test, the pieces of
`M_{z,z'}` (instructions and cells) and their gluing of at most `A + 1` pieces (Lemma 5). -/
def pairBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A H NA dB mS d m h mP βP PB : ℕ) : ℕ :=
  Step5TriplesW.frontTime n n' A A (2 * H) + Step5TriplesW.frontAlloc n n' A A (2 * H) +
    (piecesBound n n' A H NA dB mS + 20) + (piecesABound n n' A H NA dB mS + 2) +
    ((A + 1) * (glueStepBound cH MC n n' A H d m h mP βP PB + 2) + 47 +
      ((A + 1) * glueStepAllocBound cH MC n n' A H d m h mP βP PB + 10)) + 20

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- **One pair of the table at the uniform bounds** (`MTabW.pairT`), at word size `w ≥ 2`, under
`GlueHts` for the gluing of the pieces of `M_{z,z'}` and the point filter hypothesis. -/
theorem pairT_le (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {X : List (Vec n)}
    {X' : List (Vec n')} {rho2 rho2' : ℚ} {ans : Step5CoAnswers n n'} {β : ℕ} {z : Vec n}
    {z' : Vec n'} {A H NA dB mS d m h mP βP PB dL mL hL : ℕ} (hXA : X.length ≤ A)
    (hX'A : X'.length ≤ A) (hβ : β ≤ 2 * H) (hG : ∀ i j, ht (G i j) ≤ H)
    (hG' : ∀ i j, ht (G' i j) ≤ H) (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H)
    (hX' : ∀ x ∈ X', ∀ k, ht (x k) ≤ H) (hz : ∀ k, ht (z k) ≤ H) (hz' : ∀ k, ht (z' k) ≤ H)
    (hdB : centDig n n' A H ≤ dB) (hNA : ans.length ≤ NA)
    (hkeys : ∀ e ∈ ans, e.1.1.length ≤ A ∧ e.1.2.length ≤ A ∧
      Step5TuplesW.LookupW.vdig w e.1.1 ≤ dB ∧ Step5TuplesW.LookupW.vdig w e.1.2 ≤ dB)
    (hans : ∀ e ∈ ans, ∀ C, e.2 = some C → C.d ≤ n ∧ C.gens.length ≤ mS)
    (hgl : GlueHts PF MO O G G'
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G X rho2 z).length + 1) =>
        Step5TuplesW.MTabW.pcP G X rho2 (Step5TuplesW.MTabW.lvF G X rho2 z) z i)
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G X rho2 z).length + 1) =>
        Step5TuplesW.MTabW.pcP2 G' X' rho2' (Step5TuplesW.MTabW.lvF G X rho2 z) z' i)
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G X rho2 z).length + 1) =>
        Step5TuplesW.MTabW.pcC (step5CoSolver ans) G G' X X' rho2 rho2'
          (Step5TuplesW.MTabW.lvF G X rho2 z) z z' i) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    Step5TuplesW.MTabW.pairT K w G G' X X' rho2 rho2' ans β z z' ≤
      pairBound K.CH.c K.MC n n' A H NA dB mS d m h mP βP PB := by
  have hLV : (Step5TuplesW.MTabW.lvF G X rho2 z).length ≤ A :=
    (Step5TriplesW.length_levelValuesF_le X rho2 _ z).trans hXA
  have hlev : ∀ a, Step5TuplesW.MTabW.levT w G G' X X' rho2 rho2' ans β z z' a ≤
      levBound n n' A H NA dB mS := fun a =>
    levT_le w G G' hXA hX'A hβ hNA
      ((step5_centered_levelF hw hXA hG hX ((le_max_left _ _).trans hdB)).2)
      ((step5_centered_levelF hw hX'A hG' hX' ((le_max_right _ _).trans hdB)).2) hkeys hans
  have hmax : Step5TuplesW.MTabW.levMax w G G' X X' rho2 rho2' ans β z z'
      (Step5TuplesW.MTabW.lvF G X rho2 z) ≤ levBound n n' A H NA dB mS := by
    unfold Step5TuplesW.MTabW.levMax
    exact step5_foldr_max_le fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact hlev a
  have hpc := pairCosetTime_le (w := w) hw (z := z) (z' := z') hβ hG hG' hz hz'
  have h₁ : (Step5TuplesW.MTabW.lvF G X rho2 z).length *
      (Step5TuplesW.MTabW.levMax w G G' X X' rho2 rho2' ans β z z'
        (Step5TuplesW.MTabW.lvF G X rho2 z) + 2) ≤ A * (levBound n n' A H NA dB mS + 2) := by
    gcongr
  have h₂ : (Step5TuplesW.MTabW.lvF G X rho2 z).length *
      Step5TuplesW.MTabW.levMax w G G' X X' rho2 rho2' ans β z z'
        (Step5TuplesW.MTabW.lvF G X rho2 z) ≤ A * levBound n n' A H NA dB mS := by
    gcongr
  have hLV1 : (Step5TuplesW.MTabW.lvF G X rho2 z).length + 1 ≤ A + 1 := by omega
  have h₃ := DichotomyW.ChainToArray.time_mono hLV1
  have f₁ := Step5TriplesW.frontTime_mono (le_refl n) (le_refl n') hXA hX'A hβ
  have f₂ := Step5TriplesW.frontAlloc_mono (le_refl n) (le_refl n') hXA hX'A hβ
  have hg := glueFoldN_le K w (N := A + 1) hLV1 le_rfl
    (fun i => (pcP_facts hXA hz hX (i : ℕ)).1) (fun i => (pcP2_facts hX'A hz' hX' (i : ℕ)).1)
    (fun i => (pcP_facts hXA hz hX (i : ℕ)).2) (fun i => (pcP2_facts hX'A hz' hX' (i : ℕ)).2)
    hG hG' hgl hPF
  unfold Step5TuplesW.MTabW.pairT Step5TuplesW.MTabW.midT Step5TuplesW.MTabW.midA
    Step5TuplesW.MTabW.piecesT Step5TuplesW.MTabW.piecesA Step5TuplesW.MTabW.glueT
    Step5TuplesW.MTabW.glueA pairBound piecesBound piecesABound
  omega

/-- **The bound of the table routine** (`MTabW.time`): at most `A · A` pairs at the pair bound,
and the table array. -/
def mtabBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A H NA dB mS d m h mP βP PB : ℕ) : ℕ :=
  A * (A * (pairBound cH MC n n' A H NA dB mS d m h mP βP PB + 2) + 9) +
    DichotomyW.ChainToArray.time (A * A) +
    A * (A * pairBound cH MC n n' A H NA dB mS d m h mP βP PB) + A * A + 80

/-- **The table routine at the uniform bounds** (`MTabW.time`), at word size `w ≥ 2`, for a frame
meeting `FrameFacts`, stored answers with uniform bounds, `GlueHts` for the gluings of the pieces
of every `M_{z,z'}` and the point filter hypothesis. -/
theorem mtabTime_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {w : ℕ} (hw : 2 ≤ w) {fr : Step5CoFrame n n'}
    {ans : Step5CoAnswers n n'} {A H T NA mS d m h mP βP PB dL mL hL : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (hNA : ans.length ≤ NA)
    (hkeys : ∀ e ∈ ans, e.1.1.length ≤ A ∧ e.1.2.length ≤ A ∧
      Step5TuplesW.LookupW.vdig w e.1.1 ≤ centDig n n' A H ∧
      Step5TuplesW.LookupW.vdig w e.1.2 ≤ centDig n n' A H)
    (hans : ∀ e ∈ ans, ∀ C, e.2 = some C → C.d ≤ n ∧ C.gens.length ≤ mS)
    (hgl : ∀ z ∈ fr.zs, ∀ z' ∈ Step5TuplesW.tgtF G' fr, GlueHts PF MO O G G'
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z).length + 1) =>
        Step5TuplesW.MTabW.pcP G fr.X fr.rho2 (Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z) z i)
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z).length + 1) =>
        Step5TuplesW.MTabW.pcP2 G' fr.X' fr.rho2' (Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z) z' i)
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z).length + 1) =>
        Step5TuplesW.MTabW.pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2'
          (Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z) z z' i) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    Step5TuplesW.MTabW.time K G G' w fr ans ≤
      mtabBound K.CH.c K.MC n n' A H NA (centDig n n' A H) mS d m h mP βP PB := by
  have hβ : Step5TriplesW.frβ G G' fr ≤ 2 * H := Nat.mul_le_mul_left 2 hf.dataHt_le
  have hP : Step5TuplesW.MTabW.pairMax K w G G' fr ans ≤
      pairBound K.CH.c K.MC n n' A H NA (centDig n n' A H) mS d m h mP βP PB := by
    unfold Step5TuplesW.MTabW.pairMax
    refine step5_foldr_max_le fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    simp only [Step5TuplesW.mtKeys, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨z, hz, z', hz', rfl⟩ := hp
    exact pairT_le K hw G G' hf.len_X hf.len_X' hβ hf.htG hf.htG' hf.htX hf.htX'
      (hf.htX z (hf.zs_sub z hz)) (hf.htX' z' (FrameFacts.mem_tgtF hz')) le_rfl hNA hkeys hans
      (hgl z hz z' hz') hPF
  have hz := hf.len_zs
  have hZ : (Step5TriplesW.tgtF G' fr).length ≤ A := hf.len_tgtF
  have h₁ : fr.zs.length * ((Step5TriplesW.tgtF G' fr).length *
      (Step5TuplesW.MTabW.pairMax K w G G' fr ans + 2) + 9) ≤
      A * (A * (pairBound K.CH.c K.MC n n' A H NA (centDig n n' A H) mS d m h mP βP PB + 2) +
        9) := by
    gcongr
  have h₂ : fr.zs.length * ((Step5TriplesW.tgtF G' fr).length *
      Step5TuplesW.MTabW.pairMax K w G G' fr ans) ≤
      A * (A * pairBound K.CH.c K.MC n n' A H NA (centDig n n' A H) mS d m h mP βP PB) := by
    gcongr
  have h₃ : fr.zs.length * (Step5TriplesW.tgtF G' fr).length ≤ A * A := Nat.mul_le_mul hz hZ
  have h₄ := DichotomyW.ChainToArray.time_mono h₃
  unfold Step5TuplesW.MTabW.time mtabBound
  omega


/-! ### Level F: the stored answers of an executed Step 5 call -/

/-- `flatMap` from a bound on every block. -/
theorem step5_length_flatMap_le {α β : Type*} {l : List α} {g : α → List β} {B : ℕ}
    (h : ∀ a ∈ l, (g a).length ≤ B) : (l.flatMap g).length ≤ l.length * B := by
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul (l.map fun a => (g a).length) B (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  rw [List.length_map, smul_eq_mul] at this
  exact this

/-- **The number of level comparisons** of a frame: at most `|zs| · |Z'| · |X|`. -/
theorem length_step5CoTriples_le (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') :
    (step5CoTriples G G' fr).length ≤
      fr.zs.length * ((Step5TuplesW.tgtF G' fr).length * fr.X.length) := by
  unfold step5CoTriples step5LevelTriplesF
  refine (step5_length_flatMap_le fun i _ => ?_).trans (by rw [List.length_range])
  refine step5_length_flatMap_le fun z' _ => ?_
  split_ifs
  · exact (List.length_filterMap_le _ _).trans (Step5TriplesW.length_levelValuesF_le _ _ _ _)
  · simp

/-- **The number of stored answers** of a frame: at most `|zs| · |Z'| · |X|`. -/
theorem length_step5Answers_le (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (f : Req n n' → Ans n n') :
    (step5Answers G G' fr f).length ≤
      fr.zs.length * ((Step5TuplesW.tgtF G' fr).length * fr.X.length) := by
  unfold step5Answers
  rw [List.length_reverse, List.length_map]
  exact length_step5CoTriples_le G G' fr

/-- The stored answers are the entries of the level comparisons. -/
theorem mem_step5Answers {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {f : Req n n' → Ans n n'}
    {e : (List (Vec n) × List (Vec n')) × Ans n n'} (he : e ∈ step5Answers G G' fr f) :
    ∃ q ∈ step5CoTriples G G' fr,
      e = step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q)) := by
  unfold step5Answers at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
  exact ⟨q, hq, rfl⟩

section Calls

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **Every level comparison issues its shell request**: run from the stored answers `ans` on the
comparisons `rest` with at least `|rest|` requests answered, the shell request of every `q ∈ rest`
is the request of a suspension. -/
theorem step5_shellReq_mem_suspensions_levels (f : Req n n' → Ans n n')
    (fr : Step5CoFrame n n') :
    ∀ (rest : List (ℕ × Vec n' × ℚ)) (ans : Step5CoAnswers n n') (k : ℕ) (q : ℕ × Vec n' × ℚ),
      q ∈ rest → ∃ s, (step5CoShellReq G G' fr q, s) ∈
        Yield.suspensions (step5CoResume PF MO HO G G') f (rest.length + k)
          (step5CoLevels PF MO HO G G' fr ans rest)
  | [], _, _, _, hq => absurd hq List.not_mem_nil
  | q₀ :: rest, ans, k, q, hq => by
    rw [List.length_cons, show rest.length + 1 + k = (rest.length + k) + 1 by omega,
      step5CoLevels_cons, Yield.suspensions_succ_call, step5CoResume_level]
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨s, hs⟩ := step5_shellReq_mem_suspensions_levels f fr rest _ k q hq
      exact ⟨s, List.mem_cons_of_mem _ hs⟩

variable {PF MO HO G G'} {BS : BalancedSplit} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle}

/-- **The level comparisons of an executed Step 5 call are executed calls**: for an executed shell
call with fuel `k' + 1` in the branch `stars`, the shell request of every level comparison of its
frame is an executed call with fuel `k'`. -/
theorem step5_lipExecCall_level {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ} (hc : LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ'))
    (hbr : branchF SO HO D G G' X X' ρ ρ' = .stars) {q : ℕ × Vec n' × ℚ}
    (hq : q ∈ step5CoTriples G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))) :
    LipExecCall PF BS MO HO VO GO SO G G' k'
      (step5CoShellReq G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) q) := by
  refine Machine.ExecCall.child hc ((Machine.mem_execCalls_iff _ _ _ _ _ _).2 ?_)
  rw [execSuspensions_lipMachine_shell]
  obtain ⟨s, hs⟩ := step5_shellReq_mem_suspensions_levels PF MO HO G G'
    (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
    (step5CoFrameOf G (D, X, X', ρ, ρ')) _ []
    (step5CoCandidates G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length q hq
  refine ⟨Sum.inr (Sum.inr (Sum.inr s)), List.mem_map.2 ⟨(_, Sum.inr (Sum.inr s)), ?_, rfl⟩⟩
  have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
      ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inr s))
        ((step5Co PF MO HO G G').start (D, X, X', ρ, ρ')) := by
    simp only [shellCoStart, hbr]
  have eb : shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ' =
      step5CoFuel G G' (D, X, X', ρ, ρ') := by
    simp only [shellCoBoundAt, hbr]
  change (_, Sum.inr (Sum.inr s)) ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G'))
    (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ')
  rw [e, eb, Machine.suspensions_mapYield (resume := (step5Co PF MO HO G G').resume)
    (g := fun s => Sum.inr (Sum.inr s)) (fun _ _ => rfl)]
  refine List.mem_map.2 ⟨(_, s), ?_, rfl⟩
  rw [step5CoFuel_eq]
  exact hs

end Calls

variable {BS : BalancedSplit} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The stored answers of an executed Step 5 call are answers of executed shell calls**: for a
pruned point filter and positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, each
nonempty stored answer has rank at most `n` and at most `4^{n+1} + 2 n²` generators
(`Cost/AnswerHeights.lean`). -/
theorem step5Answers_bd (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) :
    ∀ e ∈ step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')),
      ∀ C, e.2 = some C → C.d ≤ n ∧ C.gens.length ≤ 4 ^ (n + 1) + 2 * (n * n) := by
  intro e he C hC
  obtain ⟨q, hq, rfl⟩ := mem_step5Answers he
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hb := cosetBd_of_lipAnswerBounds (lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO
    O.toHNFOracle hPFp hG hG' h2 hGH hGH' (step5_lipExecCall_level hc hbr hq) hC)
    (hf.one_le.trans hf.le_left)
  exact ⟨hb.d_le, hb.gens_le⟩

/-- **The keys of the stored answers** of a frame meeting `FrameFacts` (centered levels of `X` and
`X'`): at most `A` vectors, at most `centDig n n' A H` digits per entry at word size `w ≥ 2`. -/
theorem step5Answers_keys {w : ℕ} (hw : 2 ≤ w) {HO : HermiteOracle} {fr : Step5CoFrame n n'}
    {A H T : ℕ} (hf : FrameFacts HO G G' A H T fr) (f : Req n n' → Ans n n') :
    ∀ e ∈ step5Answers G G' fr f, e.1.1.length ≤ A ∧ e.1.2.length ≤ A ∧
      Step5TuplesW.LookupW.vdig w e.1.1 ≤ centDig n n' A H ∧
      Step5TuplesW.LookupW.vdig w e.1.2 ≤ centDig n n' A H := by
  intro e he
  obtain ⟨q, -, rfl⟩ := mem_step5Answers he
  have h₁ := step5_centered_levelF hw (X := fr.X) (rho2 := fr.rho2) (a := q.2.2)
    (z := fr.zs.getD q.1 0) (D := centDig n n' A H) hf.len_X hf.htG hf.htX (le_max_left _ _)
  have h₂ := step5_centered_levelF hw (X := fr.X') (rho2 := fr.rho2') (a := q.2.2) (z := q.2.1)
    (D := centDig n n' A H) hf.len_X' hf.htG' hf.htX' (le_max_right _ _)
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

/-! ### The table routine of the final code -/

/-- **Lemma 20 for the cosets of the table of Step 5 (hypothesis)**: in every executed Step 5 call
of `lipF`, the gluing of the pieces of every coset `M_{z,z'}` (`z` a pivot, `z'` an eligible target
pivot; the pivot line and the comparisons `R_D` with the stored answers, Eq. (16)) meets
`GlueHts … d m h mP βP`. -/
def Step5TableHts (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (O : SquareHNFOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (d m h mP βP : ℕ) : Prop :=
  ∀ (k' D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
    LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') →
    branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
    ∀ z ∈ (step5CoFrameOf G (D, X, X', ρ, ρ')).zs,
    ∀ z' ∈ Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ')),
      GlueHts PF MO O G G'
        (fun i : Fin ((Step5TuplesW.MTabW.lvF G X ρ z).length + 1) =>
          Step5TuplesW.MTabW.pcP G X ρ (Step5TuplesW.MTabW.lvF G X ρ z) z i)
        (fun i : Fin ((Step5TuplesW.MTabW.lvF G X ρ z).length + 1) =>
          Step5TuplesW.MTabW.pcP2 G' X' ρ' (Step5TuplesW.MTabW.lvF G X ρ z) z' i)
        (fun i : Fin ((Step5TuplesW.MTabW.lvF G X ρ z).length + 1) =>
          Step5TuplesW.MTabW.pcC (step5CoSolver (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
            (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
              (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))))
            G G' X X' ρ ρ' (Step5TuplesW.MTabW.lvF G X ρ z) z z' i) d m h mP βP

/-- **The hypothesis `MTabTimeLe` for the implemented table routine `mtabSpec K G G'`**, with the
explicit bound `mtabBound` at `A = blockA n`, `H = shellHt c n n' b₀`, at most `A³` stored answers,
`dB = centDig n n' A H` and stored answers with at most `4^{n+1} + 2 n²` generators: for a pruned
point filter, positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, word size
`w ≥ 2`, the point filter hypothesis and the Level-F hypothesis `Step5TableHts`. -/
theorem mtabTimeLe_mtabSpec (K : GlueW.GlueCodes PF MO O) (hPFp : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {w : ℕ} (hw : 2 ≤ w) {d m h mP βP PB dL mL hL : ℕ}
    (hPF : Step5PointFilterTimeLe K.P w G G' (blockA n) (shellHt SO.c n n' b₀) d m h dL mL hL PB)
    (hT : Step5TableHts PF BS MO O VO GO SO G G' d m h mP βP) :
    MTabTimeLe (Step5TuplesW.mtabSpec K G G') BS VO GO SO w
      (mtabBound K.CH.c K.MC n n' (blockA n) (shellHt SO.c n n' b₀)
        (blockA n * (blockA n * blockA n)) (centDig n n' (blockA n) (shellHt SO.c n n' b₀))
        (4 ^ (n + 1) + 2 * (n * n)) d m h mP βP PB) := by
  intro k' D X ρ X' ρ' hc hbr
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hp := step5PivotFacts_of_lipExecCall hG hG' hc hbr
  have hff := frameFacts_of_facts h2 hf hp
  have hNA : (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))).length ≤
      blockA n * (blockA n * blockA n) :=
    (length_step5Answers_le G G' _ _).trans
      (Nat.mul_le_mul hff.len_zs (Nat.mul_le_mul hff.len_tgtF hff.len_X))
  exact mtabTime_le K G G' hw hff hNA (step5Answers_keys hw hff _)
    (step5Answers_bd hPFp hG hG' h2 hGH hGH' hc hbr) (hT k' D X ρ X' ρ' hc hbr) hPF

/-- **`SubTimeLe` for the codes of the final theorem with the implemented table routine**
(`StepCodes.ofStep4`, Step 5 code `step5CodeFull h.glueCodes a.G a.G'`): `subTimeLe_ofStep4` with
the table hypothesis discharged by `mtabTimeLe_mtabSpec` (word size `w ≥ 2`), under the point
filter hypothesis for `h.P` and the Level-F hypotheses `Step5CosetHts` (the tuple phase) and
`Step5TableHts` (the table). -/
theorem subTimeLe_ofStep4_full (h : CitedResults) (D4 : TopLevelW.CodeData)
    (step4 : ∀ a : Instance, Step4Code h a)
    (step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4) (a : Instance)
    (hG : a.G.PosDef) (hG' : a.G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (a.G i j) ≤ b₀) (hGH' : ∀ i j, ht (a.G' i j) ≤ b₀) {w : ℕ} (hw : 2 ≤ w)
    {B4 d m hh mP βP FH PB : ℕ}
    (start4 : ∀ (D : ℕ) (X : List (Vec a.n)) (ρ : ℚ) (X' : List (Vec a.n')) (ρ' : ℚ)
      (W : List (Vec a.n)) (W' : List (Vec a.n')),
      LipExecStart h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G'
        (.shell D X ρ X' ρ') →
      branchF h.SO (LatticeCoW.hermiteOf h.O) D a.G a.G' X X' ρ ρ' = .cut4 W W' →
      (step4 a).T4.startTime w (D, X, X', W, W') ≤ B4)
    (resume4 : ∀ (r'' : Req a.n a.n')
      (s : (step4Co h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G').σ) (ans : Ans a.n a.n'),
      LipExecResume h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' r''
        (Sum.inr (Sum.inr (Sum.inl s))) ans →
      (step4 a).T4.resumeTime w s ans ≤ B4)
    (hPF : Step5PointFilterTimeLe h.P w a.G a.G' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀) d m hh
      a.n (4 ^ (a.n + 1) + 2 * (a.n * a.n)) (answerHt h.SO.c a.n a.n' b₀) PB)
    (hC : Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH)
    (hT : Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP) :
    SubTimeLe ((StepCodes.ofStep4 h D4 step4 step4_codeData).subCodes a) h.VO h.GO w B4
      (step5Bound h.CH.c h.MC a.n a.n' (blockA a.n) (2 ^ (32 * a.n)) (shellHt h.SO.c a.n a.n' b₀)
        d m hh a.n (4 ^ (a.n + 1) + 2 * (a.n * a.n)) FH mP βP PB
        (mtabBound h.CH.c h.MC a.n a.n' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀)
          (blockA a.n * (blockA a.n * blockA a.n))
          (centDig a.n a.n' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀))
          (4 ^ (a.n + 1) + 2 * (a.n * a.n)) d m hh mP βP PB)) :=
  subTimeLe_ofStep4 h D4 step4 step4_codeData a hG hG' h2 hGH hGH' w start4 resume4 hPF
    (mtabTimeLe_mtabSpec h.glueCodes h.PF_pruned hG hG' h2 hGH hGH' hw hPF hT) hC

end SingleExponentialLIP.WordRAM.Step5Bounds
