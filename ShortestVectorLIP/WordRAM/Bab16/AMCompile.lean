import ShortestVectorLIP.WordRAM.Bab16.AM

/-!
# [Bab16], route A: compiling the cost language to the abstract machine

The compiler of stage 1 (`docs/notes/Bab16-routeA-probe.md`, §6.1): programs of the cost language
over the empty signature (`GraphIso.Cost.Prog Signature.empty`), instantiated with de Bruijn
levels (`Lv t = ℕ`), are flattened into the instruction table of the abstract machine of
`ShortestVectorLIP/WordRAM/Bab16/AM.lean`. No numbered lemma of the paper corresponds to this
file; it serves the removal of the cited algorithm [Bab16].

* **Levels and indices.** In a frame of depth `d` the level `k < d` is the environment entry
  `ix d k = d - 1 - k` from the top, as in upstream's TM compiler (`GraphIso/TM/Compile.lean`).
* **`emit L d p κ`** is the code of `p` at depth `d`, placed at the labels `L, L + 1, …`; when it
  finishes, the value of `p` is in the accumulator, the environment is as at the start, and
  control is at the continuation label `κ`. Its length is `csize d p` (`length_emit`).
  - `ret x` is a `mov`; `prim p xs` a `prim` on the indices of `xs`;
  - `bind p k` runs `p`, pushes its value (level `d`), runs `k d` and pops;
  - `ite`, `caseOption`, `caseList` branch, binding the fields of `some` and `cons` as new
    levels, which are popped at the end;
  - `foldList xs i f` keeps the remaining list at level `d`; each iteration binds the
    accumulator and the element at levels `d + 1` and `d + 2` (`foldStep`, then `pop 2`);
  - `loop x f` pushes the state (level `d`) before each run of the body and decides at
    `loopEnd`;
  - `recur x` is a `call` of the procedure body, which is placed at label `0`.
* **`amCode P E`**, the compiled program of a procedure `P` with an entry `E`: the body at label
  `0`, a `ret`, the entry at `entryLabel P` and a final `halt` at `haltLabel P E`. It is one
  fixed term for given `P` and `E`; it is never evaluated in proofs, which only use the generic
  placement lemmas below.
* **`Placed tbl L code`**: the table `tbl` holds `code` at the labels from `L` on. It splits
  along `++` and `::` (`placed_append`, `placed_cons`).
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open GraphIso.Cost

/-- Variables as de Bruijn levels. -/
abbrev Lv : Ty → Type := fun _ => ℕ

/-- The environment index of the level `k` in a frame of depth `d`. -/
def ix (d k : ℕ) : ℕ := d - 1 - k

/-- The environment indices of a list of arguments at levels. -/
def argIdx (d : ℕ) : {ts : List Ty} → Args Lv ts → List ℕ
  | _, .nil => []
  | _, .cons x xs => ix d x :: argIdx d xs

/-- The number of instructions of the code of a program. -/
def csize {rec : Ty × Ty} : ℕ → {t : Ty} → Prog Signature.empty rec Lv t → ℕ
  | _, _, .ret _ => 1
  | d, _, .bind p k => csize d p + csize (d + 1) (k d) + 2
  | _, _, .prim _ _ => 1
  | d, _, .ite _ p q => csize d p + csize d q + 1
  | d, _, .caseOption _ p q => csize d p + csize (d + 1) (q d) + 2
  | d, _, .caseList _ p q => csize d p + csize (d + 2) (q d (d + 1)) + 2
  | d, _, .foldList _ _ f => csize (d + 3) (f (d + 1) (d + 2)) + 5
  | d, _, .loop _ f => csize (d + 1) (f d) + 3
  | _, _, .recur _ => 1
  | _, _, .call op _ => Empty.elim op

/-- **The compiler**: the code of `p` in a frame of depth `d`, placed from label `L`, continuing
at label `κ`. The procedure body is expected at label `0`. -/
def emit {rec : Ty × Ty} : ℕ → ℕ → {t : Ty} → Prog Signature.empty rec Lv t → ℕ → List Instr
  | _, d, _, .ret x, κ => [.mov (ix d x) κ]
  | L, d, _, .bind p k, κ =>
    emit L d p (L + csize d p) ++
      (.push (L + csize d p + 1) ::
        (emit (L + csize d p + 1) (d + 1) (k d) (L + csize d p + 1 + csize (d + 1) (k d)) ++
          [.pop 1 κ]))
  | _, d, _, .prim p xs, κ => [.prim p (argIdx d xs) κ]
  | L, d, _, .ite x p q, κ =>
    .ite (ix d x) (L + 1) (L + 1 + csize d p) ::
      (emit (L + 1) d p κ ++ emit (L + 1 + csize d p) d q κ)
  | L, d, _, .caseOption x p q, κ =>
    .caseOpt (ix d x) (L + 1) (L + 1 + csize d p) ::
      (emit (L + 1) d p κ ++
        (emit (L + 1 + csize d p) (d + 1) (q d) (L + 1 + csize d p + csize (d + 1) (q d)) ++
          [.pop 1 κ]))
  | L, d, _, .caseList x p q, κ =>
    .caseList (ix d x) (L + 1) (L + 1 + csize d p) ::
      (emit (L + 1) d p κ ++
        (emit (L + 1 + csize d p) (d + 2) (q d (d + 1))
            (L + 1 + csize d p + csize (d + 2) (q d (d + 1))) ++
          [.pop 2 κ]))
  | L, d, _, .foldList xs i f, κ =>
    .mov (ix d xs) (L + 1) :: .push (L + 2) :: .mov (ix (d + 1) i) (L + 3) ::
      .foldStep (L + 4) κ ::
        (emit (L + 4) (d + 3) (f (d + 1) (d + 2)) (L + 4 + csize (d + 3) (f (d + 1) (d + 2))) ++
          [.pop 2 (L + 3)])
  | L, d, _, .loop x f, κ =>
    .mov (ix d x) (L + 1) :: .push (L + 2) ::
      (emit (L + 2) (d + 1) (f d) (L + 2 + csize (d + 1) (f d)) ++ [.loopEnd (L + 1) κ])
  | _, d, _, .recur x, κ => [.call (ix d x) 0 κ]
  | _, _, _, .call op _, _ => Empty.elim op

/-- The code of a program has `csize` instructions. -/
theorem length_emit {rec : Ty × Ty} {t : Ty} (p : Prog Signature.empty rec Lv t) :
    ∀ (L d κ : ℕ), (emit L d p κ).length = csize d p := by
  induction p with
  | ret x => intro L d κ; rfl
  | bind p k ihp ihk =>
    intro L d κ
    simp only [emit, csize, List.length_append, List.length_cons, ihp, ihk, List.length_nil]
    omega
  | prim p xs => intro L d κ; rfl
  | ite x p q ihp ihq =>
    intro L d κ
    simp only [emit, csize, List.length_cons, List.length_append, ihp, ihq]
  | caseOption x p q ihp ihq =>
    intro L d κ
    simp only [emit, csize, List.length_cons, List.length_append, ihp, ihq, List.length_nil]
    omega
  | caseList x p q ihp ihq =>
    intro L d κ
    simp only [emit, csize, List.length_cons, List.length_append, ihp, ihq, List.length_nil]
    omega
  | foldList xs i f ih =>
    intro L d κ
    simp only [emit, csize, List.length_cons, List.length_append, ih, List.length_nil]
  | loop x f ih =>
    intro L d κ
    simp only [emit, csize, List.length_cons, List.length_append, ih, List.length_nil]
  | recur x => intro L d κ; rfl
  | call op x => exact Empty.elim op

/-! ### Placement -/

/-- The table `tbl` holds `code` at the labels `L, L + 1, …`. -/
def Placed (tbl : ℕ → Instr) (L : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), tbl (L + i) = code[i]

section Placed

variable {tbl : ℕ → Instr} {L : ℕ}

theorem placed_append {c₁ c₂ : List Instr} :
    Placed tbl L (c₁ ++ c₂) ↔ Placed tbl L c₁ ∧ Placed tbl (L + c₁.length) c₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp; omega), List.getElem_append_left hi]
    · rw [Nat.add_assoc, h (c₁.length + i) (by simp; omega),
        List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hi' : i < c₁.length
    · rw [h₁ i hi', List.getElem_append_left hi']
    · have := h₂ (i - c₁.length) (by simp at hi; omega)
      rw [show L + c₁.length + (i - c₁.length) = L + i by omega] at this
      rw [this, List.getElem_append_right (by omega)]

theorem placed_cons {x : Instr} {c : List Instr} :
    Placed tbl L (x :: c) ↔ tbl L = x ∧ Placed tbl (L + 1) c := by
  constructor
  · intro h
    refine ⟨by have h0 := h 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h0; exact h0,
      fun i hi => ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 i, h (i + 1) (by simp; omega)]
    simp
  · rintro ⟨h₁, h₂⟩ i hi
    cases i with
    | zero => simpa using h₁
    | succ i =>
      have := h₂ i (by simp at hi; omega)
      rw [Nat.add_assoc, Nat.add_comm 1 i] at this
      simpa [← Nat.add_assoc] using this

theorem placed_nil : Placed tbl L [] := fun _ h => absurd h (Nat.not_lt_zero _)

@[simp] theorem placed_nil_iff : Placed tbl L [] ↔ True := iff_true_intro placed_nil

theorem placed_singleton {x : Instr} : Placed tbl L [x] ↔ tbl L = x := by
  rw [placed_cons]
  exact ⟨fun h => h.1, fun h => ⟨h, placed_nil⟩⟩

end Placed

/-! ### The compiled program -/

section Program

variable {a b i t : Ty}

/-- The label of the `ret` instruction after the procedure body. -/
def retLabel (P : Proc Signature.empty a b) : ℕ := csize 1 (P Lv 0)

/-- The label of the entry. -/
def entryLabel (P : Proc Signature.empty a b) : ℕ := csize 1 (P Lv 0) + 1

/-- The label of the final `halt`. -/
def haltLabel (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) : ℕ :=
  csize 1 (P Lv 0) + 1 + csize 1 (E Lv 0)

/-- **The compiled program** of the procedure `P` with the entry `E`: the body at label `0`,
`ret`, the entry at `entryLabel P`, and `halt` at `haltLabel P E`. -/
def amCode (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) : List Instr :=
  emit 0 1 (P Lv 0) (retLabel P) ++
    (.ret :: (emit (entryLabel P) 1 (E Lv 0) (haltLabel P E) ++ [.halt]))

/-- The table of a program: its instruction at each label, `halt` past the end. -/
def amTable (code : List Instr) : ℕ → Instr := fun L => code.getD L .halt

/-- The step bound of the simulation: every loop body, fold body, the procedure body and the
entry are shorter than `amK P E`. -/
def amK (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) : ℕ :=
  csize 1 (P Lv 0) + csize 1 (E Lv 0) + 1

theorem placed_amTable (code : List Instr) : Placed (amTable code) 0 code := by
  intro i hi
  simp [amTable, List.getElem?_eq_getElem hi]

theorem length_amCode (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) :
    (amCode P E).length = haltLabel P E + 1 := by
  simp only [amCode, List.length_append, List.length_cons, length_emit, List.length_nil,
    haltLabel, retLabel, entryLabel]
  omega

/-- The parts of the compiled program in its table. -/
theorem placed_amCode (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) :
    Placed (amTable (amCode P E)) 0 (emit 0 1 (P Lv 0) (retLabel P)) ∧
      amTable (amCode P E) (retLabel P) = .ret ∧
      Placed (amTable (amCode P E)) (entryLabel P)
        (emit (entryLabel P) 1 (E Lv 0) (haltLabel P E)) ∧
      amTable (amCode P E) (haltLabel P E) = .halt := by
  have h := placed_amTable (amCode P E)
  generalize amTable (amCode P E) = tbl at h ⊢
  simp only [amCode, placed_append, placed_cons, length_emit] at h
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h
  refine ⟨h₁, by simpa [retLabel] using h₂, ?_, ?_⟩
  · simpa [entryLabel, retLabel] using h₃
  · simpa [haltLabel, entryLabel, retLabel, Nat.add_assoc] using h₄

end Program

end ShortestVectorLIP.WordRAM.Bab16
