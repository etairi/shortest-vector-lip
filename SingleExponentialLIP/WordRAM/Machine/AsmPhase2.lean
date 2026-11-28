import SingleExponentialLIP.WordRAM.Machine.AsmPhase

/-!
# Lemma 18 on the word RAM: the generic map

Continuation of `AsmPhase.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here.

**`MapW D cI cO`** applies an element routine with the code data `D` (contract `ElemCode`) to every
entry of a list `l` (`ArrAt RA cI`, pointer in `pa`) in the environment `e` (pointer in `pe`), and
writes `l.filterMap (F e)` as `ArrAt RB cO` (pointer in `res`); for `cO = 2` the second header cell
holds the value of the register `dimv` (so a list of vectors with `dimv` its dimension is a
`VecListAt`). The results are pushed on a chain (append-only) and laid out at the end by
`DichotomyW.ChainToArray`. `MapW.exec` is in the shape `CitedRun`, with the time
`|l| (Σ_{a ∈ l} time w e a + 50) + 40`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

namespace MapW

/-! ### Registers -/

/-- The bank of the element routine. -/
abbrev bk (D : ElemData) : Fin D.r → Fin (D.r + 34) := Fin.castLE (by omega)

/-- The bank of `DichotomyW.ChainToArray`. -/
def cb (D : ElemData) : Fin 10 → Fin (D.r + 34) := fun i => ⟨D.r + i.1, by omega⟩

/-- Input: the list (preserved). -/
abbrev pa {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 10, by omega⟩
/-- Input: the environment (preserved). -/
abbrev pe {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 11, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 12, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 13, by omega⟩
/-- The first free address. -/
abbrev frontier {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 14, by omega⟩
/-- Output: the address of the result. -/
abbrev res {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 15, by omega⟩
/-- Input: the value of the second header cell of the result (preserved). -/
abbrev dimv {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 16, by omega⟩
/-- The header size of the input. -/
abbrev oi {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 17, by omega⟩
/-- The header size of the output. -/
abbrev oo {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 18, by omega⟩
/-- Constant one. -/
abbrev one {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 19, by omega⟩
/-- The length of the list. -/
abbrev len {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 20, by omega⟩
/-- The loop index. -/
abbrev ii {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 21, by omega⟩
/-- The head of the chain of the results. -/
abbrev hd {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 22, by omega⟩
/-- The number of results. -/
abbrev cnt {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 23, by omega⟩
/-- Scratch. -/
abbrev t {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 24, by omega⟩
/-- Scratch. -/
abbrev s {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 25, by omega⟩
/-- Scratch. -/
abbrev u {D : ElemData} : Fin (D.r + 34) := ⟨D.r + 26, by omega⟩

/-- Bank register: the element. -/
abbrev ePin {D : ElemData} : Fin (D.r + 34) := bk D D.pin
/-- Bank register: the environment. -/
abbrev ePe {D : ElemData} : Fin (D.r + 34) := bk D D.pe
/-- Bank register: the radix. -/
abbrev eBeta {D : ElemData} : Fin (D.r + 34) := bk D D.beta
/-- Bank register: the half width. -/
abbrev eHalf {D : ElemData} : Fin (D.r + 34) := bk D D.half
/-- Bank register: the frontier. -/
abbrev eFrontier {D : ElemData} : Fin (D.r + 34) := bk D D.frontier
/-- Bank register: the result. -/
abbrev eRes {D : ElemData} : Fin (D.r + 34) := bk D D.res
/-- Bank register: the flag. -/
abbrev eOk {D : ElemData} : Fin (D.r + 34) := bk D D.ok
/-- Bank register `ChainToArray.hd`. -/
abbrev aHd {D : ElemData} : Fin (D.r + 34) := cb D DichotomyW.ChainToArray.hd
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt {D : ElemData} : Fin (D.r + 34) := cb D DichotomyW.ChainToArray.cnt
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier {D : ElemData} : Fin (D.r + 34) := cb D DichotomyW.ChainToArray.frontier
/-- Bank register `ChainToArray.res`. -/
abbrev aRes {D : ElemData} : Fin (D.r + 34) := cb D DichotomyW.ChainToArray.res

/-- The bank of the element routine is injective. -/
theorem bk_injective (D : ElemData) : (bk D).Injective := Fin.castLE_injective _

/-- The bank of `ChainToArray` is injective. -/
theorem cb_injective (D : ElemData) : (cb D).Injective := fun i j h => by
  have := congrArg Fin.val h
  simp only [cb] at this
  exact Fin.ext (by omega)

/-- The bank of the element routine avoids the registers from `D.r` on. -/
theorem bk_ne (D : ElemData) (i : Fin D.r) {q : Fin (D.r + 34)} (hq : D.r ≤ (q : ℕ)) :
    bk D i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `ChainToArray` avoids the registers from `D.r + 10` on. -/
theorem cb_ne (D : ElemData) (i : Fin 10) {q : Fin (D.r + 34)} (hq : D.r + 10 ≤ (q : ℕ)) :
    cb D i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [cb] at h₁
  have := i.2
  omega

/-! ### The program -/

/-- **One element**: its pointer `l[i]`, the element routine in its bank, and, if it returns a
result, the result pushed on the chain. -/
def body (D : ElemData) : Code .standard (D.r + 34) :=
  .seq (ram[ t ← pa + oi; t ← t + ii; t ← *t ]) <|
  .seq (.op (.copy ePin t)) <|
  .seq (.op (.copy ePe pe)) <|
  .seq (.op (.copy eBeta beta)) <|
  .seq (.op (.copy eHalf half)) <|
  .seq (.op (.copy eFrontier frontier)) <|
  .seq (D.code.rename (bk D)) <|
  .seq (.op (.copy frontier eFrontier)) <|
  .seq (.op (.copy t eOk)) <|
  .seq (.branch (.eq t one)
    (.seq (.op (.copy s eRes)) (ram[ t ← frontier; *t ← s; u ← t + one; *u ← hd; hd ← t;
      frontier ← u + one; cnt ← cnt + one ]))
    (ram[ t ← t ])) <|
  ram[ ii ← ii + one ]

/-- **The map**: the constants, the loop over the list, the header `[cnt, dimv]` of the result
at the frontier, and the array of the results from the chain (`ChainToArray`). -/
def program (D : ElemData) (cI cO : ℕ) : Code .standard (D.r + 34) :=
  .seq (ram[ one ← #1; oi ← #cI; oo ← #cO; len ← *pa; hd ← #0; cnt ← #0; ii ← #0 ]) <|
  .seq (.loop (.lt ii len) (body D)) <|
  .seq (ram[ res ← frontier; *res ← cnt; t ← res + one; *t ← dimv; frontier ← res + oo ]) <|
  .seq (.op (.copy aHd hd)) <|
  .seq (.op (.copy aCnt cnt)) <|
  .seq (.op (.copy aFrontier frontier)) <|
  .seq (DichotomyW.ChainToArray.program.rename (cb D)) <|
  .op (.copy frontier aFrontier)

variable {D : ElemData} {E α β : Type*} {RE : MemRep E} {RA : MemRep α} {RB : MemRep β}
  {F : E → α → Option β}

/-- The sum of the element times over the list. -/
def sumTime (C : ElemCode D RE RA RB F) (w : ℕ) (e : E) (l : List α) : ℕ :=
  (l.map (C.time w e)).sum

/-- **The instruction bound** of the map (also a bound on the cells it allocates). -/
def time (C : ElemCode D RE RA RB F) (w : ℕ) (e : E) (l : List α) : ℕ :=
  l.length * (sumTime C w e l + 50) + 40

/-- An element time is at most the sum. -/
theorem time_le_sumTime (C : ElemCode D RE RA RB F) (w : ℕ) (e : E) {l : List α} {i : ℕ}
    (hi : i < l.length) : C.time w e l[i] ≤ sumTime C w e l := by
  unfold sumTime
  exact List.le_sum_of_mem (List.mem_map.2 ⟨l[i], List.getElem_mem hi, rfl⟩)

/-- The results of the first `i + 1` entries. -/
theorem filterMap_take_succ {γ δ : Type*} (G : γ → Option δ) {l : List γ} {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).filterMap G = (l.take i).filterMap G ++ (G l[i]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filterMap_append]
  rcases h : G l[i] with _ | b <;> simp [h]

/-- **The invariant of the loop** after `i` entries, for the per-entry allowance `S`: the
registers, the frontier, the memory below `f`, and a chain of the results of the first `i`
entries. -/
def Inv (RB : MemRep β) (F : E → α → Option β) (w : ℕ) (x : Data (D.r + 34)) (cI cO : ℕ) (e : E)
    (l : List α) (f S : ℕ) (i : ℕ) (y : Data (D.r + 34)) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pe = x.regs pe ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs dimv = x.regs dimv ∧ y.regs oi = cI ∧ y.regs oo = cO ∧
    y.regs one = 1 ∧ y.regs len = l.length ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + i * S ∧ (∀ a < f, y.mem a = x.mem a) ∧
    y.regs cnt = ((l.take i).filterMap (F e)).length ∧
    ∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem (y.regs cnt) (y.regs hd) v (y.regs frontier) ∧
      ∀ (j : ℕ) (hj : j < ((l.take i).filterMap (F e)).length),
        RB.At w y.mem (v j) ((l.take i).filterMap (F e))[j] (y.regs frontier)

/-- The chain after an entry without a result. -/
theorem chain_skip {w : ℕ} {e : E} {l : List α} {i : ℕ} (hi : i < l.length)
    (hFe : F e l[i] = none) {m m' : ℕ → ℕ} {c h F₀ F' : ℕ} {v : ℕ → ℕ}
    (hcv : DichotomyW.ChainAt m c h v F₀)
    (hent : ∀ (j : ℕ) (hj : j < ((l.take i).filterMap (F e)).length),
      RB.At w m (v j) ((l.take i).filterMap (F e))[j] F₀)
    (hm : ∀ a < F₀, m' a = m a) (hF : F₀ ≤ F') :
    DichotomyW.ChainAt m' c h v F' ∧
      ∀ (j : ℕ) (hj : j < ((l.take (i + 1)).filterMap (F e)).length),
        RB.At w m' (v j) ((l.take (i + 1)).filterMap (F e))[j] F' := by
  have hL : (l.take (i + 1)).filterMap (F e) = (l.take i).filterMap (F e) := by
    rw [filterMap_take_succ (F e) hi, hFe, Option.toList_none, List.append_nil]
  refine ⟨(hcv.mono_mem hm).mono hF, fun j hj => ?_⟩
  have hj' : j < ((l.take i).filterMap (F e)).length := by rw [← hL]; exact hj
  have h₁ : ((l.take (i + 1)).filterMap (F e))[j] = ((l.take i).filterMap (F e))[j] := by
    simp only [hL]
  rw [h₁]
  exact RB.mono (RB.mono_mem (hent j hj') hm) hF

/-- The chain after an entry with the result `b`, pushed at `G`. -/
theorem chain_push {w : ℕ} {e : E} {l : List α} {i : ℕ} (hi : i < l.length) {b : β}
    (hFe : F e l[i] = some b) {m m₁ m' : ℕ → ℕ} {h F₀ G R : ℕ} {v : ℕ → ℕ}
    (hcv : DichotomyW.ChainAt m ((l.take i).filterMap (F e)).length h v F₀)
    (hent : ∀ (j : ℕ) (hj : j < ((l.take i).filterMap (F e)).length),
      RB.At w m (v j) ((l.take i).filterMap (F e))[j] F₀)
    (hm₁ : ∀ a < F₀, m₁ a = m a) (hFG : F₀ ≤ G) (hB : RB.At w m₁ R b G)
    (hm' : ∀ a < G, m' a = m₁ a) (h0 : m' G = R) (h1 : m' (G + 1) = h) :
    DichotomyW.ChainAt m' ((l.take (i + 1)).filterMap (F e)).length G
        (Function.update v ((l.take i).filterMap (F e)).length R) (G + 2) ∧
      ∀ (j : ℕ) (hj : j < ((l.take (i + 1)).filterMap (F e)).length),
        RB.At w m' (Function.update v ((l.take i).filterMap (F e)).length R j)
          ((l.take (i + 1)).filterMap (F e))[j] (G + 2) := by
  have hL : (l.take (i + 1)).filterMap (F e) = (l.take i).filterMap (F e) ++ [b] := by
    rw [filterMap_take_succ (F e) hi, hFe, Option.toList_some]
  have hmm : ∀ a < F₀, m' a = m a := fun a ha => by rw [hm' a (by omega), hm₁ a ha]
  refine ⟨?_, fun j hj => ?_⟩
  · have hlen : ((l.take (i + 1)).filterMap (F e)).length =
        ((l.take i).filterMap (F e)).length + 1 := by
      rw [hL, List.length_append, List.length_singleton]
    rw [hlen]
    exact DichotomyW.ChainAt.push hcv hFG hmm h0 h1 (by omega)
  · have hj' : j < ((l.take i).filterMap (F e)).length + 1 := by
      rw [hL, List.length_append, List.length_singleton] at hj; exact hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
    · rw [Function.update_of_ne (Nat.ne_of_lt hj'')]
      have h₁ : ((l.take (i + 1)).filterMap (F e))[j] = ((l.take i).filterMap (F e))[j] := by
        simp only [hL]
        exact List.getElem_append_left hj''
      rw [h₁]
      exact RB.mono (RB.mono_mem (hent j hj'') hmm) (by omega)
    · subst hj''
      rw [Function.update_self]
      have h₁ : ((l.take (i + 1)).filterMap (F e))[((l.take i).filterMap (F e)).length] = b := by
        simp only [hL]
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
      rw [h₁]
      exact RB.mono (RB.mono_mem hB hm') (by omega)

/-- An entry without a result keeps the invariant. -/
theorem inv_skip {w : ℕ} {x : Data (D.r + 34)} {cI cO : ℕ} {e : E} {l : List α} {f S : ℕ}
    {i : ℕ} (hi : i < l.length) (hFe : F e l[i] = none) {y y' : Data (D.r + 34)} {F₀ F₁ : ℕ}
    (hy : Inv RB F w x cI cO e l f S i y) (hF : y.regs frontier = F₀) (hFF : F₀ ≤ F₁)
    (hFS : F₁ ≤ F₀ + S)
    (r_pa : y'.regs pa = x.regs pa) (r_pe : y'.regs pe = x.regs pe)
    (r_beta : y'.regs beta = radix w) (r_half : y'.regs half = w / 2)
    (r_dimv : y'.regs dimv = x.regs dimv) (r_oi : y'.regs oi = cI) (r_oo : y'.regs oo = cO)
    (r_one : y'.regs one = 1) (r_len : y'.regs len = l.length)
    (hfr : y'.regs frontier = F₁) (hhd : y'.regs hd = y.regs hd)
    (hcnt : y'.regs cnt = y.regs cnt) (hmem : ∀ a < F₀, y'.mem a = y.mem a) :
    Inv RB F w x cI cO e l f S (i + 1) y' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hF₀, hFi, g_mem, g_cnt, v, hcv, hent⟩ := hy
  rw [hF] at hF₀ hFi hcv hent
  obtain ⟨hc', hent'⟩ := chain_skip hi hFe hcv hent hmem hFF
  refine ⟨r_pa, r_pe, r_beta, r_half, r_dimv, r_oi, r_oo, r_one, r_len, by omega,
    by rw [hfr, Nat.succ_mul]; omega, fun a ha => by rw [hmem a (by omega), g_mem a ha], ?_, v,
    ?_, ?_⟩
  · rw [hcnt, g_cnt, filterMap_take_succ (F e) hi, hFe, Option.toList_none, List.append_nil]
  · rw [hcnt, hhd, hfr]; exact hc'
  · intro j hj; rw [hfr]; exact hent' j hj

/-- An entry with the result `b` (at `R`, pushed at `F₁`) keeps the invariant. -/
theorem inv_push {w : ℕ} {x : Data (D.r + 34)} {cI cO : ℕ} {e : E} {l : List α} {f S : ℕ}
    {i : ℕ} (hi : i < l.length) {b : β} (hFe : F e l[i] = some b) {y y' : Data (D.r + 34)}
    {m₁ : ℕ → ℕ} {F₀ F₁ R : ℕ} (hy : Inv RB F w x cI cO e l f S i y)
    (hF : y.regs frontier = F₀) (hFF : F₀ ≤ F₁) (hFS : F₁ + 2 ≤ F₀ + S)
    (hm₁ : ∀ a < F₀, m₁ a = y.mem a) (hB : RB.At w m₁ R b F₁)
    (r_pa : y'.regs pa = x.regs pa) (r_pe : y'.regs pe = x.regs pe)
    (r_beta : y'.regs beta = radix w) (r_half : y'.regs half = w / 2)
    (r_dimv : y'.regs dimv = x.regs dimv) (r_oi : y'.regs oi = cI) (r_oo : y'.regs oo = cO)
    (r_one : y'.regs one = 1) (r_len : y'.regs len = l.length)
    (hfr : y'.regs frontier = F₁ + 2) (hhd : y'.regs hd = F₁)
    (hcnt : y'.regs cnt = y.regs cnt + 1) (c₀ : y'.mem F₁ = R) (c₁ : y'.mem (F₁ + 1) = y.regs hd)
    (hmem : ∀ a < F₁, y'.mem a = m₁ a) :
    Inv RB F w x cI cO e l f S (i + 1) y' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hF₀, hFi, g_mem, g_cnt, v, hcv, hent⟩ := hy
  rw [hF] at hF₀ hFi hcv hent
  rw [g_cnt] at hcv
  obtain ⟨hc', hent'⟩ := chain_push hi hFe hcv hent hm₁ hFF hB hmem c₀ c₁
  refine ⟨r_pa, r_pe, r_beta, r_half, r_dimv, r_oi, r_oo, r_one, r_len, by omega,
    by rw [hfr, Nat.succ_mul]; omega,
    fun a ha => by rw [hmem a (by omega), hm₁ a (by omega), g_mem a ha], ?_,
    Function.update v ((l.take i).filterMap (F e)).length R, ?_, ?_⟩
  · rw [hcnt, g_cnt, filterMap_take_succ (F e) hi, hFe, Option.toList_some, List.length_append,
      List.length_singleton]
  · have hlen : y'.regs cnt = ((l.take (i + 1)).filterMap (F e)).length := by
      rw [hcnt, g_cnt, filterMap_take_succ (F e) hi, hFe, Option.toList_some, List.length_append,
        List.length_singleton]
    rw [hlen, hhd, hfr]; exact hc'
  · intro j hj; rw [hfr]; exact hent' j hj

set_option maxHeartbeats 4000000 in
/-- **One element** of the map. -/
theorem body_exec (C : ElemCode D RE RA RB F) {w : ℕ} (hw : 2 ≤ w) (x : Data (D.r + 34))
    {cI cO : ℕ} {e : E} {l : List α} {f S : ℕ}
    (he : RE.At w x.mem (x.regs pe) e f) (hl : ArrAt RA cI w x.mem (x.regs pa) l f)
    (hS : sumTime C w e l + 30 ≤ S) (hfit : Fits w (f + l.length * S))
    (y : Data (D.r + 34)) (hy : Inv RB F w x cI cO e l f S (y.regs ii) y)
    (hlt : y.regs ii < l.length) :
    ∃ y', ExecWithin w (body D) y y' S ∧ Inv RB F w x cI cO e l f S (y.regs ii + 1) y' ∧
      y'.regs ii = y.regs ii + 1 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := C.roles_ne
  have hinj := bk_injective D
  have o₁ : ∀ i, bk D i ≠ pa := fun i => bk_ne D i (by simp)
  have o₂ : ∀ i, bk D i ≠ pe := fun i => bk_ne D i (by simp)
  have o₃ : ∀ i, bk D i ≠ beta := fun i => bk_ne D i (by simp)
  have o₄ : ∀ i, bk D i ≠ half := fun i => bk_ne D i (by simp)
  have o₅ : ∀ i, bk D i ≠ frontier := fun i => bk_ne D i (by simp)
  have o₆ : ∀ i, bk D i ≠ dimv := fun i => bk_ne D i (by simp)
  have o₇ : ∀ i, bk D i ≠ oi := fun i => bk_ne D i (by simp)
  have o₈ : ∀ i, bk D i ≠ oo := fun i => bk_ne D i (by simp)
  have o₉ : ∀ i, bk D i ≠ one := fun i => bk_ne D i (by simp)
  have o₁₀ : ∀ i, bk D i ≠ len := fun i => bk_ne D i (by simp)
  have o₁₁ : ∀ i, bk D i ≠ ii := fun i => bk_ne D i (by simp)
  have o₁₂ : ∀ i, bk D i ≠ hd := fun i => bk_ne D i (by simp)
  have o₁₃ : ∀ i, bk D i ≠ cnt := fun i => bk_ne D i (by simp)
  have o₁₄ : ∀ i, bk D i ≠ t := fun i => bk_ne D i (by simp)
  have o₁₅ : ∀ i, bk D i ≠ s := fun i => bk_ne D i (by simp)
  have o₁₆ : ∀ i, bk D i ≠ u := fun i => bk_ne D i (by simp)
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hInv := hy
  obtain ⟨g_pa, g_pe, g_beta, g_half, g_dimv, g_oi, g_oo, g_one, g_len, hF₀, hFi, g_mem, g_cnt,
    v, hcv, hent⟩ := hy
  obtain ⟨F₀, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hFi hcv hent
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  rw [hPA] at hl g_pa
  rw [hPE] at he g_pe
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hl
  have htle := time_le_sumTime C w e hlt
  have hiS : i * S + S ≤ l.length * S := by
    have := Nat.mul_le_mul_right S (show i + 1 ≤ l.length by omega)
    rw [Nat.succ_mul] at this; exact this
  have hyel : y.mem (PA + cI + i) = x.mem (PA + cI + i) := g_mem _ (by omega)
  have hel : RA.At w y.mem (x.mem (PA + cI + i)) l[i] F₀ :=
    RA.mono (RA.mono_mem (hl3 i hlt) g_mem) hF₀
  have hen : RE.At w y.mem PE e F₀ := RE.mono (RE.mono_mem he g_mem) hF₀
  have f1 : Fits w (PA + cI) := hfit.of_le (by omega)
  have f2 : Fits w (PA + cI + i) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pa, g_oi, hi, hyel, g_pe, g_beta, g_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs ePin = x.mem (PA + cI + i) := by subst hx₁; wram_simp
  have a₂ : x₁.regs ePe = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs eBeta = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs eHalf = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs eFrontier = F₀ := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (D.r + 34), D.r ≤ (q : ℕ) → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq hqt
    have m₁ := bk_ne D D.pin hq
    have m₂ := bk_ne D D.pe hq
    have m₃ := bk_ne D D.beta hq
    have m₄ := bk_ne D D.half hq
    have m₅ := bk_ne D D.frontier hq
    subst hx₁; wram_simp
  wram_call ((C.exec (x₁.comap (bk D)) (e := e) (a := l[i]) (f := F₀) hw a₃ a₄ a₅
    (by show RE.At w x₁.mem (x₁.regs ePe) e F₀; rw [a₂, em₁]; exact hen)
    (by show RA.At w x₁.mem (x₁.regs ePin) l[i] F₀; rw [a₁, em₁]; exact hel)
    (hfit.of_le (by omega))).rename (bk_injective D))
    with y₁ ⟨⟨hok₁, hres₁⟩, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs eFrontier = F := ⟨_, rfl⟩
  rw [hF₁r] at hF0₁ hF1₁ hres₁
  have k₁ : ∀ q : Fin (D.r + 34), D.r ≤ (q : ℕ) → q ≠ t → y₁.regs q = y.regs q :=
    fun q hq hqt => (hout₁ q fun j => bk_ne D j hq).trans (g₁ q hq hqt)
  have hm₁ : ∀ a < F₀, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp) (by simp), g_one]
  have y₁hd : y₁.regs hd = y.regs hd := k₁ hd (by simp) (by simp)
  have y₁cnt : y₁.regs cnt = y.regs cnt := k₁ cnt (by simp) (by simp)
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by simp) (by simp), hi]
  have y₁pa : y₁.regs pa = PA := by rw [k₁ pa (by simp) (by simp), g_pa]
  have y₁pe : y₁.regs pe = PE := by rw [k₁ pe (by simp) (by simp), g_pe]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp) (by simp), g_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp) (by simp), g_half]
  have y₁dimv : y₁.regs dimv = x.regs dimv := by rw [k₁ dimv (by simp) (by simp), g_dimv]
  have y₁oi : y₁.regs oi = cI := by rw [k₁ oi (by simp) (by simp), g_oi]
  have y₁oo : y₁.regs oo = cO := by rw [k₁ oo (by simp) (by simp), g_oo]
  have y₁len : y₁.regs len = l.length := by rw [k₁ len (by simp) (by simp), g_len]
  rcases hFe : F e l[i] with _ | b
  · -- no result
    have hok : y₁.regs eOk ≠ 1 := by rw [hok₁, hFe]; simp
    have fi : Fits w (i + 1) := hfit.of_le (by omega)
    wram_exec [hF₁r, hok, y₁one, y₁ii]
    refine ⟨inv_skip hlt hFe hInv hF hF0₁ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun a ha => ?_), by wram_simp⟩
    all_goals wram_simp [y₁pa, y₁pe, y₁beta, y₁half, y₁dimv, y₁oi, y₁oo, y₁one, y₁len, y₁hd,
      y₁cnt, hPA, hPE]
    exact hm₁ a ha
  · -- the result `b`
    have hok : y₁.regs eOk = 1 := by rw [hok₁, hFe]; simp
    have hB := hres₁ b hFe
    obtain ⟨R, hR⟩ : ∃ r, y₁.regs eRes = r := ⟨_, rfl⟩
    rw [hR] at hB
    have fz1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
    have fz2 : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
    have fi : Fits w (i + 1) := hfit.of_le (by omega)
    have fc : Fits w (y.regs cnt + 1) := by
      rw [g_cnt]
      refine hfit.of_le ?_
      have : ((l.take i).filterMap (F e)).length ≤ i :=
        (List.length_filterMap_le _ _).trans (List.length_take_le _ _)
      omega
    wram_exec [hF₁r, hok, y₁one, y₁ii, hR, y₁hd, y₁cnt]
    refine ⟨inv_push hlt hFe hInv hF hF0₁ (by omega) hm₁ hB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ (fun a ha => ?_), by wram_simp⟩
    all_goals wram_simp [y₁pa, y₁pe, y₁beta, y₁half, y₁dimv, y₁oi, y₁oo, y₁one, y₁len, y₁hd,
      y₁cnt, hPA, hPE]

set_option maxHeartbeats 4000000 in
/-- **The map on the word RAM.** For `w ≥ 2`, an element routine `C` (contract `ElemCode`), the
environment `e` at `pe` (`RE`) and a list `l` at `pa` (`ArrAt RA cI`, `cI ≤ 2`), below the
frontier `f`, and `f + time C w e l` fitting a word, the program leaves at `res` the list
`l.filterMap (F e)` (`ArrAt RB cO`, `1 ≤ cO ≤ 2`), with the value of `dimv` in the cell `res + 1`
if `cO = 2`, within `time C w e l` instructions; in the shape `CitedRun` (`pa`, `pe`, `beta`,
`half`, `dimv` preserved). -/
theorem exec (C : ElemCode D RE RA RB F) (cI cO : ℕ) (hcI : cI ≤ 2) (hcO : 1 ≤ cO)
    (hcO2 : cO ≤ 2) {w : ℕ} (hw : 2 ≤ w) (x : Data (D.r + 34)) {e : E} {l : List α} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (he : RE.At w x.mem (x.regs pe) e f) (hl : ArrAt RA cI w x.mem (x.regs pa) l f)
    (hfit : Fits w (f + time C w e l)) :
    CitedRun w (program D cI cO) x frontier [pa, pe, beta, half, dimv] f (time C w e l)
      fun y => ArrAt RB cO w y.mem (y.regs res) (l.filterMap (F e)) (y.regs frontier) ∧
        (cO = 2 → y.mem (y.regs res + 1) = x.regs dimv) := by
  have o₁ : ∀ i, cb D i ≠ pa := fun i => cb_ne D i (by simp)
  have o₂ : ∀ i, cb D i ≠ pe := fun i => cb_ne D i (by simp)
  have o₃ : ∀ i, cb D i ≠ beta := fun i => cb_ne D i (by simp)
  have o₄ : ∀ i, cb D i ≠ half := fun i => cb_ne D i (by simp)
  have o₅ : ∀ i, cb D i ≠ frontier := fun i => cb_ne D i (by simp)
  have o₆ : ∀ i, cb D i ≠ res := fun i => cb_ne D i (by simp)
  have o₇ : ∀ i, cb D i ≠ dimv := fun i => cb_ne D i (by simp)
  have o₈ : ∀ i, cb D i ≠ hd := fun i => cb_ne D i (by simp)
  have o₉ : ∀ i, cb D i ≠ cnt := fun i => cb_ne D i (by simp)
  have o₁₀ : ∀ i, cb D i ≠ t := fun i => cb_ne D i (by simp)
  have hcinj := cb_injective D
  have d₁ : DichotomyW.ChainToArray.hd ≠ DichotomyW.ChainToArray.cnt := by decide
  have d₂ : DichotomyW.ChainToArray.hd ≠ DichotomyW.ChainToArray.frontier := by decide
  have d₃ : DichotomyW.ChainToArray.cnt ≠ DichotomyW.ChainToArray.frontier := by decide
  have d₄ : DichotomyW.ChainToArray.cnt ≠ DichotomyW.ChainToArray.hd := by decide
  have d₅ : DichotomyW.ChainToArray.frontier ≠ DichotomyW.ChainToArray.hd := by decide
  have d₆ : DichotomyW.ChainToArray.frontier ≠ DichotomyW.ChainToArray.cnt := by decide
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  have hl' := hl
  rw [hPA] at hl'
  obtain ⟨hl0, hl1, hl2, -⟩ := hl'
  have hB1 : l.length * (sumTime C w e l + 30) + 20 * l.length =
      l.length * (sumTime C w e l + 50) := by ring
  have hB2 : l.length * (sumTime C w e l + 30 + 2) + 18 * l.length =
      l.length * (sumTime C w e l + 50) := by ring
  have htime : time C w e l = l.length * (sumTime C w e l + 50) + 40 := rfl
  have hfitS : Fits w (f + l.length * (sumTime C w e l + 30)) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hcIf : Fits w cI := (fits_self w).of_le (by omega)
  have hcOf : Fits w cO := (fits_self w).of_le (by omega)
  have hcnt₀ : (l.filterMap (F e)).length ≤ l.length := List.length_filterMap_le _ _
  unfold CitedRun program
  wram_exec [hPA, hl2]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hInv₀ : Inv RB F w x cI cO e l f (sumTime C w e l + 30) (x₀.regs ii) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hPA, hl2],
      by subst hx₀; wram_simp [hf]; omega, by subst hx₀; wram_simp [hf]; omega,
      fun a ha => by rw [em₀], by subst hx₀; wram_simp; simp, fun _ => 0, ?_,
      fun j hj => absurd hj (by simp)⟩
    subst hx₀; wram_simp
    trivial
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := l.length) (body := body D) (Inv RB F w x cI cO e l f (sumTime C w e l + 30))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1) (body_exec C hw x he hl le_rfl hfitS) (by omega) hInv₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pa, g_pe, g_beta, g_half, g_dimv, g_oi, g_oo, g_one, g_len, hlo₂, hhi₂, g_mem₂,
    g_cnt, v, hcv, hent⟩ := hPy
  rw [List.take_length] at g_cnt hent
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hlo₂ hhi₂ hcv hent
  rw [g_cnt] at hcv
  have f₃ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F₂ + cO) := hfit.of_le (by omega)
  wram_exec [hF₂, g_one, g_oo, g_dimv]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
  have c₀ : x₃.mem F₂ = (l.filterMap (F e)).length := by subst hx₃; wram_simp [g_cnt]
  have c₁ : x₃.mem (F₂ + 1) = x.regs dimv := by subst hx₃; wram_simp [g_dimv]
  have r₃ : ∀ q : Fin (D.r + 34), D.r + 10 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier →
      x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ := cb_ne D DichotomyW.ChainToArray.hd hq
    have n₂ := cb_ne D DichotomyW.ChainToArray.cnt hq
    have n₃ := cb_ne D DichotomyW.ChainToArray.frontier hq
    subst hx₃; wram_simp
  have x₃res : x₃.regs res = F₂ := by subst hx₃; wram_simp [hF₂]
  have b₁ : x₃.regs aHd = y₂.regs hd := by subst hx₃; wram_simp
  have b₂ : x₃.regs aCnt = (l.filterMap (F e)).length := by subst hx₃; wram_simp [g_cnt]
  have b₃ : x₃.regs aFrontier = F₂ + cO := by subst hx₃; wram_simp [hF₂, g_oo]
  have hct : DichotomyW.ChainToArray.time (l.filterMap (F e)).length =
      (l.filterMap (F e)).length * 10 + 8 := rfl
  wram_call (DichotomyW.ChainToArray.exec (x₃.comap (cb D)) (v := v) (h := y₂.regs hd)
    (N := (l.filterMap (F e)).length) (f := F₂ + cO) b₁ b₂ b₃
    ((hcv.mono_mem fun a ha => em₃ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed (cb_injective D) with y₃ ⟨⟨-, hfr₃, hval₃, hmem₃⟩, hout₃⟩
  have hfr₃' : y₃.regs aFrontier = F₂ + cO + (l.filterMap (F e)).length := hfr₃
  have k₃ : ∀ q : Fin (D.r + 34), D.r + 10 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => cb_ne D j hq
  have hm₃ : ∀ a < F₂ + cO, y₃.mem a = x₃.mem a := hmem₃
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), em₃ a (by omega), g_mem₂ a ha]
  have y₃res : y₃.regs res = F₂ := by rw [k₃ res (by simp), x₃res]
  have hArr : ArrAt RB cO w y₃.mem F₂ (l.filterMap (F e))
      (F₂ + cO + (l.filterMap (F e)).length) := by
    refine ⟨by omega, le_refl _, by rw [hm₃ F₂ (by omega), c₀], fun j hj => ?_⟩
    rw [hval₃ j hj]
    exact RB.mono (RB.mono_mem (hent j hj) fun a ha => by rw [hm₃ a (by omega), em₃ a ha])
      (by omega)
  have kp : ∀ q : Fin (D.r + 34), D.r + 10 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier →
      y₃.regs q = y₂.regs q := fun q hq h₁ h₂ h₃ => by rw [k₃ q hq, r₃ q hq h₁ h₂ h₃]
  wram_exec [hfr₃']
  refine ⟨⟨?_, fun h2 => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · wram_simp; rw [y₃res]; exact hArr
  · wram_simp; rw [y₃res, hm₃ (F₂ + 1) (by omega), c₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · wram_simp; rw [kp pa (by simp) (by simp) (by simp) (by simp), g_pa]
    · wram_simp; rw [kp pe (by simp) (by simp) (by simp) (by simp), g_pe]
    · wram_simp; rw [kp beta (by simp) (by simp) (by simp) (by simp), g_beta, hbeta]
    · wram_simp; rw [kp half (by simp) (by simp) (by simp) (by simp), g_half, hhalf]
    · wram_simp; rw [kp dimv (by simp) (by simp) (by simp) (by simp), g_dimv]

end MapW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
