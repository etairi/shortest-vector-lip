import ShortestVectorLIP.WordRAM.Bab16.AMCompile

/-!
# [Bab16], route A: sizes of values along runs of the abstract machine

The size invariant (S1′) of stage 1 (`docs/notes/Bab16-routeA-probe.md`, §6.4). The cost language
charges natural numbers as single words although they are unbounded: `add x x` doubles a number
at unit cost. The word-RAM stage stores numbers as multi-word blocks, so it needs a bound on their
digit counts along a run. No numbered lemma of the paper corresponds to this file; it serves the
removal of the cited algorithm [Bab16].

* `VBnd B t v`: every natural number inside `v` is below `2 ^ B`, and every list and array inside
  `v` has fewer than `2 ^ B` elements. `CfgBnd B c`: every value of a configuration (accumulator,
  environment, saved environments) satisfies `VBnd B`.
* `prim_bnd`: a primitive applied to arguments within `B`, whose literal (if any) is below
  `2 ^ B`, returns a value within `B + 1` (sums and concatenations at most double).
* `Step.bnd`: a step from a configuration within `B` reaches one within `B + 1`; all steps but
  primitives only move existing values.
* `Steps.bnd`: a run of total weight `W` from a configuration within `B` ends within `B + W`,
  provided the literals of the table are below `2 ^ B`.
* Static bounds of a table, as computable terms that are never evaluated: `codeMax f code` bounds
  `f` on the table `amTable code` when `f halt = 0` (`le_codeMax`); used for the literals
  (`codeLit`, `instrLit_amTable_le`), environment indices (`instrIdx`), labels (`instrLabel`)
  and drop counts (`instrPop`), which the word-RAM stage needs to fit in words.
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open GraphIso.Cost

/-- Every natural number inside a value is below `2 ^ B`, and every list and array inside it has
fewer than `2 ^ B` elements. -/
def VBnd (B : ℕ) : (t : Ty) → t.denote → Prop
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => n < 2 ^ B
  | .prod a b, p => VBnd B a p.1 ∧ VBnd B b p.2
  | .list a, l => l.length < 2 ^ B ∧ ∀ x ∈ l, VBnd B a x
  | .array a, arr => arr.size < 2 ^ B ∧ ∀ x ∈ arr.toList, VBnd B a x
  | .option a, o => ∀ x, o = some x → VBnd B a x

theorem two_pow_le_two_pow {B B' : ℕ} (h : B ≤ B') : 2 ^ B ≤ 2 ^ B' :=
  Nat.pow_le_pow_right (by decide) h

theorem lt_two_pow_succ {m B : ℕ} (h : m < 2 ^ B) : m < 2 ^ (B + 1) :=
  Nat.lt_of_lt_of_le h (two_pow_le_two_pow (Nat.le_succ B))

theorem add_lt_two_pow_succ {m n B : ℕ} (hm : m < 2 ^ B) (hn : n < 2 ^ B) :
    m + n < 2 ^ (B + 1) := by
  rw [Nat.pow_succ]
  omega

theorem VBnd.mono {B B' : ℕ} (h : B ≤ B') : ∀ (t : Ty) (v : t.denote), VBnd B t v → VBnd B' t v
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, hv => Nat.lt_of_lt_of_le hv (two_pow_le_two_pow h)
  | .prod a b, _, hv => ⟨VBnd.mono h a _ hv.1, VBnd.mono h b _ hv.2⟩
  | .list a, _, hv =>
    ⟨Nat.lt_of_lt_of_le hv.1 (two_pow_le_two_pow h), fun x hx => VBnd.mono h a x (hv.2 x hx)⟩
  | .array a, _, hv =>
    ⟨Nat.lt_of_lt_of_le hv.1 (two_pow_le_two_pow h), fun x hx => VBnd.mono h a x (hv.2 x hx)⟩
  | .option a, _, hv => fun x hx => VBnd.mono h a x (hv x hx)

/-- Default values are within every bound. -/
theorem VBnd.default (B : ℕ) : ∀ t : Ty, VBnd B t t.default
  | .unit => trivial
  | .bool => trivial
  | .nat => Nat.two_pow_pos B
  | .prod a b => ⟨VBnd.default B a, VBnd.default B b⟩
  | .list _ => ⟨Nat.two_pow_pos B, fun _ hx => nomatch hx⟩
  | .array _ => ⟨Nat.two_pow_pos B, fun _ hx => nomatch hx⟩
  | .option _ => fun _ hx => nomatch hx

/-- Every argument is within `B`. -/
def ArgsBnd (B : ℕ) : {ts : List Ty} → Args Ty.denote ts → Prop
  | _, .nil => True
  | _, .cons x xs => VBnd B _ x ∧ ArgsBnd B xs

/-- The literal of a primitive (`0` if it is not a literal). -/
def primLit : {args : List Ty} → {t : Ty} → Prim args t → ℕ
  | _, _, .natLit k => k
  | _, _, _ => 0

/-- Array writes keep the size, and the elements come from the array or from the writes. -/
theorem applyWrites_bnd {a : Ty} {B : ℕ} :
    ∀ (ws : List (ℕ × a.denote)) (arr : Array a.denote), (∀ x ∈ arr.toList, VBnd B a x) →
      (∀ w ∈ ws, VBnd B a w.2) →
      (Prim.applyWrites arr ws).size = arr.size ∧
        ∀ x ∈ (Prim.applyWrites arr ws).toList, VBnd B a x
  | [], _, h, _ => ⟨rfl, h⟩
  | w :: ws, arr, h, hw => by
    have h' : ∀ x ∈ (arr.setIfInBounds w.1 w.2).toList, VBnd B a x := by
      intro x hx
      rw [Array.mem_toList_iff] at hx
      rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | rfl
      · exact h x (Array.mem_toList_iff.2 hx)
      · exact hw w (List.mem_cons_self ..)
    obtain ⟨hs, hm⟩ := applyWrites_bnd ws (arr.setIfInBounds w.1 w.2) h'
      (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw'))
    exact ⟨by rw [show Prim.applyWrites arr (w :: ws) =
      Prim.applyWrites (arr.setIfInBounds w.1 w.2) ws from rfl, hs, Array.size_setIfInBounds], hm⟩

/-- **Primitives at most double sizes.** -/
theorem prim_bnd {B : ℕ} : {args : List Ty} → {t : Ty} → (p : Prim args t) →
    (xs : Args Ty.denote args) → ArgsBnd B xs → primLit p < 2 ^ B →
    VBnd (B + 1) t (p.eval xs)
  | _, _, .unit, .nil, _, _ => trivial
  | _, _, .natLit k, .nil, _, h => Nat.lt_of_lt_of_le h (two_pow_le_two_pow (Nat.le_succ B))
  | _, _, .boolLit _, .nil, _, _ => trivial
  | _, _, .add, .cons x (.cons y .nil), hxs, _ => by
    obtain ⟨hx, hy, -⟩ := hxs
    exact add_lt_two_pow_succ hx hy
  | _, _, .sub, .cons x (.cons y .nil), hxs, _ => by
    obtain ⟨hx, -, -⟩ := hxs
    exact lt_two_pow_succ (Nat.lt_of_le_of_lt (Nat.sub_le x y) hx)
  | _, _, .natEq, .cons _ (.cons _ .nil), _, _ => trivial
  | _, _, .natLt, .cons _ (.cons _ .nil), _, _ => trivial
  | _, _, .not, .cons _ .nil, _, _ => trivial
  | _, _, .and, .cons _ (.cons _ .nil), _, _ => trivial
  | _, _, .or, .cons _ (.cons _ .nil), _, _ => trivial
  | _, _, .pair, .cons _ (.cons _ .nil), hxs, _ => by
    obtain ⟨hx, hy, -⟩ := hxs
    exact ⟨VBnd.mono (Nat.le_succ B) _ _ hx, VBnd.mono (Nat.le_succ B) _ _ hy⟩
  | _, _, .fst, .cons _ .nil, hxs, _ => by
    obtain ⟨hp, -⟩ := hxs
    exact VBnd.mono (Nat.le_succ B) _ _ hp.1
  | _, _, .snd, .cons _ .nil, hxs, _ => by
    obtain ⟨hp, -⟩ := hxs
    exact VBnd.mono (Nat.le_succ B) _ _ hp.2
  | _, _, .none, .nil, _, _ => fun _ hx => nomatch hx
  | _, _, .some, .cons _ .nil, hxs, _ => fun _ hy => by
    obtain ⟨hx, -⟩ := hxs
    cases hy
    exact VBnd.mono (Nat.le_succ B) _ _ hx
  | _, _, .nil, .nil, _, _ => ⟨Nat.two_pow_pos _, fun _ hx => nomatch hx⟩
  | _, _, .cons, .cons x (.cons xs .nil), hxs, _ => by
    obtain ⟨hx, ⟨hl, hm⟩, -⟩ := hxs
    refine ⟨?_, fun y hy => ?_⟩
    · show (x :: xs).length < 2 ^ (B + 1)
      rw [List.length_cons, Nat.pow_succ]
      have := Nat.two_pow_pos B
      omega
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact VBnd.mono (Nat.le_succ B) _ _ hx
      · exact VBnd.mono (Nat.le_succ B) _ _ (hm y hy)
  | _, _, .append, .cons xs (.cons ys .nil), hxs, _ => by
    obtain ⟨⟨hl₁, hm₁⟩, ⟨hl₂, hm₂⟩, -⟩ := hxs
    refine ⟨?_, fun y hy => ?_⟩
    · show (xs ++ ys).length < 2 ^ (B + 1)
      rw [List.length_append, Nat.pow_succ]
      omega
    · rcases List.mem_append.1 hy with hy | hy
      · exact VBnd.mono (Nat.le_succ B) _ _ (hm₁ y hy)
      · exact VBnd.mono (Nat.le_succ B) _ _ (hm₂ y hy)
  | _, _, .reverse, .cons xs .nil, hxs, _ => by
    obtain ⟨⟨hl, hm⟩, -⟩ := hxs
    refine ⟨?_, fun y hy => ?_⟩
    · show xs.reverse.length < 2 ^ (B + 1)
      rw [List.length_reverse]
      exact Nat.lt_of_lt_of_le hl (two_pow_le_two_pow (Nat.le_succ B))
    · exact VBnd.mono (Nat.le_succ B) _ _ (hm y (List.mem_reverse.1 hy))
  | _, _, .length, .cons xs .nil, hxs, _ => by
    obtain ⟨⟨hl, -⟩, -⟩ := hxs
    show xs.length < 2 ^ (B + 1)
    exact Nat.lt_of_lt_of_le hl (two_pow_le_two_pow (Nat.le_succ B))
  | _, _, .range, .cons k .nil, hxs, _ => by
    obtain ⟨hk, -⟩ := hxs
    refine ⟨?_, fun y hy => ?_⟩
    · show (List.range k).length < 2 ^ (B + 1)
      rw [List.length_range]
      exact lt_two_pow_succ hk
    · exact lt_two_pow_succ (Nat.lt_trans (List.mem_range.1 hy) hk)
  | _, _, .arrayMk, .cons k (.cons v .nil), hxs, _ => by
    obtain ⟨hk, hv, -⟩ := hxs
    refine ⟨?_, fun y hy => ?_⟩
    · show (Array.replicate k v).size < 2 ^ (B + 1)
      rw [Array.size_replicate]
      exact lt_two_pow_succ hk
    · have hy' : y ∈ (Array.replicate k v).toList := hy
      rw [Array.toList_replicate, List.mem_replicate] at hy'
      rw [hy'.2]
      exact VBnd.mono (Nat.le_succ B) _ _ hv
  | _, _, .arraySize, .cons arr .nil, hxs, _ => by
    obtain ⟨⟨hs, -⟩, -⟩ := hxs
    show arr.size < 2 ^ (B + 1)
    exact Nat.lt_of_lt_of_le hs (two_pow_le_two_pow (Nat.le_succ B))
  | _, a, .arrayGet, .cons arr (.cons i .nil), hxs, _ => by
    obtain ⟨⟨-, hm⟩, -, -⟩ := hxs
    show VBnd (B + 1) a (arr.getD i a.default)
    rw [Array.getD_eq_getD_getElem?]
    rcases h : arr[i]? with _ | x
    · exact VBnd.default _ a
    · exact VBnd.mono (Nat.le_succ B) _ _
        (hm x (Array.mem_toList_iff.2 (Array.mem_of_getElem? h)))
  | _, _, .arrayUpdate, .cons arr (.cons ws .nil), hxs, _ => by
    obtain ⟨⟨hs, hm⟩, ⟨-, hws⟩, -⟩ := hxs
    obtain ⟨hs', hm'⟩ := applyWrites_bnd ws arr hm fun w hw => (hws w hw).2
    refine ⟨?_, fun y hy => VBnd.mono (Nat.le_succ B) _ _ (hm' y hy)⟩
    show (Prim.applyWrites arr ws).size < 2 ^ (B + 1)
    rw [hs']
    exact Nat.lt_of_lt_of_le hs (two_pow_le_two_pow (Nat.le_succ B))
  | _, _, .arrayOfList, .cons xs .nil, hxs, _ => by
    obtain ⟨⟨hl, hm⟩, -⟩ := hxs
    refine ⟨?_, fun y hy => ?_⟩
    · show xs.toArray.size < 2 ^ (B + 1)
      rw [List.size_toArray]
      exact Nat.lt_of_lt_of_le hl (two_pow_le_two_pow (Nat.le_succ B))
    · have hy' : y ∈ xs.toArray.toList := hy
      rw [List.toList_toArray] at hy'
      exact VBnd.mono (Nat.le_succ B) _ _ (hm y hy')
  | _, _, .arrayToList, .cons arr .nil, hxs, _ => by
    obtain ⟨⟨hs, hm⟩, -⟩ := hxs
    refine ⟨?_, fun y hy => VBnd.mono (Nat.le_succ B) _ _ (hm y hy)⟩
    show arr.toList.length < 2 ^ (B + 1)
    rw [Array.length_toList]
    exact Nat.lt_of_lt_of_le hs (two_pow_le_two_pow (Nat.le_succ B))

/-! ### Configurations -/

/-- Every value of an environment is within `B`. -/
def EnvBnd (B : ℕ) (env : List AMVal) : Prop := ∀ v ∈ env, VBnd B v.1 v.2

/-- Every value of a configuration is within `B`. -/
def CfgBnd (B : ℕ) (c : Cfg) : Prop :=
  EnvBnd B c.env ∧ VBnd B c.acc.1 c.acc.2 ∧ ∀ f ∈ c.stk, EnvBnd B f.2

theorem EnvBnd.mono {B B' : ℕ} {env : List AMVal} (h : B ≤ B') (he : EnvBnd B env) :
    EnvBnd B' env :=
  fun v hv => VBnd.mono h _ _ (he v hv)

theorem CfgBnd.mono {B B' : ℕ} {c : Cfg} (h : B ≤ B') (hc : CfgBnd B c) : CfgBnd B' c :=
  ⟨hc.1.mono h, VBnd.mono h _ _ hc.2.1, fun f hf => (hc.2.2 f hf).mono h⟩

theorem EnvBnd.get {B : ℕ} {env : List AMVal} (he : EnvBnd B env) {i : ℕ} {v : AMVal}
    (h : env[i]? = some v) : VBnd B v.1 v.2 :=
  he v (List.mem_of_getElem? h)

theorem EnvBnd.argsBnd {B : ℕ} {env : List AMVal} (he : EnvBnd B env) {ts : List Ty}
    {is : List ℕ} {xs : Args Ty.denote ts} (h : ArgsAt env is xs) : ArgsBnd B xs := by
  induction h with
  | nil => trivial
  | cons hx _ ih => exact ⟨he.get hx, ih⟩

/-- The literal of an instruction (`0` unless it is a literal primitive). -/
def instrLit : Instr → ℕ
  | .prim p _ _ => primLit p
  | _ => 0

theorem CfgBnd.mk {B pc : ℕ} {env : List AMVal} {acc : AMVal} {stk : List (ℕ × List AMVal)}
    (he : EnvBnd B env) (ha : VBnd B acc.1 acc.2) (hs : ∀ f ∈ stk, EnvBnd B f.2) :
    CfgBnd B ⟨pc, env, acc, stk⟩ :=
  ⟨he, ha, hs⟩

/-- **A step at most doubles sizes.** -/
theorem Step.bnd {tbl : ℕ → Instr} {c c' : Cfg} {w B : ℕ} (h : Step tbl c c' w)
    (hc : CfgBnd B c) (hlit : instrLit (tbl c.pc) < 2 ^ B) : CfgBnd (B + 1) c' := by
  have hB := Nat.le_succ B
  cases h with
  | mov _ hv =>
    obtain ⟨he, -, hs⟩ := hc
    exact (CfgBnd.mk he (he.get hv) hs).mono hB
  | push _ =>
    obtain ⟨he, ha, hs⟩ := hc
    refine (CfgBnd.mk (fun v hv => ?_) ha hs).mono hB
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ha
    · exact he v hv
  | pop _ =>
    obtain ⟨he, ha, hs⟩ := hc
    exact (CfgBnd.mk (fun v hv => he v (List.mem_of_mem_drop hv)) ha hs).mono hB
  | prim hp hxs =>
    obtain ⟨he, -, hs⟩ := hc
    dsimp only at hlit
    rw [hp] at hlit
    exact CfgBnd.mk (he.mono hB) (prim_bnd _ _ (he.argsBnd hxs) hlit) fun f hf => (hs f hf).mono hB
  | iteTrue _ _ => exact hc.mono hB
  | iteFalse _ _ => exact hc.mono hB
  | optNone _ _ => exact hc.mono hB
  | optSome _ hv =>
    obtain ⟨he, ha, hs⟩ := hc
    refine (CfgBnd.mk (fun u hu => ?_) ha hs).mono hB
    rcases List.mem_cons.1 hu with rfl | hu
    · exact he.get hv _ rfl
    · exact he u hu
  | listNil _ _ => exact hc.mono hB
  | listCons _ hv =>
    obtain ⟨he, ha, hs⟩ := hc
    have hl := he.get hv
    refine (CfgBnd.mk (fun u hu => ?_) ha hs).mono hB
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨?_, fun y hy => hl.2 y (List.mem_cons_of_mem _ hy)⟩
      have := hl.1
      simp only [List.length_cons] at this
      exact Nat.lt_of_succ_lt this
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact hl.2 _ (List.mem_cons_self ..)
      · exact he u hu
  | foldNil _ =>
    obtain ⟨he, ha, hs⟩ := hc
    exact (CfgBnd.mk (fun u hu => he u (List.mem_cons_of_mem _ hu)) ha hs).mono hB
  | foldCons _ =>
    obtain ⟨he, ha, hs⟩ := hc
    have hl := he _ (List.mem_cons_self ..)
    refine (CfgBnd.mk (fun u hu => ?_) ha hs).mono hB
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hl.2 _ (List.mem_cons_self ..)
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ha
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨?_, fun y hy => hl.2 y (List.mem_cons_of_mem _ hy)⟩
      have := hl.1
      simp only [List.length_cons] at this
      exact Nat.lt_of_succ_lt this
    · exact he u (List.mem_cons_of_mem _ hu)
  | loopNone _ =>
    obtain ⟨he, -, hs⟩ := hc
    exact (CfgBnd.mk (fun u hu => he u (List.mem_cons_of_mem _ hu)) (he _ (List.mem_cons_self ..))
      hs).mono hB
  | loopSome _ =>
    obtain ⟨he, ha, hs⟩ := hc
    exact (CfgBnd.mk (fun u hu => he u (List.mem_cons_of_mem _ hu)) (ha _ rfl) hs).mono hB
  | call _ hv =>
    obtain ⟨he, ha, hs⟩ := hc
    refine (CfgBnd.mk (fun u hu => ?_) ha fun f hf => ?_).mono hB
    · rw [List.mem_singleton] at hu
      rw [hu]
      exact he.get hv
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact he
      · exact hs f hf
  | ret _ =>
    obtain ⟨-, ha, hs⟩ := hc
    exact (CfgBnd.mk (hs _ (List.mem_cons_self ..)) ha
      fun f hf => hs f (List.mem_cons_of_mem _ hf)).mono hB

/-- **Sizes along a run**: a run of total weight `W` from a configuration within `B` ends within
`B + W`, if every literal of the table is below `2 ^ B₀` for some `B₀ ≤ B`. -/
theorem Steps.bnd {tbl : ℕ → Instr} {B₀ : ℕ} (hlit : ∀ L, instrLit (tbl L) < 2 ^ B₀)
    {c c' : Cfg} {W : ℕ} (h : Steps tbl c c' W) :
    ∀ B, B₀ ≤ B → CfgBnd B c → CfgBnd (B + W) c' := by
  induction h with
  | refl => intro B _ hc; simpa using hc
  | step hs _ ih =>
    intro B hB hc
    have h₁ := hs.bnd hc (Nat.lt_of_lt_of_le (hlit _) (two_pow_le_two_pow hB))
    have h₂ := ih (B + 1) (by omega) h₁
    exact h₂.mono (by have := hs.one_le_weight; omega)

/-! ### Static bounds of a table -/

/-- The largest value of `f` on the instructions of a code. -/
def codeMax (f : Instr → ℕ) (code : List Instr) : ℕ := (code.map f).foldr max 0

theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

/-- A quantity that vanishes on `halt` is bounded on the whole table by its largest value on
the code. -/
theorem le_codeMax {f : Instr → ℕ} (hf : f .halt = 0) (code : List Instr) (L : ℕ) :
    f (amTable code L) ≤ codeMax f code := by
  unfold amTable
  rw [List.getD_eq_getElem?_getD]
  rcases h : code[L]? with _ | ins
  · simp [hf]
  · exact le_foldr_max (List.mem_map.2 ⟨ins, List.mem_of_getElem? h, rfl⟩)

/-- The largest literal of a code. -/
def codeLit (code : List Instr) : ℕ := codeMax instrLit code

/-- Every literal of a table is at most the largest literal of its code. -/
theorem instrLit_amTable_le (code : List Instr) (L : ℕ) :
    instrLit (amTable code L) ≤ codeLit code :=
  le_codeMax rfl code L

/-- The largest environment index read by an instruction. -/
def instrIdx : Instr → ℕ
  | .mov i _ => i
  | .prim _ is _ => is.foldr max 0
  | .ite i _ _ => i
  | .caseOpt i _ _ => i
  | .caseList i _ _ => i
  | .call i _ _ => i
  | _ => 0

/-- The largest label named by an instruction. -/
def instrLabel : Instr → ℕ
  | .mov _ l => l
  | .push l => l
  | .pop _ l => l
  | .prim _ _ l => l
  | .ite _ l₁ l₂ => max l₁ l₂
  | .caseOpt _ l₁ l₂ => max l₁ l₂
  | .caseList _ l₁ l₂ => max l₁ l₂
  | .foldStep l₁ l₂ => max l₁ l₂
  | .loopEnd l₁ l₂ => max l₁ l₂
  | .call _ l₁ l₂ => max l₁ l₂
  | .ret => 0
  | .halt => 0

/-- The largest count of an environment drop. -/
def instrPop : Instr → ℕ
  | .pop n _ => n
  | _ => 0

end ShortestVectorLIP.WordRAM.Bab16
