import ShortestVectorLIP.WordRAM.SW19.CoSetFinal

/-!
# [SW19, Lemma 15] on the word RAM: the finals of the collections of CL_Set, part 2 (M9, W5)

The last three phases shared by the finals of the collections `eqMix` and `ne` of CL_Set, and the
whole shared part (`finPre`): from the chain of the answers, the bundle instances and the second
items of the entries, the array of the class instances (`finInsts`). It proves no numbered statement
of [SW19] or of the paper.

## Layout

* `CoSet.PtrArrAt P m q l f`: an array of pointers to items of the layout `P` (the length first);
  `SetInstListAt`, `HyperInstListAt`, `LCosetListAt`, `VSetListAt` are instances.

## The phases (register file of `CollectResumeW`)

* `feCode`: the entries `(→ans[j], →s[j])` (`PairListAt`, `fe_exec`);
* `foCode`: their ordered partition by the keys (`OrdClassesW`, `fo_exec`);
* `fiCode`: one record `[→class, g7, pC]` per class and the array of the records (`fi_exec`);
* `finPre`: the six phases; **`finPre_exec`**: the array of the class instances
  `finInsts O mkI (ys.zip (ans.zip ss))`, for any instance layout given by `hrec`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### Arrays of pointers -/

section PtrArr

/-- **An array of pointers** at `q` to items of the layout `P`: the length at `q`, a pointer to
`l[k]` at `q + 1 + k`, all below `f`. -/
def PtrArrAt {α : Type} (P : (ℕ → ℕ) → ℕ → α → ℕ → Prop) (m : ℕ → ℕ) (q : ℕ) (l : List α)
    (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧ ∀ k (hk : k < l.length), P m (m (q + 1 + k)) l[k] f

variable {α : Type} {P : (ℕ → ℕ) → ℕ → α → ℕ → Prop} {m m' : ℕ → ℕ}

theorem PtrArrAt.mono_mem (hP : ∀ {m m' : ℕ → ℕ} {q f : ℕ} {a : α}, P m q a f →
      (∀ c < f, m' c = m c) → P m' q a f) {q f : ℕ} {l : List α} (h : PtrArrAt P m q l f)
    (hm : ∀ c < f, m' c = m c) : PtrArrAt P m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact hP (hl k hk) hm

theorem PtrArrAt.mono (hP : ∀ {m : ℕ → ℕ} {q f f' : ℕ} {a : α}, P m q a f → f ≤ f' → P m q a f')
    {q f f' : ℕ} {l : List α} (h : PtrArrAt P m q l f) (hf : f ≤ f') : PtrArrAt P m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => hP (h.2.2 k hk) hf⟩

end PtrArr

namespace CollectResumeW

variable {O : MembershipOracle}

/-! ### Programs -/

section Program

variable (C : MembershipCode O)

/-- One entry: `(→ans[kk], →s[kk])`. -/
def entBody : Code .standard (40 + bkS C) := ram[
  t ← hd + one; t ← t + kk; u ← *t;
  s ← pe + one; s ← s + kk; s ← s + kk; *s ← u;
  t ← g6 + one; t ← t + kk; u ← *t; s ← s + one; *s ← u; kk ← kk + one ]

/-- All entries. -/
def entLoop : Code .standard (40 + bkS C) := .loop (.lt kk i1) (entBody C)

/-- **The entries** `(→ans[j], →s[j])` (`PairListAt`) at the frontier. -/
def feCode : Code .standard (40 + bkS C) := ram[
  pe ← frontier; *pe ← i1; kk ← #0; ⟪entLoop C⟫; t ← pe + i1; t ← t + i1; frontier ← t + one ]

/-- **The ordered partition** of the entries by the keys (`OrdClassesW`). -/
def foCode : Code .standard (40 + bkS C) := ram[
  oPe ← pe; oPk ← hk; oFr ← frontier; ⟪ordCode C⟫; pcl ← oRes; frontier ← oFr ]

/-- One class: the record `[→class, g7, pC]` at the frontier and its pointer in the array. -/
def recBody : Code .standard (40 + bkS C) := ram[
  t ← pcl + one; t ← t + kk; u ← *t;
  rr ← frontier; *rr ← u; t ← rr + one; *t ← g7; t ← t + one; *t ← pC; frontier ← t + one;
  s ← pin + one; s ← s + kk; *s ← rr; kk ← kk + one ]

/-- All classes. -/
def recLoop : Code .standard (40 + bkS C) := .loop (.lt kk nc) (recBody C)

/-- **The class records**: the array of the records (reserved first), then one record per class. -/
def fiCode : Code .standard (40 + bkS C) := ram[
  nc ← *pcl; pin ← frontier; *pin ← nc; t ← pin + nc; frontier ← t + one; kk ← #0;
  ⟪recLoop C⟫ ]

/-- **The shared part of the finals**: the answers in order, the keys, the keys in order, the
entries, the classes, the class records. -/
def finPre : Code .standard (40 + bkS C) := ram[
  ⟪faCode C⟫; ⟪fkCode C⟫; ⟪frCode C⟫; ⟪feCode C⟫; ⟪foCode C⟫; ⟪fiCode C⟫ ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- **The instruction bound of the shared part** (`n` bundles, the bounds `tm`, `gm`, `nm` of
`keyTime`). -/
def preTime (N n tm gm nm : ℕ) : ℕ :=
  (n * 8 + 10) + (n * (keyTime C N tm gm nm + 2) + 4) + (n * 8 + 10) + (n * 15 + 10) +
    (OrdClassesW.time n (SerW.serBound N nm) + 10) + (n * 16 + 10)

/-- **The cells of the shared part.** -/
def preAlloc (N n tm gm nm : ℕ) : ℕ :=
  (n + 1) + n * keyAlloc C N tm gm nm + (n + 1) + (2 * n + 1) + OrdClassesW.alloc n + (4 * n + 1)

theorem preTime_mono (N : ℕ) {n n' tm tm' gm gm' nm nm' : ℕ} (h₀ : n ≤ n') (h₁ : tm ≤ tm')
    (h₂ : gm ≤ gm') (h₃ : nm ≤ nm') : preTime C N n tm gm nm ≤ preTime C N n' tm' gm' nm' := by
  unfold preTime
  have := keyTime_mono C N h₁ h₂ h₃
  have := OrdClassesW.time_mono h₀ (Nat.mul_le_mul_left (N * N * N + N + 3) h₃)
  have : n * (keyTime C N tm gm nm + 2) ≤ n' * (keyTime C N tm' gm' nm' + 2) :=
    Nat.mul_le_mul h₀ (by omega)
  have : n * 8 ≤ n' * 8 := Nat.mul_le_mul_right _ h₀
  have : n * 15 ≤ n' * 15 := Nat.mul_le_mul_right _ h₀
  have : n * 16 ≤ n' * 16 := Nat.mul_le_mul_right _ h₀
  unfold SerW.serBound at *
  omega

theorem preAlloc_mono (N : ℕ) {n n' tm tm' gm gm' nm nm' : ℕ} (h₀ : n ≤ n') (h₁ : tm ≤ tm')
    (h₂ : gm ≤ gm') (h₃ : nm ≤ nm') : preAlloc C N n tm gm nm ≤ preAlloc C N n' tm' gm' nm' := by
  unfold preAlloc
  have := keyAlloc_mono C N h₁ h₂ h₃
  have := OrdClassesW.alloc_mono h₀
  have : n * keyAlloc C N tm gm nm ≤ n' * keyAlloc C N tm' gm' nm' := Nat.mul_le_mul h₀ (by omega)
  omega

end Costs

/-! ### The entries -/

section PhaseE

variable (C : MembershipCode O)

/-- The invariant of the entry loop after `j` entries. -/
def EInv (x₀ : Data (40 + bkS C)) (F Ha G6 : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data (40 + bkS C)) :
    Prop :=
  (∀ j' < j, y.mem (F + 1 + j' + j') = m₀ (Ha + 1 + j') ∧
      y.mem (F + 1 + j' + j' + 1) = m₀ (G6 + 1 + j')) ∧
    (∀ c, (c ≤ F ∨ F + 2 * j < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ u → r ≠ s → r ≠ kk → y.regs r = x₀.regs r

/-- One entry. -/
theorem ent_step {w : ℕ} {x₀ : Data (40 + bkS C)} {F Ha G6 n : ℕ} {m₀ : ℕ → ℕ}
    (hHa : Ha + 1 + n ≤ F) (hG6 : G6 + 1 + n ≤ F) (hpe : x₀.regs pe = F) (hhd : x₀.regs hd = Ha)
    (hg6 : x₀.regs g6 = G6) (hone : x₀.regs one = 1) (hfit : Fits w (F + 2 * n + 1))
    (y : Data (40 + bkS C)) (hy : EInv C x₀ F Ha G6 m₀ (y.regs kk) y) (hlt : y.regs kk < n) :
    ∃ z, ExecWithin w (entBody C) y z 13 ∧ EInv C x₀ F Ha G6 m₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ywr, yfr, yregs⟩ := hy
  have ype : y.regs pe = F := by rw [yregs pe (by simp) (by simp) (by simp) (by simp), hpe]
  have yhd : y.regs hd = Ha := by rw [yregs hd (by simp) (by simp) (by simp) (by simp), hhd]
  have yg6 : y.regs g6 = G6 := by rw [yregs g6 (by simp) (by simp) (by simp) (by simp), hg6]
  have yone : y.regs one = 1 := by rw [yregs one (by simp) (by simp) (by simp) (by simp), hone]
  have r1 : y.mem (Ha + 1 + j) = m₀ (Ha + 1 + j) := yfr _ (Or.inl (by omega))
  have r2 : y.mem (G6 + 1 + j) = m₀ (G6 + 1 + j) := yfr _ (Or.inl (by omega))
  have f1 : Fits w (Ha + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (G6 + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + j + j + 1) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold entBody
  wram_exec [yhd, yone, hj, r1, ype, yg6, r2]
  refine ⟨⟨fun j' hj' => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · obtain ⟨e₁, e₂⟩ := ywr j' hj'
      constructor
      · wram_simp; exact e₁
      · wram_simp; exact e₂
    · constructor
      · wram_simp
      · wram_simp
  · wram_simp
    exact yfr c (by omega)
  · wram_simp
    exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 4000000 in
/-- **The entries on the word RAM**: with the arrays at `hd` and `g6` (`n` cells each, below the
frontier `F`) and `n` in `i1`, the list `[(→ans[j], →s[j]) | j < n]` (`PairListAt`) at `F`. -/
theorem fe_exec {w : ℕ} (x : Data (40 + bkS C)) {F Ha G6 n : ℕ}
    (hF : x.regs frontier = F) (hone : x.regs one = 1) (hhd : x.regs hd = Ha)
    (hg6 : x.regs g6 = G6) (hi1 : x.regs i1 = n) (hHa : Ha + 1 + n ≤ F) (hG6 : G6 + 1 + n ≤ F)
    (hfit : Fits w (F + 2 * n + 1)) :
    ∃ y, ExecWithin w (feCode C) x y (n * 15 + 10) ∧ y.regs pe = F ∧
      PairListAt w y.mem F ((List.range n).map fun j => (x.mem (Ha + 1 + j), x.mem (G6 + 1 + j)))
        (F + 2 * n + 1) ∧
      y.regs frontier = F + 2 * n + 1 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ pe → r ≠ t → r ≠ u → r ≠ s → r ≠ kk →
        r ≠ frontier → y.regs r = x.regs r := by
  have f1 : Fits w (F + n + n) := hfit.of_le (by omega)
  unfold feCode
  wram_exec [hF, hi1]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁kk : z₁.regs kk = 0 := by subst hz₁; wram_simp
  have z₁low : ∀ c, c ≠ F → z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁F : z₁.mem F = n := by subst hz₁; wram_simp
  have z₁r : ∀ r : Fin (40 + bkS C), r ≠ pe → r ≠ kk → z₁.regs r = x.regs r := by
    intro r h₁ h₂; subst hz₁; wram_simp
  have hI₀ : EInv C z₁ F Ha G6 z₁.mem (z₁.regs kk) z₁ := by
    rw [z₁kk]
    exact ⟨fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl, fun r _ _ _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨z₂wr, z₂fr, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := i1) (body := entBody C) (N := n) (T := 13)
      (EInv C z₁ F Ha G6 z₁.mem)
      (fun y hy => by
        rw [hy.2.2 i1 (by simp) (by simp) (by simp) (by simp), z₁r i1 (by simp) (by simp), hi1])
      (ent_step C hHa hG6 (by subst hz₁; wram_simp) (by rw [z₁r hd (by simp) (by simp), hhd])
        (by rw [z₁r g6 (by simp) (by simp), hg6]) (by rw [z₁r one (by simp) (by simp), hone]) hfit)
      (by omega) hI₀
  rw [z₁kk, Nat.sub_zero] at hz₂
  have z₂pe : z₂.regs pe = F := by
    rw [z₂regs pe (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp
  have z₂i1 : z₂.regs i1 = n := by
    rw [z₂regs i1 (by simp) (by simp) (by simp) (by simp), z₁r i1 (by simp) (by simp), hi1]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by simp) (by simp) (by simp) (by simp), z₁r one (by simp) (by simp), hone]
  have hpl : PairListAt w z₂.mem F
      ((List.range n).map fun j => (x.mem (Ha + 1 + j), x.mem (G6 + 1 + j))) (F + 2 * n + 1) := by
    refine ⟨by simp; omega, by rw [z₂fr F (Or.inl le_rfl), z₁F]; simp, fun j hj => ?_⟩
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨e₁, e₂⟩ := z₂wr j hj
    rw [show F + 1 + 2 * j = F + 1 + j + j by omega, show F + 2 + 2 * j = F + 1 + j + j + 1 by omega,
      e₁, e₂, z₁low _ (by omega), z₁low _ (by omega)]
    exact ⟨rfl, rfl⟩
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂pe, z₂i1, z₂one]
  refine ⟨by wram_simp; exact z₂pe, by wram_simp; exact hpl, by wram_simp; omega, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp
    rw [z₂fr c (Or.inl (by omega)), z₁low c (by omega)]
  · wram_simp
    rw [z₂regs r h₂ h₃ h₄ h₅, z₁r r h₁ h₅]

end PhaseE

/-! ### The classes -/

section PhaseO

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **The ordered partition on the word RAM**: with the entries `es` at `pe` and the keys `ks` at
`hk` (each of length at most `ℓ`, `|es| = |ks|`) below the frontier `F`, the ordered partition
`(ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst)` (`PairListListAt`) at `pcl`. -/
theorem fo_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkS C)) {F ℓ : ℕ} {es : List (ℕ × ℕ)}
    {ks : List (List ℕ)} (hF : x.regs frontier = F) (he : PairListAt w x.mem (x.regs pe) es F)
    (hks : WordListListAt w x.mem (x.regs hk) ks F) (hlen : es.length = ks.length)
    (hℓ : ∀ s ∈ ks, s.length ≤ ℓ) (hfit : Fits w (F + OrdClassesW.alloc ks.length)) :
    ∃ y, ExecWithin w (foCode C) x y (OrdClassesW.time ks.length ℓ + 10) ∧ F ≤ y.regs pcl ∧
      PairListListAt w y.mem (y.regs pcl)
        ((ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst)) (y.regs frontier) ∧
      y.regs frontier ≤ F + OrdClassesW.alloc ks.length ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ pcl → r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨Pe, hPe⟩ : ∃ v, x.regs pe = v := ⟨_, rfl⟩
  obtain ⟨Hk, hHk⟩ : ∃ v, x.regs hk = v := ⟨_, rfl⟩
  rw [hPe] at he
  rw [hHk] at hks
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, do1, do2, do3, -⟩ := roles C
  unfold foCode
  wram_exec [hPe, hHk, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (OrdClassesW.exec hw (z₁.comap (obank C)) (es := es) (ks := ks) (f := F) (ℓ := ℓ)
      (by show z₁.regs oFr = F; subst hz₁; wram_simp)
      (by show PairListAt w z₁.mem (z₁.regs oPe) es F; rw [em₁]; subst hz₁; wram_simp; exact he)
      (by show WordListListAt w z₁.mem (z₁.regs oPk) ks F; rw [em₁]; subst hz₁; wram_simp
          exact hks)
      hlen hℓ hfit)
    renamed (obank_injective C) with u₁ ⟨⟨hlo₁, hcl₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (40 + bkS C), r.val < 40 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bank_ne C _ l r hr
  have hlo₁' : F ≤ u₁.regs oRes := hlo₁
  have hcl₁' : PairListListAt w u₁.mem (u₁.regs oRes)
      ((ordClasses Prod.snd (es.zip ks)).map (List.map Prod.fst)) (u₁.regs oFr) := hcl₁
  have hhi₁' : u₁.regs oFr ≤ F + OrdClassesW.alloc ks.length := hhi₁
  wram_exec
  refine ⟨by wram_simp; exact hlo₁', by wram_simp; exact hcl₁', by wram_simp; exact hhi₁',
    fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [k₁ r hr]
  subst hz₁
  wram_simp

end PhaseO

/-! ### The class records -/

section PhaseI

variable (C : MembershipCode O)

/-- The invariant of the record loop after `j` classes (`P` the array, `F₀` the first record,
`Pc` the classes). -/
def IInv (x₀ : Data (40 + bkS C)) (P F₀ Pc G7 PC : ℕ) (m₀ : ℕ → ℕ) (j : ℕ)
    (y : Data (40 + bkS C)) : Prop :=
  y.regs frontier = F₀ + 3 * j ∧
    (∀ j' < j, y.mem (P + 1 + j') = F₀ + 3 * j' ∧ y.mem (F₀ + 3 * j') = m₀ (Pc + 1 + j') ∧
      y.mem (F₀ + 3 * j' + 1) = G7 ∧ y.mem (F₀ + 3 * j' + 1 + 1) = PC) ∧
    (∀ c, (c ≤ P ∨ (P + j < c ∧ c < F₀)) → y.mem c = m₀ c) ∧
    ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ u → r ≠ s → r ≠ rr → r ≠ kk → r ≠ frontier →
      y.regs r = x₀.regs r

/-- One class record. -/
theorem rec_step {w : ℕ} {x₀ : Data (40 + bkS C)} {P F₀ Pc G7 PC nC : ℕ} {m₀ : ℕ → ℕ}
    (hPc : Pc + 1 + nC ≤ P) (hF₀ : F₀ = P + nC + 1) (hpcl : x₀.regs pcl = Pc)
    (hpin : x₀.regs pin = P) (hg7 : x₀.regs g7 = G7) (hpC : x₀.regs pC = PC)
    (hone : x₀.regs one = 1) (hfit : Fits w (F₀ + 3 * nC)) (y : Data (40 + bkS C))
    (hy : IInv C x₀ P F₀ Pc G7 PC m₀ (y.regs kk) y) (hlt : y.regs kk < nC) :
    ∃ z, ExecWithin w (recBody C) y z 14 ∧ IInv C x₀ P F₀ Pc G7 PC m₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨yfr, ywr, yfm, yregs⟩ := hy
  have ypcl : y.regs pcl = Pc := by
    rw [yregs pcl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpcl]
  have ypin : y.regs pin = P := by
    rw [yregs pin (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpin]
  have yg7 : y.regs g7 = G7 := by
    rw [yregs g7 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hg7]
  have ypC : y.regs pC = PC := by
    rw [yregs pC (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpC]
  have yone : y.regs one = 1 := by
    rw [yregs one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have r1 : y.mem (Pc + 1 + j) = m₀ (Pc + 1 + j) := yfm _ (Or.inl (by omega))
  have f1 : Fits w (Pc + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (F₀ + 3 * j + 1 + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold recBody
  wram_exec [ypcl, yone, hj, r1, yfr, yg7, ypC, ypin]
  refine ⟨⟨by wram_simp; omega, fun j' hj' => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩,
    by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := ywr j' hj'
      refine ⟨?_, ?_, ?_, ?_⟩
      · wram_simp; exact e₁
      · wram_simp; exact e₂
      · wram_simp; exact e₃
      · wram_simp; exact e₄
    · refine ⟨?_, ?_, ?_, ?_⟩
      · wram_simp
      · wram_simp
      · wram_simp
      · wram_simp
  · wram_simp
    exact yfm c (by omega)
  · wram_simp
    exact yregs r h₁ h₂ h₃ h₄ h₅ h₆

set_option maxHeartbeats 4000000 in
/-- **The class records on the word RAM**: with the classes `CL` at `pcl` (`PairListListAt`) below
the frontier `F`: the array at `F` of `|CL|` pointers to records `[→CL[k], g7, pC]`, written after
it. -/
theorem fi_exec {w : ℕ} (x : Data (40 + bkS C)) {F Pc : ℕ} {CL : List (List (ℕ × ℕ))}
    (hF : x.regs frontier = F) (hone : x.regs one = 1) (hpcl : x.regs pcl = Pc)
    (hcl : PairListListAt w x.mem Pc CL F) (hfit : Fits w (F + 1 + 4 * CL.length)) :
    ∃ y, ExecWithin w (fiCode C) x y (CL.length * 16 + 10) ∧ y.regs pin = F ∧
      y.mem F = CL.length ∧
      (∀ k < CL.length, y.mem (F + 1 + k) = F + 1 + CL.length + 3 * k ∧
        y.mem (F + 1 + CL.length + 3 * k) = x.mem (Pc + 1 + k) ∧
        y.mem (F + 1 + CL.length + 3 * k + 1) = x.regs g7 ∧
        y.mem (F + 1 + CL.length + 3 * k + 1 + 1) = x.regs pC) ∧
      y.regs frontier = F + 1 + 4 * CL.length ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ nc → r ≠ pin → r ≠ t → r ≠ u → r ≠ s → r ≠ rr →
        r ≠ kk → r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨nC, hnC⟩ : ∃ v, CL.length = v := ⟨_, rfl⟩
  rw [hnC] at hfit ⊢
  have hPcf := hcl.1
  rw [hnC] at hPcf
  have hlenC : x.mem Pc = nC := by rw [hcl.2.1, hnC]
  have f1 : Fits w (F + nC) := hfit.of_le (by omega)
  unfold fiCode
  wram_exec [hpcl, hlenC, hF, hone]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁kk : z₁.regs kk = 0 := by subst hz₁; wram_simp
  have z₁low : ∀ c, c ≠ F → z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁F : z₁.mem F = nC := by subst hz₁; wram_simp
  have z₁r : ∀ r : Fin (40 + bkS C), r ≠ nc → r ≠ pin → r ≠ t → r ≠ frontier → r ≠ kk →
      z₁.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅; subst hz₁; wram_simp
  have z₁fr : z₁.regs frontier = F + nC + 1 := by subst hz₁; wram_simp
  have z₁nc : z₁.regs nc = nC := by subst hz₁; wram_simp
  have hI₀ : IInv C z₁ F (F + nC + 1) Pc (x.regs g7) (x.regs pC) z₁.mem (z₁.regs kk) z₁ := by
    rw [z₁kk]
    exact ⟨by rw [z₁fr], fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl,
      fun r _ _ _ _ _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨z₂fr, z₂wr, z₂fm, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := nc) (body := recBody C) (N := nC) (T := 14)
      (IInv C z₁ F (F + nC + 1) Pc (x.regs g7) (x.regs pC) z₁.mem)
      (fun y hy => by
        rw [hy.2.2.2 nc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), z₁nc])
      (rec_step C (by omega) rfl (by rw [z₁r pcl (by simp) (by simp) (by simp) (by simp) (by simp),
          hpcl]) (by subst hz₁; wram_simp)
        (by rw [z₁r g7 (by simp) (by simp) (by simp) (by simp) (by simp)])
        (by rw [z₁r pC (by simp) (by simp) (by simp) (by simp) (by simp)])
        (by rw [z₁r one (by simp) (by simp) (by simp) (by simp) (by simp), hone])
        (hfit.of_le (by omega)))
      (by omega) hI₀
  rw [z₁kk, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ⟨by omega, ?_, ?_, fun k hk => ?_, by rw [z₂fr]; omega,
    fun c hc => ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · rw [z₂regs pin (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₁; wram_simp
  · rw [z₂fm F (Or.inl le_rfl), z₁F]
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := z₂wr k hk
    refine ⟨by rw [e₁]; omega, ?_, ?_, ?_⟩
    · rw [show F + 1 + nC + 3 * k = F + nC + 1 + 3 * k by omega, e₂, z₁low _ (by omega)]
    · rw [show F + 1 + nC + 3 * k + 1 = F + nC + 1 + 3 * k + 1 by omega, e₃]
    · rw [show F + 1 + nC + 3 * k + 1 + 1 = F + nC + 1 + 3 * k + 1 + 1 by omega, e₄]
  · rw [z₂fm c (Or.inl (by omega)), z₁low c (by omega)]
  · rw [z₂regs r h₃ h₄ h₅ h₆ h₇ h₈, z₁r r h₁ h₂ h₃ h₈ h₇]

end PhaseI

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
