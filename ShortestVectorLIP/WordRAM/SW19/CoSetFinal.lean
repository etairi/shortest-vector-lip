import ShortestVectorLIP.WordRAM.SW19.CoSetCollect

/-!
# [SW19, Lemma 15] on the word RAM: the finals of the collections of CL_Set, part 1 (M9, W5)

After the last bundle answer of the cases `1 < s < t` (`eqMix`, kind `4`) and "some `A_{i,1}`
differ" (`ne`, kind `5`), CL_Set orders the bundles by the canonical forms `(Lᵢ, …)^{Πᵢ}` of their
instances under their answers and continues with an iterated instance on the classes
(`setEqFin`, `setNeFin` of `WordRAM/SW19/CoSet.lean`). This file fixes the Level-F form shared by
both finals and writes their first three phases. It proves no numbered statement of [SW19] or of the
paper.

## Level F

* `CoSet.entKey O e`: the canonical form `cform (ser O) (setEmb y) Π` of an entry `e = (y, Π, s)`
  (bundle instance, answer, second item); `CoSet.finInsts O mkI ents`: the class instances
  `mkI [(Π, s) | (y, Π, s) ∈ cl]` of the ordered partition of the entries by `entKey`;
  `CoSet.bundleKeys O ys ans`: the keys in the order of the bundles.
* `classes_zip_keys`, `finInsts_eq_zip`: the ordered partition of stored entries by stored keys
  (`OrdClassesW`) and the class instances are images of one ordered partition.
* `CoSet.instMax g ys`: the largest value of `g` on the bundle instances (the cost parameters).

## The phases (register file of `CollectResumeW`)

* `faCode`: the chain of the answers reversed into the array `ans` (`fa_exec`);
* `fkCode`: for each bundle `j`, `(ys[j])^{ans[j].1}` (`SetEmbW`), its key (`SerW`), a chain cell of
  the keys (`fk_exec`, invariant `KInv`, step `key_step`); no region is reserved while `SerW` runs;
* `frCode`: the chain of the keys reversed into an array (`fr_exec`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### Level F -/

section LevelF

variable {N : ℕ} {α β γ I : Type}

/-- **The key of an entry** `(y, Π, s)` of a collection: the canonical form `y^{Π}`. -/
def entKey (O : MembershipOracle) (e : SetInst N × LCoset N × β) : List ℕ :=
  cform (ser O) (setEmb e.1) e.2.1

/-- **The class instances of a collection**: the ordered partition of the entries `(y, Π, s)` by
their keys, each class `cl` giving the instance `mkI [(Π, s) | (y, Π, s) ∈ cl]`. -/
def finInsts (O : MembershipOracle) (mkI : List (LCoset N × β) → I)
    (ents : List (SetInst N × LCoset N × β)) : List I :=
  (ordClasses (entKey O) ents).map fun cl => mkI (cl.map fun e => (e.2.1, e.2.2))

/-- The keys of the bundles `ys` under their answers `ans`, in order. -/
def bundleKeys (O : MembershipOracle) (ys : List (SetInst N)) (ans : List (LCoset N)) :
    List (List ℕ) :=
  (ys.zip ans).map fun e => cform (ser O) (setEmb e.1) e.2

/-- The keys of the entries are the keys of the bundles. -/
theorem map_entKey_zip (O : MembershipOracle) :
    ∀ (ys : List (SetInst N)) (ans : List (LCoset N)) (ss : List β), ans.length ≤ ss.length →
      (ys.zip (ans.zip ss)).map (entKey O) = bundleKeys O ys ans
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], h => by simp at h
  | y :: ys, a :: ans, s :: ss, h => by
    simp only [List.length_cons] at h
    rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, map_entKey_zip O ys ans ss (by omega)]
    rfl

/-- The length of the keys of the bundles. -/
theorem length_bundleKeys (O : MembershipOracle) (ys : List (SetInst N)) (ans : List (LCoset N)) :
    (bundleKeys O ys ans).length = min ys.length ans.length := by
  rw [bundleKeys, List.length_map, List.length_zip]

/-- The key of bundle `j`. -/
theorem getElem_bundleKeys (O : MembershipOracle) (ys : List (SetInst N)) (ans : List (LCoset N))
    {j : ℕ} (hj : j < (bundleKeys O ys ans).length) :
    (bundleKeys O ys ans)[j] =
      ser O (CanonTransporter.relabelObj (ans[j]'(by rw [length_bundleKeys] at hj; omega)).1
        (setEmb (ys[j]'(by rw [length_bundleKeys] at hj; omega)))) := by
  simp only [bundleKeys, List.getElem_map, List.getElem_zip]
  rfl

/-- **Stored entries ordered by stored keys**: the ordered partition of the pairs (entry, key) by
the key, read on the entries, is the ordered partition of the pairs (entry, item) by the key of the
item, read on the entries. -/
theorem classes_zip_keys (es : List α) (ents : List γ) (key : γ → List ℕ) :
    (ordClasses Prod.snd (es.zip (ents.map key))).map (List.map Prod.fst) =
      (ordClasses (key ∘ Prod.snd) (es.zip ents)).map (List.map Prod.fst) := by
  rw [List.zip_map_right, ordClasses_map, List.map_map]
  refine List.map_congr_left fun cl _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

/-- **The class instances as an image of the ordered partition of the pairs**
(stored entry, entry). -/
theorem finInsts_eq_zip (O : MembershipOracle) (mkI : List (LCoset N × β) → I) (es : List α)
    (ents : List (SetInst N × LCoset N × β)) (h : ents.length ≤ es.length) :
    finInsts O mkI ents = (ordClasses (entKey O ∘ Prod.snd) (es.zip ents)).map
      fun cl => mkI (cl.map fun p => (p.2.2.1, p.2.2.2)) := by
  have e : ents = (es.zip ents).map Prod.snd := (List.map_snd_zip h).symm
  rw [finInsts]
  conv_lhs => rw [e]
  rw [ordClasses_map, List.map_map]
  refine List.map_congr_left fun cl _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

/-- The number of class instances is at most the number of entries. -/
theorem length_finInsts_le (O : MembershipOracle) (mkI : List (LCoset N × β) → I)
    (ents : List (SetInst N × LCoset N × β)) : (finInsts O mkI ents).length ≤ ents.length := by
  rw [finInsts, List.length_map]
  exact length_ordClasses_le _ _

/-- **The largest value** of `g` on the bundle instances `ys` (`0` for none). -/
def instMax (g : SetInst N → ℕ) (ys : List (SetInst N)) : ℕ :=
  (ys.map g).foldr max 0

theorem le_instMax {g : SetInst N → ℕ} : ∀ {ys : List (SetInst N)} {y : SetInst N}, y ∈ ys →
    g y ≤ instMax g ys
  | _ :: ys, y, hy => by
    rw [instMax, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_max_left _ _
    · exact (le_instMax hy).trans (le_max_right _ _)

end LevelF

namespace CollectResumeW

variable {O : MembershipOracle}

/-! ### Programs -/

section Program

variable (C : MembershipCode O)

/-- **The answers in order**: the chain of the answers (`i1` cells at `nch`) reversed into the
array at `hd`. -/
def faCode : Code .standard (40 + bkS C) := ram[
  hd ← frontier; *hd ← i1; dst ← hd + i1; cur ← nch; k ← #0; ⟪revLoop C⟫;
  t ← hd + i1; frontier ← t + one ]

/-- One bundle: `(ys[kk])^{ans[kk].1}` (`SetEmbW`), its key (`SerW`), a chain cell of the keys. -/
def keyBody : Code .standard (40 + bkS C) := ram[
  t ← pbs + one; t ← t + kk; ePx ← *t;
  t ← hd + one; t ← t + kk; t ← *t; t ← t + one; ePp ← *t;
  eFr ← frontier; ⟪embCode C⟫; kap ← eRes; frontier ← eFr;
  sPtr ← kap; sFr ← frontier; sBeta ← beta; sHalf ← half; ⟪serCode C⟫; kap ← sPtr;
  frontier ← sFr;
  u ← frontier; *u ← kap; t ← u + one; *t ← kch; kch ← u; frontier ← t + one; kk ← kk + one ]

/-- All bundles. -/
def keyLoop : Code .standard (40 + bkS C) := .loop (.lt kk i1) (keyBody C)

/-- **The keys of the bundles**, as a chain (most recent first). -/
def fkCode : Code .standard (40 + bkS C) := ram[ kch ← #0; kk ← #0; ⟪keyLoop C⟫ ]

/-- **The keys in order**: the chain of the keys reversed into the array at `hk`. -/
def frCode : Code .standard (40 + bkS C) := ram[
  hk ← frontier; *hk ← i1; dst ← hk + i1; cur ← kch; k ← #0; ⟪revLoop C⟫;
  t ← hk + i1; frontier ← t + one ]

end Program

/-! ### Costs of the keys -/

/-- The instruction allowance of one bundle (degree `N`, at most `tm` pairs and `gm` generators
per instance, objects of size at most `nm`). -/
def keyTime (C : MembershipCode O) (N tm gm nm : ℕ) : ℕ :=
  SetEmbW.time N tm gm + SerW.time C N nm + 30

/-- The cells of one bundle. -/
def keyAlloc (C : MembershipCode O) (N tm gm nm : ℕ) : ℕ :=
  SetEmbW.alloc N tm gm + SerW.alloc C N nm + 2

theorem keyTime_mono (C : MembershipCode O) (N : ℕ) {tm tm' gm gm' nm nm' : ℕ} (h₁ : tm ≤ tm')
    (h₂ : gm ≤ gm') (h₃ : nm ≤ nm') : keyTime C N tm gm nm ≤ keyTime C N tm' gm' nm' := by
  unfold keyTime
  have := SetEmbW.time_mono (le_refl N) h₁ h₂
  have := SerW.time_mono C N h₃
  omega

theorem keyAlloc_mono (C : MembershipCode O) (N : ℕ) {tm tm' gm gm' nm nm' : ℕ} (h₁ : tm ≤ tm')
    (h₂ : gm ≤ gm') (h₃ : nm ≤ nm') : keyAlloc C N tm gm nm ≤ keyAlloc C N tm' gm' nm' := by
  unfold keyAlloc
  have := SetEmbW.alloc_mono (le_refl N) h₁ h₂
  have := SerW.alloc_mono C N h₃
  omega

/-! ### The answers in order -/

section PhaseA

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **The answers in order on the word RAM**: the chain of `l` at `nch` (`|l|` in `i1`) reversed into
the array `l.reverse` at the frontier `F`. -/
theorem fa_exec {w : ℕ} (x : Data (40 + bkS C)) {F M : ℕ} {l : List (LCoset M)}
    (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hch : MatchChainAt w x.mem (x.regs nch) l F) (hi1 : x.regs i1 = l.length)
    (hfit : Fits w (F + l.length + 1)) :
    ∃ y, ExecWithin w (faCode C) x y (l.length * 8 + 10) ∧ y.regs hd = F ∧
      LCosetListAt w y.mem F l.reverse (F + l.length + 1) ∧ y.regs frontier = F + l.length + 1 ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ hd → r ≠ t → r ≠ dst → r ≠ cur → r ≠ k →
        r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨Ch, hCh⟩ : ∃ v, x.regs nch = v := ⟨_, rfl⟩
  rw [hCh] at hch
  obtain ⟨Nc, hNc⟩ : ∃ v, l.length = v := ⟨_, rfl⟩
  rw [hNc] at hi1 hfit ⊢
  have f1 : Fits w (F + Nc) := hfit.of_le (by omega)
  unfold faCode
  wram_exec [hF, hi1, hCh]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁low : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁F : z₁.mem F = Nc := by subst hz₁; wram_simp
  have hch₁ : MatchChainAt w z₁.mem Ch l F := hch.mono_mem z₁low
  have hcells : ∀ j < Nc, chainCell z₁.mem Ch j + 1 < F :=
    fun j hj => (MatchChainAt.cell hch₁ j (by omega)).1
  obtain ⟨z₂, hz₂, z₂wr, z₂fr, z₂regs⟩ :=
    rev_exec C z₁ (F := F) (Ch := Ch) (Nc := Nc) hcells (by subst hz₁; wram_simp [hone])
      (by subst hz₁; wram_simp) (by subst hz₁; wram_simp) (by subst hz₁; wram_simp)
      (by subst hz₁; wram_simp [hi1]) hfit
  have hlist : LCosetListAt w z₂.mem F l.reverse (F + Nc + 1) :=
    lcosetList_of_rev hch₁ hNc z₂wr (fun c hc => z₂fr c (by omega))
      (by rw [z₂fr F (Or.inl le_rfl), z₁F])
  have z₂hd : z₂.regs hd = F := by
    rw [z₂regs hd (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp
  have z₂i1 : z₂.regs i1 = Nc := by
    rw [z₂regs i1 (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hi1]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hone]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂hd, z₂i1, z₂one]
  refine ⟨by wram_simp; exact z₂hd, by wram_simp; exact hlist, by wram_simp, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp
    rw [z₂fr c (Or.inl (by omega)), z₁low c hc]
  · wram_simp
    rw [z₂regs r h₂ h₃ h₄ h₅]
    subst hz₁
    wram_simp

end PhaseA

/-! ### The keys -/

section PhaseK

variable (C : MembershipCode O)

/-- The invariant of the key loop after `j` bundles (`x₀` the state before the loop, `F₀` the
frontier then, `E` the cells of one bundle, `m₀` the memory below `F₀`). -/
def KInv (w : ℕ) (x₀ : Data (40 + bkS C)) (F₀ E : ℕ) (keys : List (List ℕ)) (m₀ : ℕ → ℕ)
    (j : ℕ) (y : Data (40 + bkS C)) : Prop :=
  (∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ t → r ≠ u → r ≠ kap → r ≠ kch → r ≠ kk →
      r ≠ frontier → y.regs r = x₀.regs r) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * E ∧
    KeyChainAt w y.mem (y.regs kch) (keys.take j).reverse (y.regs frontier) ∧
    ∀ c < F₀, y.mem c = m₀ c

set_option maxHeartbeats 8000000 in
/-- **One bundle of the key loop.** -/
theorem key_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data (40 + bkS C)} {F₀ Ya Ha N n tm gm nm : ℕ}
    {m₀ : ℕ → ℕ} {ys : List (SetInst N)} {ans : List (LCoset N)}
    (hys : SetInstListAt w m₀ Ya ys F₀) (hans : LCosetListAt w m₀ Ha ans F₀)
    (hyl : ys.length = n) (hal : ans.length = n)
    (htm : ∀ y ∈ ys, y.L.length ≤ tm) (hgm : ∀ y ∈ ys, setGens y.L ≤ gm)
    (hnm : ∀ y ∈ ys, Keys.objSize (setEmb y) ≤ nm)
    (hpbs : x₀.regs pbs = Ya) (hhd : x₀.regs hd = Ha) (hone : x₀.regs one = 1)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hfit : Fits w (F₀ + n * keyAlloc C N tm gm nm)) (y : Data (40 + bkS C))
    (hy : KInv C w x₀ F₀ (keyAlloc C N tm gm nm) (bundleKeys O ys ans) m₀ (y.regs kk) y)
    (hlt : y.regs kk < n) :
    ∃ z, ExecWithin w (keyBody C) y z (keyTime C N tm gm nm) ∧
      KInv C w x₀ F₀ (keyAlloc C N tm gm nm) (bundleKeys O ys ans) m₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨yregs, ylo, yhi, ych, ylow⟩ := hy
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ v, y.regs kch = v := ⟨_, rfl⟩
  rw [hF] at ylo yhi ych
  rw [hCh] at ych
  have ypbs : y.regs pbs = Ya := by
    rw [yregs pbs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpbs]
  have yhd : y.regs hd = Ha := by
    rw [yregs hd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhd]
  have yone : y.regs one = 1 := by
    rw [yregs one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ybeta : y.regs beta = radix w := by
    rw [yregs beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by
    rw [yregs half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have hYf := hys.1
  have hAf := hans.1
  have hjy : j < ys.length := by omega
  have hja : j < ans.length := by omega
  have hyj := hys.2.2 j hjy
  have haj := hans.2.2 j hja
  obtain ⟨Yj, hYj⟩ : ∃ v, m₀ (Ya + 1 + j) = v := ⟨_, rfl⟩
  obtain ⟨Aj, hAj⟩ : ∃ v, m₀ (Ha + 1 + j) = v := ⟨_, rfl⟩
  rw [hYj] at hyj
  rw [hAj] at haj
  have hAjf := haj.1
  have hperm := haj.rep
  obtain ⟨Rj, hRj⟩ : ∃ v, m₀ (Aj + 1) = v := ⟨_, rfl⟩
  rw [hRj] at hperm
  have yYj : y.mem (Ya + 1 + j) = Yj := by rw [ylow _ (by omega), hYj]
  have yAj : y.mem (Ha + 1 + j) = Aj := by rw [ylow _ (by omega), hAj]
  have yRj : y.mem (Aj + 1) = Rj := by rw [ylow _ (by omega), hRj]
  have hmem : ys[j] ∈ ys := List.getElem_mem hjy
  have hsz : Keys.objSize (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j])) =
      Keys.objSize (setEmb ys[j]) := objSize_relabelObj _ _
  have hEj : SetEmbW.alloc N ys[j].L.length (setGens ys[j].L) +
      SerW.alloc C N (Keys.objSize (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j]))) + 2 ≤
      keyAlloc C N tm gm nm := by
    rw [hsz]
    unfold keyAlloc
    have := SetEmbW.alloc_mono (le_refl N) (htm _ hmem) (hgm _ hmem)
    have := SerW.alloc_mono C N (hnm _ hmem)
    omega
  have hTj : SetEmbW.time N ys[j].L.length (setGens ys[j].L) +
      SerW.time C N (Keys.objSize (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j]))) + 30 ≤
      keyTime C N tm gm nm := by
    rw [hsz]
    unfold keyTime
    have := SetEmbW.time_mono (le_refl N) (htm _ hmem) (hgm _ hmem)
    have := SerW.time_mono C N (hnm _ hmem)
    omega
  have hjE : (j + 1) * keyAlloc C N tm gm nm = j * keyAlloc C N tm gm nm +
      keyAlloc C N tm gm nm := by ring
  have hjK : (j + 1) * keyAlloc C N tm gm nm ≤ n * keyAlloc C N tm gm nm :=
    Nat.mul_le_mul_right _ (by omega)
  have f1 : Fits w (Ya + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (Ha + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (Aj + 1) := hfit.of_le (by omega)
  obtain ⟨de1, de2, de3, ds1, ds2, ds3, ds4, ds5, ds6, -⟩ :=
    (roles C).2.2.2
  unfold keyBody
  wram_exec [ypbs, yone, hj, yYj, yhd, yAj, yRj, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (SetEmbW.exec (z₁.comap (ebank C)) (N := N) (f := F) (xi := ys[j]) (π := ans[j].1)
      (by show z₁.regs eFr = F; subst hz₁; wram_simp)
      (by show SetInstAt w z₁.mem (z₁.regs ePx) ys[j] F
          have e : z₁.regs ePx = Yj := by subst hz₁; wram_simp
          rw [e, em₁]; exact (hyj.mono_mem ylow).mono ylo)
      (by show PermAt w z₁.mem (z₁.regs ePp) ans[j].1 F
          have e : z₁.regs ePp = Rj := by subst hz₁; wram_simp
          rw [e, em₁]; exact (hperm.mono_mem ylow).mono ylo)
      (hfit.of_le (by omega)))
    renamed (ebank_injective C) with u₁ ⟨⟨hX₁, hres₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (40 + bkS C), r.val < 40 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bank_ne C _ l r hr
  have hX₁' : HFObjAt w u₁.mem (u₁.regs eRes)
      (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j])) (u₁.regs eFr) := hX₁
  have hres₁' : F ≤ u₁.regs eRes := hres₁
  have hhi₁' : u₁.regs eFr ≤ F + SetEmbW.alloc N ys[j].L.length (setGens ys[j].L) := hhi₁
  have u₁low : ∀ c < F, u₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  obtain ⟨X, hX⟩ : ∃ v, u₁.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs eFr = v := ⟨_, rfl⟩
  rw [hX, hF₁] at hX₁'
  rw [hX] at hres₁'
  rw [hF₁] at hhi₁'
  have hXF := hfObjAt_lt hX₁'
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [ybeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [yhalf]
  wram_exec [hX, hF₁, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (SerW.exec C hw (z₂.comap (BranchResumeW.sbank C setObjW)) (N := N) (f := F₁)
      (X := CanonTransporter.relabelObj ans[j].1 (setEmb ys[j]))
      (by show z₂.regs sFr = F₁; subst hz₂; wram_simp)
      (by show HFObjAt w z₂.mem (z₂.regs sPtr) _ F₁
          rw [em₂]; subst hz₂; wram_simp; exact hX₁')
      (by show z₂.regs sBeta = radix w; subst hz₂; wram_simp)
      (by show z₂.regs sHalf = w / 2; subst hz₂; wram_simp)
      (hfit.of_le (by omega)))
    renamed (BranchResumeW.sbank_injective C setObjW) with u₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -⟩,
      hframe₂⟩
  have k₂ : ∀ r : Fin (40 + bkS C), r.val < 40 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun l => BranchResumeW.sbank_ne C setObjW l r hr
  have hK₂' : WordListAt w u₂.mem (u₂.regs sPtr)
      (ser O (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j]))) (u₂.regs sFr) := hK₂
  have hlo₂' : F₁ ≤ u₂.regs sFr := hlo₂
  have hhi₂' : u₂.regs sFr ≤ F₁ + SerW.alloc C N
      (Keys.objSize (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j]))) := hhi₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  obtain ⟨K, hK⟩ : ∃ v, u₂.regs sPtr = v := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ v, u₂.regs sFr = v := ⟨_, rfl⟩
  rw [hK, hU] at hK₂'
  rw [hU] at hlo₂' hhi₂'
  have u₂kch : u₂.regs kch = Ch := by
    rw [k₂ kch (by simp)]; subst hz₂; wram_simp; rw [k₁ kch (by simp)]; subst hz₁
    wram_simp [hCh]
  have u₂one : u₂.regs one = 1 := by
    rw [k₂ one (by simp)]; subst hz₂; wram_simp; rw [k₁ one (by simp)]; subst hz₁
    wram_simp [yone]
  have u₂kk : u₂.regs kk = j := by
    rw [k₂ kk (by simp)]; subst hz₂; wram_simp; rw [k₁ kk (by simp)]; subst hz₁
    wram_simp [hj]
  have hlenK : j < (bundleKeys O ys ans).length := by rw [length_bundleKeys]; omega
  have hkey : (bundleKeys O ys ans)[j] =
      ser O (CanonTransporter.relabelObj ans[j].1 (setEmb ys[j])) :=
    getElem_bundleKeys O ys ans hlenK
  have hlist : ((bundleKeys O ys ans).take (j + 1)).reverse =
      (bundleKeys O ys ans)[j] :: ((bundleKeys O ys ans).take j).reverse := by
    rw [List.take_succ_eq_append_getElem hlenK, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  have hlowU : ∀ c < F, u₂.mem c = y.mem c := fun c hc => by
    rw [u₂low c (by omega), u₁low c hc]
  have f5 : Fits w (U + 1) := hfit.of_le (by omega)
  have f6 : Fits w (U + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (j + 1) := hfit.of_le (by omega)
  have hKU : K < U := by have := hK₂'.1; omega
  wram_exec [hK, hU, u₂kch, u₂one, u₂kk]
  refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp; omega, by wram_simp; omega, ?_,
    fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₂ r hr]
    subst hz₂
    wram_simp
    rw [k₁ r hr]
    subst hz₁
    wram_simp
    exact yregs r hr h₁ h₂ h₃ h₄ h₅ h₆
  · rw [hlist]
    refine ⟨by wram_simp; omega, ?_, ?_⟩
    · wram_simp
      rw [hkey]
      exact (hK₂'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (ych.mono_mem fun c hc => by sw19co_upd; rw [hlowU c hc]).mono (by omega)
  · wram_simp
    rw [hlowU c (by omega), ylow c hc]

set_option maxHeartbeats 4000000 in
/-- **The keys of the bundles on the word RAM.** With the bundle instances `ys` at `pbs`
(`SetInstListAt`), the answers `ans` at `hd` (`LCosetListAt`), `|ys| = |ans| = n` in `i1`, below the
frontier `F`, and the bounds `tm`, `gm`, `nm` on the pairs, generators and object sizes of the
instances: the chain of the keys `bundleKeys O ys ans` (most recent first) at `kch`, within
`n (keyTime + 2) + 4` instructions and `n · keyAlloc` cells. -/
theorem fk_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkS C)) {F Ya Ha N n tm gm nm : ℕ}
    {ys : List (SetInst N)} {ans : List (LCoset N)}
    (hF : x.regs frontier = F) (hpbs : x.regs pbs = Ya) (hys : SetInstListAt w x.mem Ya ys F)
    (hhd : x.regs hd = Ha) (hans : LCosetListAt w x.mem Ha ans F)
    (hyl : ys.length = n) (hal : ans.length = n) (hi1 : x.regs i1 = n)
    (hone : x.regs one = 1) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (htm : ∀ y ∈ ys, y.L.length ≤ tm) (hgm : ∀ y ∈ ys, setGens y.L ≤ gm)
    (hnm : ∀ y ∈ ys, Keys.objSize (setEmb y) ≤ nm)
    (hfit : Fits w (F + n * keyAlloc C N tm gm nm)) :
    ∃ y, ExecWithin w (fkCode C) x y (n * (keyTime C N tm gm nm + 2) + 4) ∧
      KeyChainAt w y.mem (y.regs kch) (bundleKeys O ys ans).reverse (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + n * keyAlloc C N tm gm nm ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ t → r ≠ u → r ≠ kap → r ≠ kch → r ≠ kk →
        r ≠ frontier → y.regs r = x.regs r := by
  unfold fkCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have z₁kk : z₁.regs kk = 0 := by subst hz₁; wram_simp
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin (40 + bkS C), r ≠ kch → r ≠ kk → z₁.regs r = x.regs r := by
    intro r h₁ h₂; subst hz₁; wram_simp
  have hI₀ : KInv C w z₁ F (keyAlloc C N tm gm nm) (bundleKeys O ys ans) x.mem (z₁.regs kk) z₁ := by
    rw [z₁kk]
    refine ⟨fun r _ _ _ _ _ _ _ => rfl, by rw [z₁r frontier (by simp) (by simp), hF],
      by rw [z₁r frontier (by simp) (by simp), hF]; omega, trivial, fun c _ => by rw [em₁]⟩
  have hlenK : (bundleKeys O ys ans).length = n := by rw [length_bundleKeys]; omega
  obtain ⟨z₂, hz₂, ⟨z₂regs, z₂lo, z₂hi, z₂ch, z₂low⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := i1) (body := keyBody C) (N := n)
      (T := keyTime C N tm gm nm)
      (KInv C w z₁ F (keyAlloc C N tm gm nm) (bundleKeys O ys ans) x.mem)
      (fun y hy => by
        rw [hy.1 i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          z₁r i1 (by simp) (by simp), hi1])
      (key_step C hw hys hans hyl hal htm hgm hnm
        (by rw [z₁r pbs (by simp) (by simp), hpbs]) (by rw [z₁r hd (by simp) (by simp), hhd])
        (by rw [z₁r one (by simp) (by simp), hone]) (by rw [z₁r beta (by simp) (by simp), hbeta])
        (by rw [z₁r half (by simp) (by simp), hhalf]) hfit)
      (by omega) hI₀
  rw [z₁kk, Nat.sub_zero] at hz₂
  rw [List.take_of_length_le (by omega)] at z₂ch
  refine WP.of_execWithin hz₂ ⟨by omega, z₂ch, z₂lo, z₂hi, z₂low, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  rw [z₂regs r hr h₁ h₂ h₃ h₄ h₅ h₆, z₁r r h₄ h₅]

end PhaseK

/-! ### The keys in order -/

section PhaseR2

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **The keys in order on the word RAM**: the chain of `l` at `kch` (`|l|` in `i1`) reversed into
the array `l.reverse` at the frontier `F`. -/
theorem fr_exec {w : ℕ} (x : Data (40 + bkS C)) {F : ℕ} {l : List (List ℕ)}
    (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hch : KeyChainAt w x.mem (x.regs kch) l F) (hi1 : x.regs i1 = l.length)
    (hfit : Fits w (F + l.length + 1)) :
    ∃ y, ExecWithin w (frCode C) x y (l.length * 8 + 10) ∧ y.regs hk = F ∧
      WordListListAt w y.mem F l.reverse (F + l.length + 1) ∧ y.regs frontier = F + l.length + 1 ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ hk → r ≠ t → r ≠ dst → r ≠ cur → r ≠ k →
        r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨Ch, hCh⟩ : ∃ v, x.regs kch = v := ⟨_, rfl⟩
  rw [hCh] at hch
  obtain ⟨Nc, hNc⟩ : ∃ v, l.length = v := ⟨_, rfl⟩
  rw [hNc] at hi1 hfit ⊢
  have f1 : Fits w (F + Nc) := hfit.of_le (by omega)
  unfold frCode
  wram_exec [hF, hi1, hCh]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁low : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁F : z₁.mem F = Nc := by subst hz₁; wram_simp
  have hch₁ : KeyChainAt w z₁.mem Ch l F := hch.mono_mem z₁low
  have hcells : ∀ j < Nc, chainCell z₁.mem Ch j + 1 < F :=
    fun j hj => (KeyChainAt.cell hch₁ j (by omega)).1
  obtain ⟨z₂, hz₂, z₂wr, z₂fr, z₂regs⟩ :=
    rev_exec C z₁ (F := F) (Ch := Ch) (Nc := Nc) hcells (by subst hz₁; wram_simp [hone])
      (by subst hz₁; wram_simp) (by subst hz₁; wram_simp) (by subst hz₁; wram_simp)
      (by subst hz₁; wram_simp [hi1]) hfit
  have hlist : WordListListAt w z₂.mem F l.reverse (F + Nc + 1) :=
    wordListList_of_rev hch₁ hNc z₂wr (fun c hc => z₂fr c (by omega))
      (by rw [z₂fr F (Or.inl le_rfl), z₁F])
  have z₂hk : z₂.regs hk = F := by
    rw [z₂regs hk (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp
  have z₂i1 : z₂.regs i1 = Nc := by
    rw [z₂regs i1 (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hi1]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hone]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂hk, z₂i1, z₂one]
  refine ⟨by wram_simp; exact z₂hk, by wram_simp; exact hlist, by wram_simp, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp
    rw [z₂fr c (Or.inl (by omega)), z₁low c hc]
  · wram_simp
    rw [z₂regs r h₂ h₃ h₄ h₅]
    subst hz₁
    wram_simp

end PhaseR2

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
