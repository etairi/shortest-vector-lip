import ShortestVectorLIP.WordRAM.SW19.CoSetFinal3

/-!
# [SW19, Lemma 15] on the word RAM: the finals of the collections of CL_Set, part 4 (M9, W5)

The two finals of the collections of CL_Set: `final4` (case `1 < s < t`, `setEqFin`) and `final5`
(case "some `A_{i,1}` differ", `setNeFin`), from the shared part `finPre`
(`WordRAM/SW19/CoSetFinal3.lean`) and the first item of the iterated instance on the classes
(`IterStepW`). It proves no numbered statement of [SW19] or of the paper.

## Level F

* `eqClassInstsOf_eq_finInsts`: the instances `eqClassInstsOf O x bs ans` of the case `1 < s < t`
  are `finInsts` of the entries `(eqBundleInst x b, Π_b, eqGamma x b)` with the records
  `⟨cl, A₁, C⟩`;
* `neHyperInstsOf_eq_finInsts`: the CL_Hyper instances `neHyperInstsOf O x bs ans` are `finInsts` of
  the entries `(neInst x b, Π_b, minOrbit (firstPair b).2 A)` with the records `⟨cl, V⟩`.

## Programs

* `stepCall rk kd`: `IterStepW` at index `0` on the class instances (`step_exec`);
* `univCode`: the set `V` of all vertices (`univ_exec`);
* `final4`: the parameter `C` and `Δρ` from the request record, `finPre`, `stepCall 4 1`;
  **`final4_exec`**: the outcome record of `setEqFin O x D bs l.reverse`;
* `final5`: `Δρ`, `V` (the second cell of the records), `finPre`, `stepCall 3 2`;
  **`final5_exec`**: the outcome record of `setNeFin O x D bs l.reverse`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- Zipping three lists, two of them images of the first. -/
theorem zip_map_triple {α γ δ ε : Type} (f : α → γ) (g : α → ε) :
    ∀ (bs : List α) (ans : List δ),
      (bs.zip ans).map (fun e => (f e.1, e.2, g e.1)) = (bs.map f).zip (ans.zip (bs.map g))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, a :: ans => by
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.map_cons, List.zip_cons_cons,
      List.zip_cons_cons, zip_map_triple f g bs ans]

/-- **The instances of the case `1 < s < t` as class instances of a collection.** -/
theorem eqClassInstsOf_eq_finInsts (O : MembershipOracle) (x : SetInst N)
    (bs : List (List (LCoset N × LCoset N))) (ans : List (LCoset N)) :
    eqClassInstsOf O x bs ans =
      finInsts O (fun K => (⟨K, eqA1 minOrbit x, x.C⟩ : SetInst N))
        ((bs.map (eqBundleInst minOrbit x)).zip
          (ans.zip (bs.map (eqGamma minOrbit (liftRestr O) x)))) := by
  rw [← zip_map_triple, finInsts, ordClasses_map, List.map_map, eqClassInstsOf]
  refine List.map_congr_left fun cl _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- **The CL_Hyper instances of the case "some `A_{i,1}` differ" as class instances of a
collection.** -/
theorem neHyperInstsOf_eq_finInsts (O : MembershipOracle) (x : SetInst N)
    (bs : List (List (LCoset N × LCoset N))) (ans : List (LCoset N)) :
    neHyperInstsOf O x bs ans =
      finInsts O (fun K => (⟨K, Finset.univ⟩ : HyperInst N))
        ((bs.map (neInst x)).zip (ans.zip (bs.map fun b => minOrbit (firstPair b).2 x.A))) := by
  rw [← zip_map_triple, finInsts, ordClasses_map, List.map_map, neHyperInstsOf]
  refine List.map_congr_left fun cl _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

end LevelF


namespace CollectResumeW

variable {O : MembershipOracle}

/-! ### Programs -/

section Program

variable (C : MembershipCode O)

/-- **The first item of the iterated instance on the classes**: `IterStepW rk kd` at index `0` on the
array at `pin`, with `N` and `Δρ`. -/
def stepCall (rk kd : ℕ) : Code .standard (40 + bkS C) := ram[
  iN ← nn; iXs ← pin; iIdx ← zero; iD ← pD; iFr ← frontier; ⟪stepCode C rk kd⟫; res ← iRes;
  frontier ← iFr ]

/-- One flag of `V`. -/
def univBody : Code .standard (40 + bkS C) := ram[ t ← rr + one; t ← t + kk; *t ← one; kk ← kk + one ]

/-- All flags of `V`. -/
def univLoop : Code .standard (40 + bkS C) := .loop (.lt kk nn) (univBody C)

/-- **The set `V` of all vertices** (`VSetAt`) at the frontier, its address in `g7`. -/
def univCode : Code .standard (40 + bkS C) := ram[
  rr ← frontier; *rr ← nn; kk ← #0; ⟪univLoop C⟫; t ← rr + nn; frontier ← t + one; g7 ← rr ]

/-- **The final of the case `1 < s < t`**: the parameter `C` of the instance and `Δρ` from the
request record, the class instances `(L^Set_j, A₁, C)`, the first request of the iterated instance. -/
def final4 : Code .standard (40 + bkS C) := ram[
  t ← q + one; t ← t + one; t ← *t; t ← t + one; t ← t + one; pC ← *t;
  t ← q + one; t ← t + one; t ← t + one; pD ← *t;
  ⟪finPre C⟫; ⟪stepCall C 4 1⟫ ]

/-- **The final of the case "some `A_{i,1}` differ"**: `Δρ` from the request record, the set `V`,
the CL_Hyper instances `(K_j, V)`, the first request of the iterated instance. -/
def final5 : Code .standard (40 + bkS C) := ram[
  t ← q + one; t ← t + one; t ← t + one; pD ← *t;
  ⟪univCode C⟫; ⟪finPre C⟫; ⟪stepCall C 3 2⟫ ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- **The instruction bound of the final of the case `1 < s < t`.** -/
def finTime4 (N n tm gm nm : ℕ) : ℕ := preTime C N n tm gm nm + IterStepW.time + 30

/-- **The cells of the final of the case `1 < s < t`.** -/
def finAlloc4 (N n tm gm nm : ℕ) : ℕ := preAlloc C N n tm gm nm + IterStepW.alloc

/-- **The instruction bound of the final of the case "some `A_{i,1}` differ".** -/
def finTime5 (N n tm gm nm : ℕ) : ℕ := N * 6 + 10 + preTime C N n tm gm nm + IterStepW.time + 30

/-- **The cells of the final of the case "some `A_{i,1}` differ".** -/
def finAlloc5 (N n tm gm nm : ℕ) : ℕ := N + 1 + preAlloc C N n tm gm nm + IterStepW.alloc

end Costs

/-! ### The first item of the iterated instance -/

section Step

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **The first item of the iterated instance on the word RAM**, generic as `IterStepW.exec`: with
the items `xs` at `pin` (layout `LA`), `N` in `nn`, `0` in `zero` and `Λ` at `pD`, the outcome record
of `iterStep mk xs emb 0 Λ`. -/
theorem step_exec {I : Type} (rk kd : ℕ) (hrk : rk ≤ 5) (hkd : kd ≤ 5) {w : ℕ}
    (z : Data (40 + bkS C)) {N F Px Pd : ℕ} {mk : I → LCoset N → Req} {xs : List I}
    {emb : ℕ → SetCoSt} {Λ : LCoset N}
    (LA : (ℕ → ℕ) → ℕ → ℕ → Prop)
    (hLAmm : ∀ {m m' : ℕ → ℕ} {q f : ℕ}, LA m q f → (∀ a < f, m' a = m a) → LA m' q f)
    (hLAmono : ∀ {m : ℕ → ℕ} {q f f' : ℕ}, LA m q f → f ≤ f' → LA m q f')
    (hLAlen : ∀ {m : ℕ → ℕ} {q f : ℕ}, LA m q f → q + 1 + xs.length ≤ f ∧ m q = xs.length)
    (hreq : ∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < xs.length), LA m q f → p + 3 < f →
      m p = rk → m (p + 1) = N → m (p + 2) = m (q + 1 + k) → LCosetAt w m (m (p + 3)) Λ f →
      CoReqAt w m p (mk xs[k] Λ) f)
    (hst : ∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = kd →
      m (p + 2) = N → LA m (m (p + 3)) f → m (p + 4) = j → j < xs.length →
      SetStateAt O w m p (emb j) f)
    (hF : z.regs frontier = F) (hnn : z.regs nn = N) (hpin : z.regs pin = Px)
    (hxs : LA z.mem Px F) (hzero : z.regs zero = 0) (hpD : z.regs pD = Pd)
    (hD : LCosetAt w z.mem Pd Λ F) (hfit : Fits w (F + IterStepW.alloc)) :
    ∃ y, ExecWithin w (stepCall C rk kd) z y (IterStepW.time + 10) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (iterStep mk xs emb 0 Λ)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + IterStepW.alloc ∧
      (∀ c < F, y.mem c = z.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ frontier → r ≠ res → y.regs r = z.regs r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, di1, di2, di3, di4, di5, di6, di7, di8, di9,
    di10⟩ := roles C
  unfold stepCall
  wram_exec [hnn, hpin, hzero, hpD, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  wram_call (IterStepW.exec (O := O) rk kd hrk hkd (z₁.comap (ibank C)) (f := F) (i := 0) (mk := mk)
      (xs := xs) (emb := emb) (Λ := Λ) LA hLAmm hLAmono hLAlen hreq hst
      (by show z₁.regs iFr = F; subst hz₁; wram_simp)
      (by show z₁.regs iN = N; subst hz₁; wram_simp)
      (by show LA z₁.mem (z₁.regs iXs) F; rw [em₁]; subst hz₁; wram_simp; exact hxs)
      (by show z₁.regs iIdx = 0; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs iD) Λ F; rw [em₁]; subst hz₁; wram_simp; exact hD)
      hfit)
    renamed (ibank_injective C) with u₁ ⟨⟨hY₁, hlo₁, hhi₁, hmem₁⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (40 + bkS C), r.val < 40 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bank_ne C _ l r hr
  have hY₁' : GYieldAt coRep (setStateRep O) w u₁.mem (u₁.regs iRes) (iterStep mk xs emb 0 Λ)
      (u₁.regs iFr) := hY₁
  have hlo₁' : F ≤ u₁.regs iFr := hlo₁
  have hhi₁' : u₁.regs iFr ≤ F + IterStepW.alloc := hhi₁
  wram_exec
  refine ⟨by wram_simp; exact hY₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [k₁ r hr]
  subst hz₁
  wram_simp

end Step

/-! ### The set of all vertices -/

section Univ

variable (C : MembershipCode O)

/-- The invariant of the flag loop after `j` flags. -/
def UInv (x₀ : Data (40 + bkS C)) (F : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data (40 + bkS C)) : Prop :=
  (∀ j' < j, y.mem (F + 1 + j') = 1) ∧ (∀ c, (c ≤ F ∨ F + j < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ kk → y.regs r = x₀.regs r

/-- One flag. -/
theorem univ_step {w : ℕ} {x₀ : Data (40 + bkS C)} {F N : ℕ} {m₀ : ℕ → ℕ}
    (hrr : x₀.regs rr = F) (hone : x₀.regs one = 1) (hfit : Fits w (F + N + 1))
    (y : Data (40 + bkS C)) (hy : UInv C x₀ F m₀ (y.regs kk) y) (hlt : y.regs kk < N) :
    ∃ z, ExecWithin w (univBody C) y z 4 ∧ UInv C x₀ F m₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ywr, yfr, yregs⟩ := hy
  have yrr : y.regs rr = F := by rw [yregs rr (by simp) (by simp), hrr]
  have yone : y.regs one = 1 := by rw [yregs one (by simp) (by simp), hone]
  have f1 : Fits w (F + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold univBody
  wram_exec [yrr, yone, hj]
  refine ⟨⟨fun j' hj' => ?_, fun c hc => ?_, fun r h₁ h₂ => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · wram_simp; exact ywr j' hj'
    · wram_simp
  · wram_simp; exact yfr c (by omega)
  · wram_simp; exact yregs r h₁ h₂

set_option maxHeartbeats 4000000 in
/-- **The set of all vertices on the word RAM**: `[N, 1, …, 1]` at the frontier `F`, its address in
`g7`. -/
theorem univ_exec {w : ℕ} (z : Data (40 + bkS C)) {F N : ℕ} (hF : z.regs frontier = F)
    (hnn : z.regs nn = N) (hone : z.regs one = 1) (hfit : Fits w (F + N + 1)) :
    ∃ y, ExecWithin w (univCode C) z y (N * 6 + 10) ∧ y.regs g7 = F ∧
      VSetAt w y.mem F (Finset.univ : Finset (Fin N)) (F + N + 1) ∧ y.regs frontier = F + N + 1 ∧
      (∀ c < F, y.mem c = z.mem c) ∧
      ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ rr → r ≠ kk → r ≠ t → r ≠ g7 → r ≠ frontier →
        y.regs r = z.regs r := by
  have f1 : Fits w (F + N) := hfit.of_le (by omega)
  unfold univCode
  wram_exec [hF, hnn]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁kk : z₁.regs kk = 0 := by subst hz₁; wram_simp
  have z₁low : ∀ c, c ≠ F → z₁.mem c = z.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁F : z₁.mem F = N := by subst hz₁; wram_simp
  have z₁r : ∀ r : Fin (40 + bkS C), r ≠ rr → r ≠ kk → z₁.regs r = z.regs r := by
    intro r h₁ h₂; subst hz₁; wram_simp
  have hI₀ : UInv C z₁ F z₁.mem (z₁.regs kk) z₁ := by
    rw [z₁kk]
    exact ⟨fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl, fun r _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨z₂wr, z₂fr, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := nn) (body := univBody C) (N := N) (T := 4)
      (UInv C z₁ F z₁.mem)
      (fun y hy => by rw [hy.2.2 nn (by simp) (by simp), z₁r nn (by simp) (by simp), hnn])
      (univ_step C (by subst hz₁; wram_simp) (by rw [z₁r one (by simp) (by simp), hone]) hfit)
      (by omega) hI₀
  rw [z₁kk, Nat.sub_zero] at hz₂
  have z₂rr : z₂.regs rr = F := by
    rw [z₂regs rr (by simp) (by simp)]; subst hz₁; wram_simp
  have z₂nn : z₂.regs nn = N := by
    rw [z₂regs nn (by simp) (by simp), z₁r nn (by simp) (by simp), hnn]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by simp) (by simp), z₁r one (by simp) (by simp), hone]
  have hV : VSetAt w z₂.mem F (Finset.univ : Finset (Fin N)) (F + N + 1) := by
    refine ⟨by omega, by rw [z₂fr F (Or.inl le_rfl), z₁F], fun i => ?_⟩
    rw [ite_eq_left (Finset.mem_univ i)]
    exact z₂wr i i.2
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂rr, z₂nn, z₂one]
  refine ⟨by wram_simp, by wram_simp; exact hV, by wram_simp, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    rw [z₂fr c (Or.inl (by omega)), z₁low c (by omega)]
  · wram_simp
    rw [z₂regs r h₃ h₂, z₁r r h₁ h₂]

end Univ

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
