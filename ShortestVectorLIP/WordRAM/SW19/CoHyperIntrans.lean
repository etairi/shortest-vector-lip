import ShortestVectorLIP.WordRAM.SW19.CoHyperKeys

/-!
# [SW19, Lemma 12] on the word RAM: the intransitive case of the first transition (M9, W4)

The intransitive case of `hyperStart O` (`hyperIntransStart`): the keys `S ∩ A₁` of the hyperedges
(`keysCode`), the bundles (`BundlesW` on the cells of `K` and the keys; `hyperBundles`), and by the
number `s` of bundles: `s = |K|` the request `(⟨K, A₁⟩, Δρ)` with the frame `final N`; `s = 1` the
request `(⟨K, A₂⟩, Δρ)`; otherwise the request of the first bundle `(⟨b₀, A₂⟩, Δρ)` with the frame
of the bundle state `0`. It proves no numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

variable {O : MembershipOracle}

/-- The bank registers of `BundlesW` set by the intransitive case are distinct. -/
theorem bundRoles (C : MembershipCode O) :
    (cPe (C := C)) ≠ cPk ∧ (cPe (C := C)) ≠ cFr ∧ (cPk (C := C)) ≠ cFr := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

section Program

variable (C : MembershipCode O)

/-- `BundlesW` in the bank. -/
def bundlesCode : Code .standard (7 + (41 + bkH C)) := CoSet.BundlesW.program.rename (b80 C)

/-- **One request on `K`**: the record `[→K, →B]` (`B` in `rv`), the request `[3, N, →x, →D]`,
the frame `[3, 0, N]`, the call record. -/
def singleCode : Code .standard (7 + (41 + bkH C)) := ram[
  rX ← coFr; *rX ← rK; rt ← rX + rone; *rt ← rv;
  rq ← rt + rone; *rq ← rthree; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← rX;
  rt ← rt + rone; *rt ← rD;
  rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rzero; rt ← rt + rone; *rt ← rN;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

/-- **The first bundle**: the record `[→b₀, →A₂]`, the request, the frame
`[3, 4, N, →D, →A₁, →A₂, →bs, 0, 0]`, the call record. -/
def mixCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← rL + rone; ru ← *rt; rX ← coFr; *rX ← ru; rt ← rX + rone; *rt ← rA2;
  rq ← rt + rone; *rq ← rthree; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← rX;
  rt ← rt + rone; *rt ← rD;
  rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rfour; rt ← rt + rone; *rt ← rN;
  rt ← rt + rone; *rt ← rD; rt ← rt + rone; *rt ← rA1; rt ← rt + rone; *rt ← rA2;
  rt ← rt + rone; *rt ← rL; rt ← rt + rone; *rt ← rzero; rt ← rt + rone; *rt ← rzero;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

/-- **The intransitive case.** -/
def intransCode : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪keysCode C⟫; cPe ← rK; cPk ← rKs; cFr ← coFr; ⟪bundlesCode C⟫; rL ← cRes; coFr ← cFr;
  rs ← *rL;
  if rs = rtK then [ rv ← rA1; ⟪singleCode C⟫ ] else [
    if rs = rone then [ rv ← rA2; ⟪singleCode C⟫ ] else [ ⟪mixCode C⟫ ] ] ]

end Program

/-! ### Costs -/

/-- The instruction bound of the intransitive case (`t = |K|`, degree `N`). -/
def intransTime (N t : ℕ) : ℕ := keysTime N t + CoSet.BundlesW.time t N + 100

/-- The cells of the intransitive case. -/
def intransAlloc (N t : ℕ) : ℕ := keysAlloc N t + CoSet.BundlesW.alloc t + 18

theorem intransTime_mono {N N' t t' : ℕ} (hN : N ≤ N') (ht : t ≤ t') :
    intransTime N t ≤ intransTime N' t' := by
  unfold intransTime
  have := keysTime_mono hN ht
  have := CoSet.BundlesW.time_mono ht hN
  omega

theorem intransAlloc_mono {N N' t t' : ℕ} (hN : N ≤ N') (ht : t ≤ t') :
    intransAlloc N t ≤ intransAlloc N' t' := by
  unfold intransAlloc
  have := keysAlloc_mono hN ht
  have := CoSet.BundlesW.alloc_mono ht
  omega

/-! ### The segments -/

section Segments

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **One request on `K`**: `(⟨K, B⟩, Δρ)` with the frame `final N`. -/
theorem single_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f N : ℕ}
    {K : List (LCoset N × Finset (Fin N))} {B : Finset (Fin N)} {D : LCoset N}
    (hf : x.regs coFr = f) (hone : x.regs rone = 1) (hzero : x.regs rzero = 0)
    (hthree : x.regs rthree = 3) (hN : x.regs rN = N) (hK : HyperListAt w x.mem (x.regs rK) K f)
    (hB : VSetAt w x.mem (x.regs rv) B f) (hD : LCosetAt w x.mem (x.regs rD) D f)
    (hfit : Fits w (f + 12)) :
    ∃ y, ExecWithin w (singleCode C) x y 30 ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (.call (.hyper N ⟨K, B⟩ D) (.final N)) (y.regs coFr) ∧
      y.regs coFr = f + 12 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  obtain ⟨Pk, hPk⟩ : ∃ v, x.regs rK = v := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs rv = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs rD = v := ⟨_, rfl⟩
  rw [hPk] at hK
  rw [hPb] at hB
  rw [hPd] at hD
  unfold singleCode
  wram_exec [hf, hone, hzero, hthree, hN, hPk, hPb, hPd]
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp, fun j hj h₁ h₂ => by wram_simp⟩
  show GYieldAt coRep (hyperStateAt O) w _ _ (.call (.hyper N ⟨K, B⟩ D) (.final N)) _
  refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
    · show HyperInstAt w _ _ ⟨K, B⟩ _
      wram_simp
      refine ⟨by omega, ?_, ?_⟩
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        refine (hK.mono_mem ?_).mono ?_
        · intro c hc; sw19co_upd
        · omega
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        refine (hB.mono_mem ?_).mono ?_
        · intro c hc; sw19co_upd
        · omega
    · show LCosetAt w _ _ D _
      wram_simp
      exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · exact ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp⟩

set_option maxHeartbeats 8000000 in
/-- **The first bundle**: `(⟨b₀, A₂⟩, Δρ)` with the frame of the bundle state `0`. -/
theorem mix_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f N : ℕ} {D : LCoset N}
    {A₁ A₂ : Finset (Fin N)} {b : List (LCoset N × Finset (Fin N))}
    {bs : List (List (LCoset N × Finset (Fin N)))} (hne : ∀ c ∈ b :: bs, c ≠ [])
    (hf : x.regs coFr = f) (hone : x.regs rone = 1) (hzero : x.regs rzero = 0)
    (hthree : x.regs rthree = 3) (hfour : x.regs rfour = 4) (hN : x.regs rN = N)
    (hD : LCosetAt w x.mem (x.regs rD) D f) (hA₁ : VSetAt w x.mem (x.regs rA1) A₁ f)
    (hA₂ : VSetAt w x.mem (x.regs rA2) A₂ f) (hL : HyperListListAt w x.mem (x.regs rL) (b :: bs) f)
    (hfit : Fits w (f + 18)) :
    ∃ y, ExecWithin w (mixCode C) x y 60 ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (.call (.hyper N ⟨b, A₂⟩ D) (.bund N D A₁ A₂ (b :: bs) 0 [])) (y.regs coFr) ∧
      y.regs coFr = f + 18 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs rD = v := ⟨_, rfl⟩
  obtain ⟨Pa1, hPa1⟩ : ∃ v, x.regs rA1 = v := ⟨_, rfl⟩
  obtain ⟨Pa2, hPa2⟩ : ∃ v, x.regs rA2 = v := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ v, x.regs rL = v := ⟨_, rfl⟩
  rw [hPd] at hD
  rw [hPa1] at hA₁
  rw [hPa2] at hA₂
  rw [hPl] at hL
  have hL₀ := hL
  obtain ⟨hLf, hLlen, hLK⟩ := hL₀
  have hK := hLK 0 (by simp)
  obtain ⟨Kb, hKb⟩ : ∃ v, x.mem (Pl + 1 + 0) = v := ⟨_, rfl⟩
  rw [hKb] at hK
  have hKb' : x.mem (Pl + 1) = Kb := hKb
  have fL : Fits w (Pl + 1) := hfit.of_le (by simp at hLf; omega)
  unfold mixCode
  wram_exec [hPl, hKb', hf, hone, hzero, hthree, hfour, hN, hPd, hPa1, hPa2]
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp, fun j hj h₁ h₂ => by wram_simp⟩
  show GYieldAt coRep (hyperStateAt O) w _ _
    (.call (.hyper N ⟨b, A₂⟩ D) (.bund N D A₁ A₂ (b :: bs) 0 [])) _
  refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
    · show HyperInstAt w _ _ ⟨b, A₂⟩ _
      wram_simp
      refine ⟨by omega, ?_, ?_⟩
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        refine (hK.mono_mem ?_).mono ?_
        · intro c hc; sw19co_upd
        · omega
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        refine (hA₂.mono_mem ?_).mono ?_
        · intro c hc; sw19co_upd
        · omega
    · show LCosetAt w _ _ D _
      wram_simp
      exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_, ?_,
      by wram_simp, by simp, hne, trivial, rfl⟩
    · wram_simp
      exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hA₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hA₂.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hL.mono_mem fun c hc => by sw19co_upd).mono (by omega)

/-- The cells of a hypergraph below the frontier read the same in a memory that agrees below it. -/
theorem map_hyperCells_congr {m m' : ℕ → ℕ} {Pk f t : ℕ} (hPk : Pk + 1 + 2 * t ≤ f)
    (hm : ∀ c < f, m' c = m c) (B : List (List ℕ)) (hB : ∀ cl ∈ B, ∀ k ∈ cl, k < t) :
    B.map (List.map (hyperCells m Pk)) = B.map (List.map (hyperCells m' Pk)) := by
  refine List.map_congr_left fun cl hcl => List.map_congr_left fun k hk => ?_
  have := hB cl hcl k hk
  simp only [hyperCells]
  rw [hm _ (by omega), hm _ (by omega)]

set_option maxHeartbeats 16000000 in
/-- **The intransitive case on the word RAM** (`hyperIntransStart`). -/
theorem intrans_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f Pk N : ℕ}
    {xi : HyperInst N} {D : LCoset N} (hKne : xi.K ≠ []) (hf : x.regs coFr = f)
    (hone : x.regs rone = 1) (hzero : x.regs rzero = 0) (htwo : x.regs rtwo = 2)
    (hthree : x.regs rthree = 3) (hfour : x.regs rfour = 4) (hN : x.regs rN = N)
    (hrK : x.regs rK = Pk) (htK : x.regs rtK = xi.K.length)
    (hK : HyperListAt w x.mem Pk xi.K f) (hD : LCosetAt w x.mem (x.regs rD) D f)
    (hA₁ : VSetAt w x.mem (x.regs rA1) (minOrbit D xi.A) f)
    (hA₂ : VSetAt w x.mem (x.regs rA2) (xi.A \ minOrbit D xi.A) f)
    (hfit : Fits w (f + intransAlloc N xi.K.length)) :
    ∃ y, ExecWithin w (intransCode C) x y (intransTime N xi.K.length) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (hyperIntransStart N xi D (minOrbit D xi.A) (xi.A \ minOrbit D xi.A)) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + intransAlloc N xi.K.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs rD = v := ⟨_, rfl⟩
  obtain ⟨Pa1, hPa1⟩ : ∃ v, x.regs rA1 = v := ⟨_, rfl⟩
  obtain ⟨Pa2, hPa2⟩ : ∃ v, x.regs rA2 = v := ⟨_, rfl⟩
  rw [hPd] at hD
  rw [hPa1] at hA₁
  rw [hPa2] at hA₂
  set A₁ := minOrbit D xi.A with hA₁def
  set A₂ := xi.A \ minOrbit D xi.A with hA₂def
  have hal : intransAlloc N xi.K.length =
      keysAlloc N xi.K.length + CoSet.BundlesW.alloc xi.K.length + 18 := rfl
  have htm : intransTime N xi.K.length =
      keysTime N xi.K.length + CoSet.BundlesW.time xi.K.length N + 100 := rfl
  have hKf := hK.1
  obtain ⟨dc1, dc2, dc3⟩ := bundRoles C
  -- the keys
  obtain ⟨y₁, hy₁, y₁Ks, hks₁, y₁fr, y₁low, y₁regs⟩ :=
    keys_exec C x hf hrK hPa1 htK hone htwo hK hA₁ (hfit.of_le (by omega))
  have y₁r : ∀ r : Fin (7 + (41 + bkH C)), r.val < 12 ∨ (14 ≤ r.val ∧ r.val < 31) ∨
      r.val = 33 ∨ r.val = 34 ∨ r.val = 35 ∨ r.val = 39 → r ≠ coFr → y₁.regs r = x.regs r :=
    fun r hr h => y₁regs r (by omega) (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)
      (by rintro rfl; simp at hr) (by rintro rfl; simp at hr) h
  have y₁K : y₁.regs rK = Pk := by rw [y₁r rK (by simp) (by simp), hrK]
  have y₁tK : y₁.regs rtK = xi.K.length := by rw [y₁r rtK (by simp) (by simp), htK]
  have y₁one : y₁.regs rone = 1 := by rw [y₁r rone (by simp) (by simp), hone]
  have y₁zero : y₁.regs rzero = 0 := by rw [y₁r rzero (by simp) (by simp), hzero]
  have y₁three : y₁.regs rthree = 3 := by rw [y₁r rthree (by simp) (by simp), hthree]
  have y₁four : y₁.regs rfour = 4 := by rw [y₁r rfour (by simp) (by simp), hfour]
  have y₁N : y₁.regs rN = N := by rw [y₁r rN (by simp) (by simp), hN]
  have y₁D : y₁.regs rD = Pd := by rw [y₁r rD (by simp) (by simp), hPd]
  have y₁A1 : y₁.regs rA1 = Pa1 := by rw [y₁r rA1 (by simp) (by simp), hPa1]
  have y₁A2 : y₁.regs rA2 = Pa2 := by rw [y₁r rA2 (by simp) (by simp), hPa2]
  set F₁ := f + keysAlloc N xi.K.length with hF₁
  have hK₁ : HyperListAt w y₁.mem Pk xi.K F₁ := (hK.mono_mem y₁low).mono (by omega)
  have hD₁ : LCosetAt w y₁.mem Pd D F₁ := (hD.mono_mem y₁low).mono (by omega)
  have hA₁₁ : VSetAt w y₁.mem Pa1 A₁ F₁ := (hA₁.mono_mem y₁low).mono (by omega)
  have hA₂₁ : VSetAt w y₁.mem Pa2 A₂ F₁ := (hA₂.mono_mem y₁low).mono (by omega)
  rw [y₁fr] at hks₁
  unfold intransCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  -- the bundles
  wram_exec [y₁K, y₁Ks, y₁fr]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = y₁.mem := by subst hz₂; rfl
  have hpairs := HyperListAt.pairs hK₁
  wram_call (CoSet.BundlesW.exec hw (z₂.comap (b80 C)) (f := F₁) (ℓ := N)
      (es := (List.range xi.K.length).map (hyperCells y₁.mem Pk)) (ks := hyperKeyList A₁ xi.K)
      (by show z₂.regs cFr = F₁; subst hz₂; wram_simp)
      (by show CoSet.PairListAt w z₂.mem (z₂.regs cPe) _ F₁
          have e : z₂.regs cPe = Pk := by subst hz₂; wram_simp
          rw [em₂, e]; exact hpairs)
      (by show WordListListAt w z₂.mem (z₂.regs cPk) _ F₁
          have e : z₂.regs cPk = f := by subst hz₂; wram_simp
          rw [em₂, e]; exact hks₁)
      (by simp [hyperKeyList])
      (by intro s hs
          simp only [hyperKeyList, List.mem_map, Function.comp_apply] at hs
          obtain ⟨k, -, rfl⟩ := hs
          simp)
      (hfit.of_le (by simp [hyperKeyList]; omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨hlo₂, hcl₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => abank_ne C _ l j hj
  have hcl₂' : CoSet.PairListListAt w u₂.mem (u₂.regs cRes)
      ((bundles Prod.snd (((List.range xi.K.length).map (hyperCells y₁.mem Pk)).zip
        (hyperKeyList A₁ xi.K))).map (List.map Prod.fst)) (u₂.regs cFr) := hcl₂
  have hlo₂' : F₁ ≤ u₂.regs cRes := hlo₂
  have hhi₂' : u₂.regs cFr ≤ F₁ + CoSet.BundlesW.alloc (hyperKeyList A₁ xi.K).length := hhi₂
  have hkl : (hyperKeyList A₁ xi.K).length = xi.K.length := by simp [hyperKeyList]
  rw [hkl] at hhi₂'
  have hbt : CoSet.BundlesW.time (hyperKeyList A₁ xi.K).length N =
      CoSet.BundlesW.time xi.K.length N := by rw [hkl]
  obtain ⟨Lp, hLp⟩ : ∃ v, u₂.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs cFr = v := ⟨_, rfl⟩
  rw [hLp, hF₂] at hcl₂'
  rw [hLp] at hlo₂'
  rw [hF₂] at hhi₂'
  have hlo₂'' : F₁ ≤ F₂ := by have := hcl₂'.1; omega
  have u₂low : ∀ c < F₁, u₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  rw [hyperKeyList, hyper_bundles_pairs xi.K.length (hyperCells y₁.mem Pk)
    (fun k => (xi.K.getD k hyperDflt).2 ∩ A₁) CoSet.vflags CoSet.vflags_injective] at hcl₂'
  have e := map_hyperCells_congr (m := y₁.mem) (m' := u₂.mem) (Pk := Pk) (f := F₁)
    (t := xi.K.length) (by omega) u₂low (hyperIdxBundles A₁ xi.K)
    (fun cl hcl k hk => lt_of_mem_hyperIdxBundles hcl hk)
  have hcl₃ : CoSet.PairListListAt w u₂.mem Lp
      ((hyperIdxBundles A₁ xi.K).map (List.map (hyperCells u₂.mem Pk))) F₂ := by
    rw [← e]; exact hcl₂'
  have hK₂ : HyperListAt w u₂.mem Pk xi.K F₂ := (hK₁.mono_mem u₂low).mono hlo₂''
  have hbs₂ : HyperListListAt w u₂.mem Lp (hyperBundles A₁ xi.K) F₂ :=
    hyperListListAt_of_bundles hK₂ hcl₃
  have hLs : u₂.mem Lp = (hyperBundles A₁ xi.K).length := hbs₂.2.1
  have u₂K : u₂.regs rK = Pk := by rw [k₂ rK (by simp)]; subst hz₂; wram_simp [y₁K]
  have u₂tK : u₂.regs rtK = xi.K.length := by rw [k₂ rtK (by simp)]; subst hz₂; wram_simp [y₁tK]
  have u₂one : u₂.regs rone = 1 := by rw [k₂ rone (by simp)]; subst hz₂; wram_simp [y₁one]
  have u₂zero : u₂.regs rzero = 0 := by rw [k₂ rzero (by simp)]; subst hz₂; wram_simp [y₁zero]
  have u₂three : u₂.regs rthree = 3 := by
    rw [k₂ rthree (by simp)]; subst hz₂; wram_simp [y₁three]
  have u₂four : u₂.regs rfour = 4 := by rw [k₂ rfour (by simp)]; subst hz₂; wram_simp [y₁four]
  have u₂N : u₂.regs rN = N := by rw [k₂ rN (by simp)]; subst hz₂; wram_simp [y₁N]
  have u₂D : u₂.regs rD = Pd := by rw [k₂ rD (by simp)]; subst hz₂; wram_simp [y₁D]
  have u₂A1 : u₂.regs rA1 = Pa1 := by rw [k₂ rA1 (by simp)]; subst hz₂; wram_simp [y₁A1]
  have u₂A2 : u₂.regs rA2 = Pa2 := by rw [k₂ rA2 (by simp)]; subst hz₂; wram_simp [y₁A2]
  have u₂r : ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → u₂.regs j = x.regs j := by
    intro j hj h₁
    rw [k₂ j (by omega)]; subst hz₂; wram_simp
    exact y₁r j (Or.inl (by omega)) h₁
  have hD₂ : LCosetAt w u₂.mem Pd D F₂ := (hD₁.mono_mem u₂low).mono hlo₂''
  have hA₁₂ : VSetAt w u₂.mem Pa1 A₁ F₂ := (hA₁₁.mono_mem u₂low).mono hlo₂''
  have hA₂₂ : VSetAt w u₂.mem Pa2 A₂ F₂ := (hA₂₁.mono_mem u₂low).mono hlo₂''
  have hlow₂ : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [u₂low c (by omega), y₁low c hc]
  have hFa : u₂.regs (abank C (le_80 C) CoSet.BundlesW.frontier) = F₂ := hF₂
  have hRa : u₂.regs (abank C (le_80 C) CoSet.BundlesW.res) = Lp := hLp
  have hspos : 0 < (hyperBundles A₁ xi.K).length :=
    hyper_length_bundles_pos (fun p : LCoset N × Finset (Fin N) => p.2 ∩ A₁) hKne
  rw [hyperIntransStart]
  by_cases h₁ : (hyperBundles A₁ xi.K).length = xi.K.length
  · rw [ite_eq_left h₁]
    have hs : u₂.mem Lp = xi.K.length := by rw [hLs, h₁]
    wram_exec [hLp, hF₂, hFa, hRa, hs, u₂tK, u₂A1]
    refine WP.name fun z₃ hz₃ => ?_
    obtain ⟨y₃, hy₃, hY₃, hfr₃, hmem₃, hkeep₃⟩ :=
      single_exec (O := O) C z₃ (f := F₂) (N := N) (K := xi.K) (B := A₁) (D := D)
        (by subst hz₃; wram_simp [hFa]) (by subst hz₃; wram_simp [u₂one]) (by subst hz₃; wram_simp [u₂zero])
        (by subst hz₃; wram_simp [u₂three]) (by subst hz₃; wram_simp [u₂N])
        (by subst hz₃; wram_simp [u₂K]; exact hK₂) (by subst hz₃; wram_simp [u₂A1]; exact hA₁₂)
        (by subst hz₃; wram_simp [u₂D]; exact hD₂) (hfit.of_le (by omega))
    refine WP.of_execWithin hy₃ ⟨by rw [htm]; omega, hY₃, by omega,
      by omega, fun c hc => ?_, fun j hj h₂ h₃ => ?_⟩
    · rw [hmem₃ c (by omega)]; subst hz₃; wram_simp; exact hlow₂ c hc
    · rw [hkeep₃ j hj h₂ h₃]; subst hz₃; wram_simp; exact u₂r j hj h₂
  · rw [ite_eq_right h₁]
    by_cases h₂ : (hyperBundles A₁ xi.K).length = 1
    · rw [ite_eq_left h₂]
      have hs : u₂.mem Lp = 1 := by rw [hLs, h₂]
      have hst : ¬ (1 = xi.K.length) := fun h => h₁ (h₂.trans h)
      wram_exec [hLp, hF₂, hFa, hRa, hs, u₂tK, u₂one, u₂A2, hst]
      refine WP.name fun z₃ hz₃ => ?_
      obtain ⟨y₃, hy₃, hY₃, hfr₃, hmem₃, hkeep₃⟩ :=
        single_exec (O := O) C z₃ (f := F₂) (N := N) (K := xi.K) (B := A₂) (D := D)
          (by subst hz₃; wram_simp [hFa]) (by subst hz₃; wram_simp [u₂one]) (by subst hz₃; wram_simp [u₂zero])
          (by subst hz₃; wram_simp [u₂three]) (by subst hz₃; wram_simp [u₂N])
          (by subst hz₃; wram_simp [u₂K]; exact hK₂) (by subst hz₃; wram_simp [u₂A2]; exact hA₂₂)
          (by subst hz₃; wram_simp [u₂D]; exact hD₂) (hfit.of_le (by omega))
      refine WP.of_execWithin hy₃ ⟨by rw [htm]; omega, hY₃, by omega,
        by omega, fun c hc => ?_, fun j hj h₃ h₄ => ?_⟩
      · rw [hmem₃ c (by omega)]; subst hz₃; wram_simp; exact hlow₂ c hc
      · rw [hkeep₃ j hj h₃ h₄]; subst hz₃; wram_simp; exact u₂r j hj h₃
    · rw [ite_eq_right h₂]
      obtain ⟨s, hsdef⟩ : ∃ s, (hyperBundles A₁ xi.K).length = s := ⟨_, rfl⟩
      have hs : u₂.mem Lp = s := by rw [hLs, hsdef]
      have hst : ¬ (s = xi.K.length) := fun h => h₁ (hsdef.trans h)
      have hs1 : ¬ (s = 1) := fun h => h₂ (hsdef.trans h)
      have hne := fun c (hc : c ∈ hyperBundles A₁ xi.K) => ne_nil_of_mem_bundles hc
      generalize hbs : hyperBundles A₁ xi.K = bs at hbs₂ hne hsdef hspos
      cases bs with
      | nil => simp at hspos
      | cons b bs' =>
        wram_exec [hLp, hF₂, hFa, hRa, hs, u₂tK, u₂one, hst, hs1]
        refine WP.name fun z₃ hz₃ => ?_
        obtain ⟨y₃, hy₃, hY₃, hfr₃, hmem₃, hkeep₃⟩ :=
          mix_exec (O := O) C z₃ (f := F₂) (N := N) (D := D) (A₁ := A₁) (A₂ := A₂) (b := b)
            (bs := bs') hne
            (by subst hz₃; wram_simp [hFa]) (by subst hz₃; wram_simp [u₂one]) (by subst hz₃; wram_simp [u₂zero])
            (by subst hz₃; wram_simp [u₂three]) (by subst hz₃; wram_simp [u₂four]) (by subst hz₃; wram_simp [u₂N])
            (by subst hz₃; wram_simp [u₂D]; exact hD₂) (by subst hz₃; wram_simp [u₂A1]; exact hA₁₂)
            (by subst hz₃; wram_simp [u₂A2]; exact hA₂₂) (by subst hz₃; wram_simp [hRa]; exact hbs₂)
            (hfit.of_le (by omega))
        refine WP.of_execWithin hy₃ ⟨by rw [htm]; omega, hY₃, by omega,
          by omega, fun c hc => ?_, fun j hj h₃ h₄ => ?_⟩
        · rw [hmem₃ c (by omega)]; subst hz₃; wram_simp; exact hlow₂ c hc
        · rw [hkeep₃ j hj h₃ h₄]; subst hz₃; wram_simp; exact u₂r j hj h₃

end Segments

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
