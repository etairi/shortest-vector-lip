import ShortestVectorLIP.WordRAM.SW19.CoHyperStart

/-!
# [SW19, Lemma 12] on the word RAM: the keys of the bundles of CL_Hyper (M9, W4)

The bundles `hyperBundles A₁ K` of the intransitive case of CL_Hyper are computed on the word RAM
by `BundlesW` (`WordRAM/SW19/CoSetClasses3.lean`) from the cells of `K` (pairs of pointers) and the
flag words of `S ∩ A₁`. This file proves the Level-F link (the bundles of indices, `hyperIdxBundles`)
and writes the keys (`keysCode`: a list of word lists, one `HyperSplitW` per hyperedge). It proves no
numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

/-! ### Level F: bundles of indices -/

section LevelF

variable {N : ℕ}

/-- The default hyperedge (read past the end of a hypergraph). -/
def hyperDflt : LCoset N × Finset (Fin N) := ((1, []), ∅)

/-- A list is the list of its entries read by index. -/
theorem hyper_map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun k => l.getD k d) = l := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem]

/-- **The bundles of the indices** of the hyperedges of `K` by `S ∩ A₁`. -/
def hyperIdxBundles (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) :
    List (List ℕ) :=
  bundles (fun k => (K.getD k hyperDflt).2 ∩ A₁) (List.range K.length)

/-- **The bundles are the bundles of the indices**, read in `K`. -/
theorem hyperBundles_eq_idx (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) :
    hyperBundles A₁ K = (hyperIdxBundles A₁ K).map (List.map fun k => K.getD k hyperDflt) := by
  conv_lhs => rw [hyperBundles, ← hyper_map_getD_range K hyperDflt]
  rw [CoSet.bundles_map]
  rfl

/-- The indices of the bundles are below `|K|`. -/
theorem lt_of_mem_hyperIdxBundles {A₁ : Finset (Fin N)} {K : List (LCoset N × Finset (Fin N))}
    {cl : List ℕ} (hcl : cl ∈ hyperIdxBundles A₁ K) {k : ℕ} (hk : k ∈ cl) : k < K.length :=
  List.mem_range.1 (mem_of_mem_bundles hcl hk)

/-- **The bundles of parallel entries and keys** (`BundlesW`) are the bundles of the indices by
the keys, read in the entries. -/
theorem hyper_bundles_pairs {γ : Type*} [DecidableEq γ] (t : ℕ) (E : ℕ → ℕ × ℕ)
    (key : ℕ → γ) (enc : γ → List ℕ) (henc : Function.Injective enc) :
    (bundles Prod.snd (((List.range t).map E).zip ((List.range t).map (enc ∘ key)))).map
        (List.map Prod.fst) = (bundles key (List.range t)).map (List.map E) := by
  rw [List.zip_map', CoSet.bundles_map, List.map_map]
  have h : (Prod.snd ∘ fun a => (E a, (enc ∘ key) a)) = enc ∘ key := rfl
  rw [h, CoSet.bundles_comp_injective henc]
  refine List.map_congr_left fun cl _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

/-- The number of bundles of a nonempty list is positive. -/
theorem hyper_length_bundles_pos {α γ : Type*} [DecidableEq γ] (key : α → γ) {l : List α}
    (hl : l ≠ []) : 0 < (bundles key l).length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
  obtain ⟨c, hc, -⟩ := exists_mem_bundles (key := key) hx
  exact List.length_pos_of_mem hc

end LevelF

/-! ### Level W: pairs of pointers and hypergraphs -/

section Pairs

variable {w : ℕ} {m : ℕ → ℕ} {N : ℕ}

/-- The cells of a stored hypergraph, as pairs. -/
abbrev hyperCells (m : ℕ → ℕ) (q : ℕ) (k : ℕ) : ℕ × ℕ := (m (q + 1 + 2 * k), m (q + 2 + 2 * k))

/-- **A stored hypergraph is a list of pairs** (its cells). -/
theorem HyperListAt.pairs {q f : ℕ} {K : List (LCoset N × Finset (Fin N))}
    (h : HyperListAt w m q K f) :
    CoSet.PairListAt w m q ((List.range K.length).map (hyperCells m q)) f := by
  obtain ⟨hq, hlen, -⟩ := h
  refine ⟨by simpa using hq, by simpa using hlen, fun k hk => ?_⟩
  simp only [List.length_map, List.length_range] at hk
  simp [hyperCells]

/-- **A list of cells of a stored hypergraph** is a stored hypergraph. -/
theorem hyperListAt_of_pairs {q Pk f : ℕ} {K : List (LCoset N × Finset (Fin N))}
    (hK : HyperListAt w m Pk K f) {cl : List ℕ} (hcl : ∀ k ∈ cl, k < K.length)
    (h : CoSet.PairListAt w m q (cl.map (hyperCells m Pk)) f) :
    HyperListAt w m q (cl.map fun k => K.getD k hyperDflt) f := by
  obtain ⟨hq, hlen, hcells⟩ := h
  refine ⟨by simpa using hq, by simpa using hlen, fun i hi => ?_⟩
  simp only [List.length_map] at hi
  have hc := hcells i (by simpa using hi)
  simp only [List.getElem_map] at hc ⊢
  have hk := hcl cl[i] (List.getElem_mem hi)
  rw [hc.1, hc.2, List.getD_eq_getElem _ _ hk]
  exact (hK.2.2 _ hk)

/-- **The stored bundles** (`BundlesW`) are a list of stored hypergraphs. -/
theorem hyperListListAt_of_bundles {q Pk f : ℕ} {A₁ : Finset (Fin N)}
    {K : List (LCoset N × Finset (Fin N))} (hK : HyperListAt w m Pk K f)
    (h : CoSet.PairListListAt w m q ((hyperIdxBundles A₁ K).map (List.map (hyperCells m Pk))) f) :
    HyperListListAt w m q (hyperBundles A₁ K) f := by
  obtain ⟨hq, hlen, hcl⟩ := h
  rw [hyperBundles_eq_idx]
  refine ⟨by simpa using hq, by simpa using hlen, fun i hi => ?_⟩
  simp only [List.length_map] at hi
  have h₁ := hcl i (by simpa using hi)
  simp only [List.getElem_map] at h₁ ⊢
  exact hyperListAt_of_pairs hK (fun k hk => lt_of_mem_hyperIdxBundles (List.getElem_mem hi) hk)
    h₁

end Pairs

/-! ### The keys -/

variable {O : MembershipOracle}

section Program

variable (C : MembershipCode O)

/-- One key: `S_k ∩ A₁` (`HyperSplitW`), its address in slot `k`. -/
def keysBody : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← rk + rk; rt ← rt + rtwo; rt ← rK + rt; ru ← *rt;
  xPx ← ru; xPy ← rA1; xFr ← coFr; ⟪splitCode C⟫;
  rt ← rKs + rone; rt ← rt + rk; ru ← xR1; *rt ← ru; coFr ← xFr; rk ← rk + rone ]

/-- All keys. -/
def keysLoop : Code .standard (7 + (41 + bkH C)) := .loop (.lt rk rtK) (keysBody C)

/-- **The keys of the bundles**: the list `[t, →(S₀ ∩ A₁), …]` and the sets. -/
def keysCode : Code .standard (7 + (41 + bkH C)) := ram[
  rKs ← coFr; *rKs ← rtK; rt ← rKs + rone; rt ← rt + rtK; coFr ← rt; rk ← #0; ⟪keysLoop C⟫ ]

end Program

/-- The instruction bound of `keysCode` (`t` hyperedges, degree `N`). -/
def keysTime (N t : ℕ) : ℕ := t * (HyperSplitW.time N + 20) + 20

/-- The cells of `keysCode`. -/
def keysAlloc (N t : ℕ) : ℕ := 1 + t + t * HyperSplitW.alloc N

theorem keysTime_mono {N N' t t' : ℕ} (hN : N ≤ N') (ht : t ≤ t') :
    keysTime N t ≤ keysTime N' t' := by
  unfold keysTime; have := HyperSplitW.time_mono hN
  exact Nat.add_le_add_right (Nat.mul_le_mul ht (by omega)) _

theorem keysAlloc_mono {N N' t t' : ℕ} (hN : N ≤ N') (ht : t ≤ t') :
    keysAlloc N t ≤ keysAlloc N' t' := by
  unfold keysAlloc; have := HyperSplitW.alloc_mono hN
  have := Nat.mul_le_mul ht this
  omega

section Loop

variable (C : MembershipCode O)

/-- The flag words of the keys. -/
abbrev hyperKeyList {N : ℕ} (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) :
    List (List ℕ) :=
  (List.range K.length).map (CoSet.vflags ∘ fun k => (K.getD k hyperDflt).2 ∩ A₁)

/-- The invariant of the keys after `k` hyperedges (keys at `f`, sets from `f + 1 + t`). -/
def KInv {N : ℕ} (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N)))
    (z₀ : Data (7 + (41 + bkH C))) (f : ℕ) (w : ℕ) (k : ℕ) (y : Data (7 + (41 + bkH C))) :
    Prop :=
  y.regs coFr = f + 1 + K.length + k * HyperSplitW.alloc N ∧
    (∀ k' (_ : k' < k) (hk : k' < K.length),
      y.mem (f + 1 + k') = f + 1 + K.length + k' * HyperSplitW.alloc N ∧
      VSetAt w y.mem (f + 1 + K.length + k' * HyperSplitW.alloc N) (K[k'].2 ∩ A₁)
        (y.regs coFr)) ∧
    (∀ c < f + 1, y.mem c = z₀.mem c) ∧
    ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rt → r ≠ ru → r ≠ rk → r ≠ coFr →
      y.regs r = z₀.regs r

set_option maxHeartbeats 8000000 in
theorem keys_step {w N f Pk Pa1 : ℕ} {A₁ : Finset (Fin N)} {K : List (LCoset N × Finset (Fin N))}
    {z₀ : Data (7 + (41 + bkH C))} (hK : HyperListAt w z₀.mem Pk K f)
    (hA₁ : VSetAt w z₀.mem Pa1 A₁ f) (hrK : z₀.regs rK = Pk) (hrA : z₀.regs rA1 = Pa1)
    (hKs : z₀.regs rKs = f) (hone : z₀.regs rone = 1) (htwo : z₀.regs rtwo = 2)
    (hfit : Fits w (f + keysAlloc N K.length))
    (y : Data (7 + (41 + bkH C))) (hy : KInv C A₁ K z₀ f w (y.regs rk) y)
    (hlt : y.regs rk < K.length) :
    ∃ z, ExecWithin w (keysBody C) y z (HyperSplitW.time N + 18) ∧
      KInv C A₁ K z₀ f w (y.regs rk + 1) z ∧ z.regs rk = y.regs rk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs rk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yfr, hdone, hlow, yregs⟩ := hy
  have hal : keysAlloc N K.length = 1 + K.length + K.length * HyperSplitW.alloc N := rfl
  have hsa : HyperSplitW.alloc N = 2 * N + 2 := rfl
  have hKf := hK.1
  have hA₁f := hA₁.1
  obtain ⟨dx1, dx2, dx3, -⟩ := startRoles C
  have ylo : ∀ c < f, y.mem c = z₀.mem c := fun c hc => hlow c (by omega)
  have yK : y.regs rK = Pk := by rw [yregs rK (by simp) (by simp) (by simp) (by simp) (by simp), hrK]
  have yA : y.regs rA1 = Pa1 := by
    rw [yregs rA1 (by simp) (by simp) (by simp) (by simp) (by simp), hrA]
  have yKs : y.regs rKs = f := by
    rw [yregs rKs (by simp) (by simp) (by simp) (by simp) (by simp), hKs]
  have yone : y.regs rone = 1 := by
    rw [yregs rone (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs rtwo = 2 := by
    rw [yregs rtwo (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  obtain ⟨Sp, hSp⟩ : ∃ v, z₀.mem (Pk + 2 + 2 * k) = v := ⟨_, rfl⟩
  have hS : VSetAt w z₀.mem Sp K[k].2 f := by rw [← hSp]; exact (hK.2.2 k hlt).2
  have ySp : y.mem (Pk + (k + k + 2)) = Sp := by
    rw [ylo _ (by omega), ← hSp]; congr 1; omega
  set F := f + 1 + K.length + k * HyperSplitW.alloc N with hF
  have hkF : k * HyperSplitW.alloc N + HyperSplitW.alloc N ≤ K.length * HyperSplitW.alloc N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  have fK : Fits w (Pk + (k + k + 2)) := hfit.of_le (by omega)
  have fF : Fits w (F + HyperSplitW.alloc N) := hfit.of_le (by omega)
  unfold keysBody
  wram_exec [hk, ytwo, yK, ySp, yA, yfr]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (HyperSplitW.exec (z₁.comap (b24 C)) (N := N) (f := F) (X := K[k].2) (Y := A₁)
      (by show z₁.regs xFr = F; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs xPx) K[k].2 F
          have e : z₁.regs xPx = Sp := by subst hz₁; wram_simp
          rw [em₁, e]; exact (hS.mono_mem ylo).mono (by omega))
      (by show VSetAt w z₁.mem (z₁.regs xPy) A₁ F
          have e : z₁.regs xPy = Pa1 := by subst hz₁; wram_simp
          rw [em₁, e]; exact (hA₁.mono_mem ylo).mono (by omega))
      (fF.of_le le_rfl))
    renamed (abank_injective C _) with u₁ ⟨⟨hr1₁, -, hI₁, -, -, -, -, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hr1₁' : u₁.regs xR1 = F := hr1₁
  have hfr₁' : u₁.regs xFr = F + HyperSplitW.alloc N := hfr₁
  have hI₁' : VSetAt w u₁.mem F (K[k].2 ∩ A₁) (u₁.regs xFr) := hI₁
  rw [hfr₁'] at hI₁'
  have hR1a : u₁.regs (abank C (le_24 C) HyperSplitW.res1) = F := hr1₁
  have hFa : u₁.regs (abank C (le_24 C) HyperSplitW.frontier) = F + HyperSplitW.alloc N := hfr₁
  have u₁low : ∀ c < F, u₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁Ks : u₁.regs rKs = f := by rw [k₁ rKs (by simp)]; subst hz₁; wram_simp [yKs]
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [yone]
  have u₁k : u₁.regs rk = k := by rw [k₁ rk (by simp)]; subst hz₁; wram_simp [hk]
  have fk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [u₁Ks, u₁one, u₁k, hr1₁', hfr₁', hR1a, hFa]
  refine ⟨⟨by wram_simp; rw [hF, Nat.succ_mul]; omega, fun k' hk' hk'K => ?_,
    fun c hc => by wram_simp; rw [u₁low c (by omega), hlow c hc],
    fun r hr h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
    · obtain ⟨d1, d2⟩ := hdone k' hk' hk'K
      rw [yfr] at d2
      have hk'F : f + 1 + K.length + k' * HyperSplitW.alloc N + HyperSplitW.alloc N ≤ F := by
        have := Nat.mul_le_mul_right (HyperSplitW.alloc N) (show k' + 1 ≤ k from hk')
        rw [Nat.succ_mul] at this; omega
      refine ⟨by wram_simp; rw [u₁low _ (by omega), d1], ?_⟩
      wram_simp
      refine (VSetAt.frame ((d2.mono_mem u₁low).mono (by omega)) fun c h₁ h₂ => ?_)
      rw [Function.update_of_ne (by omega)]
    · refine ⟨by wram_simp; rfl, ?_⟩
      wram_simp
      exact VSetAt.frame hI₁' fun c h₁ h₂ => by rw [Function.update_of_ne (by omega)]
  · wram_simp
    rw [k₁ r hr]; subst hz₁; wram_simp
    exact yregs r hr h₁ h₂ h₃ h₄

set_option maxHeartbeats 8000000 in
/-- **The keys of the bundles on the word RAM**: from the hypergraph `K` at `rK` (`HyperListAt`)
and `A₁` at `rA1` (`VSetAt`) below the frontier `f`, the list of the flag words of `S_k ∩ A₁`
(`WordListListAt`, in the order of `K`) at `f`, left in `rKs`. -/
theorem keys_exec {w N f Pk Pa1 : ℕ} (x : Data (7 + (41 + bkH C))) {A₁ : Finset (Fin N)}
    {K : List (LCoset N × Finset (Fin N))} (hf : x.regs coFr = f) (hrK : x.regs rK = Pk)
    (hrA : x.regs rA1 = Pa1) (htK : x.regs rtK = K.length) (hone : x.regs rone = 1)
    (htwo : x.regs rtwo = 2) (hK : HyperListAt w x.mem Pk K f) (hA₁ : VSetAt w x.mem Pa1 A₁ f)
    (hfit : Fits w (f + keysAlloc N K.length)) :
    ∃ y, ExecWithin w (keysCode C) x y (keysTime N K.length) ∧ y.regs rKs = f ∧
      WordListListAt w y.mem f (hyperKeyList A₁ K) (y.regs coFr) ∧
      y.regs coFr = f + keysAlloc N K.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rKs → r ≠ rt → r ≠ ru → r ≠ rk →
        r ≠ coFr → y.regs r = x.regs r := by
  have hal : keysAlloc N K.length = 1 + K.length + K.length * HyperSplitW.alloc N := rfl
  have htm : keysTime N K.length = K.length * (HyperSplitW.time N + 20) + 20 := rfl
  have hKf := hK.1
  have f1 : Fits w (f + 1 + K.length) := hfit.of_le (by omega)
  unfold keysCode
  wram_exec [hf, htK, hone]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁k : z₁.regs rk = 0 := by subst hz₁; wram_simp
  have z₁m : ∀ c, c ≠ f → z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁f : z₁.mem f = K.length := by subst hz₁; wram_simp
  have z₁low : ∀ c < f, z₁.mem c = x.mem c := fun c hc => z₁m c (by omega)
  have hI : KInv C A₁ K z₁ f w (z₁.regs rk) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp; omega, fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun c _ => rfl, fun r _ _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂fr, hdone, hlow, y₂regs⟩, y₂k⟩ :=
    ExecWithin.loop_count (index := rk) (limit := rtK) (body := keysBody C) (N := K.length)
      (T := HyperSplitW.time N + 18) (KInv C A₁ K z₁ f w)
      (fun z hz => by
        rw [hz.2.2.2 rtK (by simp) (by simp) (by simp) (by simp) (by simp)]
        subst hz₁; wram_simp [htK])
      (keys_step C (z₀ := z₁) ((hK.mono_mem z₁low).mono (by omega))
        ((hA₁.mono_mem z₁low).mono (by omega)) (by subst hz₁; wram_simp [hrK])
        (by subst hz₁; wram_simp [hrA]) (by subst hz₁; wram_simp) (by subst hz₁; wram_simp [hone])
        (by subst hz₁; wram_simp [htwo]) hfit)
      (by omega) hI
  rw [z₁k, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have hy₂Ks : y₂.regs rKs = f := by
    rw [y₂regs rKs (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp
  refine ⟨by rw [htm, show HyperSplitW.time N + 18 + 2 = HyperSplitW.time N + 20 by omega]; omega,
    hy₂Ks, ⟨by simp only [hyperKeyList, List.length_map, List.length_range]; omega, ?_,
    fun i hi => ?_⟩, by rw [y₂fr, hal]; omega,
    fun c hc => by rw [hlow c (by omega), z₁low c hc], fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · rw [hlow f (by omega), z₁f]; simp
  · simp only [List.length_map, List.length_range] at hi
    obtain ⟨d1, d2⟩ := hdone i hi hi
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [d1, List.getD_eq_getElem _ _ hi]
    exact CoSet.vsetAt_iff_wordListAt.1 d2
  · rw [y₂regs r hr h₂ h₃ h₄ h₅]; subst hz₁; wram_simp

end Loop

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
