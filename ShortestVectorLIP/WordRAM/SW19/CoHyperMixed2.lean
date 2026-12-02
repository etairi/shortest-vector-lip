import ShortestVectorLIP.WordRAM.SW19.CoHyperMixed

/-!
# [SW19, Lemma 12] on the word RAM: the classes of the case `1 < s < t`, part 2 (M9, W4)

Part 2 of the computation of `hyperMixedOf (ser O) A₁ A₂ bs ans`: the entries `(→Θᵢ, →Rᵢ)`
(`PairListAt`) and the keys `κᵢ` (`WordListListAt`) copied from the chain of part 1
(`mix2Code`), the ordered partition (`OrdClassesW`), and the chain of the instances
`[→x, →next]` of the classes built back to front (`mix3Code`, `HyperInstChainAt`). It proves no
numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

/-! ### Level F: the instances of the classes by index -/

section LevelF

variable {N : ℕ}

/-- The index classes of the bundles by their keys. -/
abbrev mixIdxClasses (O : MembershipOracle) (A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N)) : List (List ℕ) :=
  ordClasses (mixKey O A₂ bs ans) (List.range bs.length)

/-- **The instances of the classes by index.** -/
theorem hyperMixedOf_eq_idx (O : MembershipOracle) (A₁ A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N))
    (hlen : ans.length = bs.length) :
    hyperMixedOf (ser O) A₁ A₂ bs ans = (mixIdxClasses O A₂ bs ans).map fun cl =>
      ⟨cl.map fun i => (ans.getD i mixDflt, hyperBundleKey A₁ (bs.getD i [])), A₁⟩ := by
  have hz : bs.zip ans = (List.range bs.length).map fun i => (bs.getD i [], ans.getD i mixDflt) := by
    conv_lhs => rw [← hyper_map_getD_range bs [], ← hyper_map_getD_range ans mixDflt, hlen]
    rw [List.zip_map']
  rw [hyperMixedOf, hz, CoSet.ordClasses_map, List.map_map]
  refine List.map_congr_left fun cl _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- **The classes of parallel entries and keys** (`OrdClassesW`) are the index classes read in the
entries. -/
theorem hyper_ordClasses_pairs (t : ℕ) (P : ℕ → ℕ × ℕ) (key : ℕ → List ℕ) :
    (ordClasses Prod.snd (((List.range t).map P).zip ((List.range t).map key))).map
        (List.map Prod.fst) = (ordClasses key (List.range t)).map (List.map P) := by
  rw [List.zip_map', CoSet.ordClasses_map, List.map_map]
  refine List.map_congr_left fun cl _ => ?_
  rw [Function.comp_apply, List.map_map]
  rfl

end LevelF

/-! ### Level W: pairs of pointers and hypergraphs -/

section Pairs

variable {w : ℕ} {m : ℕ → ℕ} {N : ℕ}

/-- **A list of pairs of pointers to cosets and sets** is a stored hypergraph. -/
theorem hyperListAt_of_ptrs {q f : ℕ} {P : ℕ → ℕ × ℕ} {T : ℕ → LCoset N}
    {R : ℕ → Finset (Fin N)} {cl : List ℕ}
    (hP : ∀ i ∈ cl, LCosetAt w m (P i).1 (T i) f ∧ VSetAt w m (P i).2 (R i) f)
    (h : CoSet.PairListAt w m q (cl.map P) f) :
    HyperListAt w m q (cl.map fun i => (T i, R i)) f := by
  obtain ⟨hq, hlen, hcells⟩ := h
  refine ⟨by simpa using hq, by simpa using hlen, fun j hj => ?_⟩
  simp only [List.length_map] at hj
  have hc := hcells j (by simpa using hj)
  simp only [List.getElem_map] at hc ⊢
  rw [hc.1, hc.2]
  exact hP _ (List.getElem_mem hj)

end Pairs

variable {O : MembershipOracle}

/-! ### The entries, the keys, the classes -/

section Program2

variable (C : MembershipCode O)

/-- `OrdClassesW` in the bank. -/
def ordCode : Code .standard (7 + (41 + bkH C)) := CoSet.OrdClassesW.program.rename (b80 C)

/-- One node of the chain: the entry `(→Θ, →R)` and the key `→κ`. -/
def mix2Body : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← rk + rk; rt ← rE + rt; rt ← rt + rone; ru ← rcur + rone; ru ← *ru; *rt ← ru;
  rt ← rt + rone; ru ← rcur + rtwo; ru ← *ru; *rt ← ru;
  rt ← rKs + rone; rt ← rt + rk; ru ← *rcur; *rt ← ru;
  rt ← rcur + rthree; rcur ← *rt; rk ← rk + rone ]

/-- All nodes. -/
def mix2Loop : Code .standard (7 + (41 + bkH C)) := .loop (.lt rk rs) (mix2Body C)

/-- **The entries and the keys** (`[s, Θ₀, R₀, …]`, `[s, →κ₀, …]`), then the ordered partition. -/
def mix2Code : Code .standard (7 + (41 + bkH C)) := ram[
  rE ← coFr; *rE ← rs; rt ← rs + rs; rt ← rE + rt; rKs ← rt + rone; *rKs ← rs; rt ← rKs + rone;
  rt ← rt + rs; coFr ← rt; rcur ← rch; rk ← #0; ⟪mix2Loop C⟫;
  cPe ← rE; cPk ← rKs; cFr ← coFr; ⟪ordCode C⟫; rL ← cRes; coFr ← cFr ]

end Program2

/-- The bound on the lengths of the keys (`length_ser_le`). -/
def mixL {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) : ℕ :=
  (bs.map fun b => (N * N * N + N + 3) * mixObjSize A₂ b).sum

/-- The cells of `mix2Code`. -/
def mix2Alloc (s : ℕ) : ℕ := 2 + 3 * s + CoSet.OrdClassesW.alloc s

/-- The instruction bound of `mix2Code`. -/
def mix2Time {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) : ℕ :=
  bs.length * 25 + CoSet.OrdClassesW.time bs.length (mixL A₂ bs) + 30

section Loop2

variable (C : MembershipCode O)

/-- The invariant of the copy after `k` nodes (`m₀` the memory with the chain at `Hd`, the entries
at `E`, the keys at `E + 1 + 2s`). -/
def C2Inv (m₀ : ℕ → ℕ) (Hd E s : ℕ) (z₀ : Data (7 + (41 + bkH C))) (k : ℕ)
    (y : Data (7 + (41 + bkH C))) : Prop :=
  y.regs rcur = mixCell m₀ Hd k ∧
    (∀ k' < k, y.mem (E + 1 + 2 * k') = m₀ (mixCell m₀ Hd k' + 1) ∧
      y.mem (E + 2 + 2 * k') = m₀ (mixCell m₀ Hd k' + 2) ∧
      y.mem (E + 1 + 2 * s + 1 + k') = m₀ (mixCell m₀ Hd k')) ∧
    (∀ c < E + 1, y.mem c = z₀.mem c) ∧ y.mem (E + 1 + 2 * s) = z₀.mem (E + 1 + 2 * s) ∧
    ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rt → r ≠ ru → r ≠ rcur → r ≠ rk →
      y.regs r = z₀.regs r

set_option maxHeartbeats 8000000 in
theorem mix2_step {w N Hd E s : ℕ} {l : List (List ℕ × LCoset N × Finset (Fin N))}
    {m₀ : ℕ → ℕ} {z₀ : Data (7 + (41 + bkH C))} (hl : l.length = s)
    (hch : MixChainAt w m₀ Hd l E) (hm₀ : ∀ c < E, z₀.mem c = m₀ c) (hE : z₀.regs rE = E) (hKs : z₀.regs rKs = E + 1 + 2 * s) (hone : z₀.regs rone = 1)
    (htwo : z₀.regs rtwo = 2) (hthree : z₀.regs rthree = 3) (hfit : Fits w (E + 2 + 3 * s))
    (y : Data (7 + (41 + bkH C))) (hy : C2Inv C m₀ Hd E s z₀ (y.regs rk) y)
    (hlt : y.regs rk < s) :
    ∃ z, ExecWithin w (mix2Body C) y z 20 ∧ C2Inv C m₀ Hd E s z₀ (y.regs rk + 1) z ∧
      z.regs rk = y.regs rk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs rk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ycur, hdone, hlow, hKsm, yregs⟩ := hy
  obtain ⟨hcf, -, -, -⟩ := hch.cell k (by omega)
  set c := mixCell m₀ Hd k with hc
  have yE : y.regs rE = E := by rw [yregs rE (by simp) (by simp) (by simp) (by simp) (by simp), hE]
  have yKs : y.regs rKs = E + 1 + 2 * s := by
    rw [yregs rKs (by simp) (by simp) (by simp) (by simp) (by simp), hKs]
  have yone : y.regs rone = 1 := by
    rw [yregs rone (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs rtwo = 2 := by
    rw [yregs rtwo (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  have ythree : y.regs rthree = 3 := by
    rw [yregs rthree (by simp) (by simp) (by simp) (by simp) (by simp), hthree]
  have m1 : y.mem (c + 1) = m₀ (c + 1) := by rw [hlow _ (by omega), hm₀ _ (by omega)]
  have m2 : y.mem (c + 2) = m₀ (c + 2) := by rw [hlow _ (by omega), hm₀ _ (by omega)]
  have m0 : y.mem c = m₀ c := by rw [hlow _ (by omega), hm₀ _ (by omega)]
  have m3 : y.mem (c + 3) = mixCell m₀ Hd (k + 1) := by
    rw [hlow _ (by omega), hm₀ _ (by omega), mixCell_succ]
  have fE : Fits w (E + 1 + 2 * s + 1 + k) := hfit.of_le (by omega)
  have fc : Fits w (c + 3) := hfit.of_le (by omega)
  unfold mix2Body
  wram_exec [hk, yE, yone, ycur, m1, ytwo, m2, yKs, m0, ythree, m3]
  refine ⟨⟨by wram_simp, fun k' hk' => ?_, fun a ha => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ => ?_⟩,
    by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
    · obtain ⟨d1, d2, d3⟩ := hdone k' hk'
      refine ⟨?_, ?_, ?_⟩ <;> wram_simp <;> assumption
    · refine ⟨?_, ?_, ?_⟩ <;> wram_simp <;> rfl
  · wram_simp; exact hlow a ha
  · wram_simp; exact hKsm
  · wram_simp; exact yregs r hr h₁ h₂ h₃ h₄

/-- The keys of the bundles are at most `mixL` long. -/
theorem length_mixKey_le {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N))))
    (ans : List (LCoset N)) {i : ℕ} (hi : i < bs.length) :
    (mixKey O A₂ bs ans i).length ≤ mixL A₂ bs := by
  rw [mixKey_eq]
  refine (Algorithm.SW19.length_ser_le O _).trans ?_
  rw [objSize_relabelObj, List.getD_eq_getElem _ _ hi]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)

/-- The entry pointers of node `k` of the chain of keys. -/
abbrev mixPtrs (m : ℕ → ℕ) (Hd k : ℕ) : ℕ × ℕ := (m (mixCell m Hd k + 1), m (mixCell m Hd k + 2))

set_option maxHeartbeats 16000000 in
/-- **The entries, the keys, and the classes on the word RAM.** -/
theorem mix2_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f Hd N : ℕ}
    {A₁ A₂ : Finset (Fin N)} {bs : List (List (LCoset N × Finset (Fin N)))} {ans : List (LCoset N)}
    (hf : x.regs coFr = f) (hrs : x.regs rs = bs.length) (hch : x.regs rch = Hd)
    (hone : x.regs rone = 1) (htwo : x.regs rtwo = 2) (hthree : x.regs rthree = 3)
    (hmix : MixChainAt w x.mem Hd ((List.range bs.length).map (mixEntry O A₁ A₂ bs ans)) f)
    (hfit : Fits w (f + mix2Alloc bs.length)) :
    ∃ y, ExecWithin w (mix2Code C) x y (mix2Time A₂ bs) ∧
      CoSet.PairListListAt w y.mem (y.regs rL)
        ((mixIdxClasses O A₂ bs ans).map (List.map (mixPtrs x.mem Hd))) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + mix2Alloc bs.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rE → r ≠ rt → r ≠ ru → r ≠ rKs →
        r ≠ rcur → r ≠ rk → r ≠ rL → r ≠ coFr → y.regs r = x.regs r := by
  set s := bs.length with hs
  have hal : mix2Alloc s = 2 + 3 * s + CoSet.OrdClassesW.alloc s := rfl
  have htm : mix2Time A₂ bs = s * 25 + CoSet.OrdClassesW.time s (mixL A₂ bs) + 30 := rfl
  have hlen : ((List.range s).map (mixEntry O A₁ A₂ bs ans)).length = s := by simp
  have fE : Fits w (f + 2 + 3 * s) := hfit.of_le (by omega)
  obtain ⟨dc1, dc2, dc3⟩ := bundRoles C
  unfold mix2Code
  wram_exec [hf, hrs, hone, hch]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁k : z₁.regs rk = 0 := by subst hz₁; wram_simp
  have z₁low : ∀ c < f, z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have hI : C2Inv C x.mem Hd f s z₁ (z₁.regs rk) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp; rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun c _ => rfl, rfl, fun r _ _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨-, hdone, hlow, hKsm, y₂regs⟩, y₂k⟩ :=
    ExecWithin.loop_count (index := rk) (limit := rs) (body := mix2Body C) (N := s) (T := 20)
      (C2Inv C x.mem Hd f s z₁)
      (fun z hz => by
        rw [hz.2.2.2.2 rs (by simp) (by simp) (by simp) (by simp) (by simp)]
        subst hz₁; wram_simp [hrs])
      (mix2_step C (m₀ := x.mem) (z₀ := z₁) hlen hmix z₁low (by subst hz₁; wram_simp)
        (by subst hz₁; wram_simp; omega) (by subst hz₁; wram_simp [hone])
        (by subst hz₁; wram_simp [htwo]) (by subst hz₁; wram_simp [hthree]) fE)
      (by omega) hI
  rw [z₁k, Nat.sub_zero] at hy₂
  have y₂r : ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rt → r ≠ ru → r ≠ rcur → r ≠ rk →
      ∀ v, z₁.regs r = v → y₂.regs r = v := fun r h0 h1 h2 h3 h4 v hv => by
    rw [y₂regs r h0 h1 h2 h3 h4, hv]
  have y₂E : y₂.regs rE = f := y₂r rE (by simp) (by simp) (by simp) (by simp) (by simp) _
    (by subst hz₁; wram_simp)
  have y₂Ks : y₂.regs rKs = f + 1 + 2 * s := y₂r rKs (by simp) (by simp) (by simp) (by simp)
    (by simp) _ (by subst hz₁; wram_simp; omega)
  have y₂fr : y₂.regs coFr = f + 2 + 3 * s := y₂r coFr (by simp) (by simp) (by simp) (by simp)
    (by simp) _ (by subst hz₁; wram_simp; omega)
  have y₂f : y₂.mem f = s := by rw [hlow f (by omega)]; subst hz₁; wram_simp
  have y₂Ksm : y₂.mem (f + 1 + 2 * s) = s := by rw [hKsm]; subst hz₁; wram_simp
  have y₂low : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hlow c (by omega), z₁low c hc]
  have hcells := hmix.cell
  simp only [hlen] at hcells
  have hes : CoSet.PairListAt w y₂.mem f ((List.range s).map (mixPtrs x.mem Hd)) (f + 2 + 3 * s) := by
    refine ⟨by simp; omega, by simp [y₂f], fun k hk => ?_⟩
    simp only [List.length_map, List.length_range] at hk
    obtain ⟨d1, d2, -⟩ := hdone k hk
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨d1, d2⟩
  have hks : WordListListAt w y₂.mem (f + 1 + 2 * s) ((List.range s).map (mixKey O A₂ bs ans))
      (f + 2 + 3 * s) := by
    refine ⟨by simp; omega, by simp [y₂Ksm], fun k hk => ?_⟩
    simp only [List.length_map, List.length_range] at hk
    obtain ⟨-, -, d3⟩ := hdone k hk
    obtain ⟨-, hw₁, -, -⟩ := hcells k hk
    simp only [List.getElem_map, List.getElem_range] at hw₁ ⊢
    rw [d3]
    exact (hw₁.mono_mem y₂low).mono (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂E, y₂Ks, y₂fr]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = y₂.mem := by subst hz₃; rfl
  wram_call (CoSet.OrdClassesW.exec hw (z₃.comap (b80 C)) (f := f + 2 + 3 * s) (ℓ := mixL A₂ bs)
      (es := (List.range s).map (mixPtrs x.mem Hd)) (ks := (List.range s).map (mixKey O A₂ bs ans))
      (by show z₃.regs cFr = _; subst hz₃; wram_simp)
      (by show CoSet.PairListAt w z₃.mem (z₃.regs cPe) _ _
          have e : z₃.regs cPe = f := by subst hz₃; wram_simp
          rw [em₃, e]; exact hes)
      (by show WordListListAt w z₃.mem (z₃.regs cPk) _ _
          have e : z₃.regs cPk = f + 1 + 2 * s := by subst hz₃; wram_simp
          rw [em₃, e]; exact hks)
      (by simp)
      (by intro κ hκ
          simp only [List.mem_map, List.mem_range] at hκ
          obtain ⟨i, hi, rfl⟩ := hκ
          exact length_mixKey_le A₂ bs ans hi)
      (hfit.of_le (by simp; omega)))
    renamed (abank_injective C _) with u₃ ⟨⟨hlo₃, hcl₃, hhi₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l' => abank_ne C _ l' j hj
  have hcl₃' : CoSet.PairListListAt w u₃.mem (u₃.regs cRes)
      ((ordClasses Prod.snd (((List.range s).map (mixPtrs x.mem Hd)).zip
        ((List.range s).map (mixKey O A₂ bs ans)))).map (List.map Prod.fst)) (u₃.regs cFr) := hcl₃
  rw [hyper_ordClasses_pairs] at hcl₃'
  have hhi₃' : u₃.regs cFr ≤ f + 2 + 3 * s +
      CoSet.OrdClassesW.alloc ((List.range s).map (mixKey O A₂ bs ans)).length := hhi₃
  simp only [List.length_map, List.length_range] at hhi₃'
  have hlo₃' : f + 2 + 3 * s ≤ u₃.regs cFr := by
    have := hcl₃'.1; have : f + 2 + 3 * s ≤ u₃.regs cRes := hlo₃; omega
  have hRa : u₃.regs (abank C (le_80 C) CoSet.BundlesW.res) = u₃.regs cRes := rfl
  have hFa : u₃.regs (abank C (le_80 C) CoSet.BundlesW.frontier) = u₃.regs cFr := rfl
  have hot : CoSet.OrdClassesW.time ((List.range s).map (mixKey O A₂ bs ans)).length
      (mixL A₂ bs) = CoSet.OrdClassesW.time s (mixL A₂ bs) := by simp
  wram_exec
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · wram_simp; exact hcl₃'
  · wram_simp; rw [hmem₃ c (by omega), em₃, y₂low c hc]
  · wram_simp
    rw [k₃ r hr]; subst hz₃; wram_simp
    rw [y₂regs r hr h₂ h₃ h₅ h₆]; subst hz₁; wram_simp

end Loop2

/-! ### The chain of the instances of the classes -/

section Program3

variable (C : MembershipCode O)

/-- One class `c = r - 1 - k`: the block `[→x, →next, →class, →A₁]` (`x` its last two cells). -/
def mix3Body : Code .standard (7 + (41 + bkH C)) := ram[
  rp2 ← rlen - rone; rp2 ← rp2 - rk; rt ← rL + rone; rt ← rt + rp2; ru ← *rt;
  rt ← coFr; rv ← rt + rtwo; *rt ← rv; rv ← rt + rone; *rv ← rch; rv ← rv + rone; *rv ← ru;
  rv ← rv + rone; *rv ← rA1; rch ← rt; rv ← rv + rone; coFr ← rv; rk ← rk + rone ]

/-- All classes, from the last to the first. -/
def mix3Loop : Code .standard (7 + (41 + bkH C)) := .loop (.lt rk rlen) (mix3Body C)

/-- **The chain of the instances of the classes**, then the request of the first one with the
frame `[3, 2, N, →next, r - 1]`, or the answer `Δρ` for no class. -/
def mix3Code : Code .standard (7 + (41 + bkH C)) := ram[
  rlen ← *rL; rch ← rzero; rk ← #0; ⟪mix3Loop C⟫;
  if rlen = rzero then [
    coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rD; rt ← rt + rone; coFr ← rt ]
  else [
    ru ← *rch; rnx ← rch + rone; rnx ← *rnx;
    rq ← coFr; *rq ← rthree; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← ru; rt ← rt + rone;
    *rt ← rD;
    rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rtwo; rt ← rt + rone; *rt ← rN;
    rt ← rt + rone; *rt ← rnx; rt ← rt + rone; rlen ← rlen - rone; *rt ← rlen;
    coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
    rt ← rt + rone; coFr ← rt ] ]

end Program3

/-- The instruction bound of `mix3Code` (`r` classes). -/
def mix3Time (r : ℕ) : ℕ := r * 25 + 50

/-- The cells of `mix3Code`. -/
def mix3Alloc (r : ℕ) : ℕ := 4 * r + 12

section Loop3

variable (C : MembershipCode O)

/-- The invariant of the chain of the instances after `k` classes (from the back). -/
def M3Inv {N : ℕ} (insts : List (HyperInst N)) (z₀ : Data (7 + (41 + bkH C))) (F₀ w k : ℕ)
    (y : Data (7 + (41 + bkH C))) : Prop :=
  y.regs coFr = F₀ + 4 * k ∧
    HyperInstChainAt w y.mem (y.regs rch) (insts.drop (insts.length - k)) (y.regs coFr) ∧
    (∀ c < F₀, y.mem c = z₀.mem c) ∧
    ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rp2 → r ≠ rt → r ≠ ru → r ≠ rv → r ≠ rch →
      r ≠ coFr → r ≠ rk → y.regs r = z₀.regs r

set_option maxHeartbeats 8000000 in
theorem mix3_step {w N F₀ Lc Pa1 : ℕ} {A₁ : Finset (Fin N)} {insts : List (HyperInst N)}
    {z₀ : Data (7 + (41 + bkH C))} (hA : ∀ y ∈ insts, y.A = A₁)
    (hcls : HyperListListAt w z₀.mem Lc (insts.map HyperInst.K) F₀)
    (hA₁ : VSetAt w z₀.mem Pa1 A₁ F₀) (hrL : z₀.regs rL = Lc) (hrA1 : z₀.regs rA1 = Pa1)
    (hlen : z₀.regs rlen = insts.length) (hone : z₀.regs rone = 1) (htwo : z₀.regs rtwo = 2)
    (hfit : Fits w (F₀ + 4 * insts.length))
    (y : Data (7 + (41 + bkH C))) (hy : M3Inv C insts z₀ F₀ w (y.regs rk) y)
    (hlt : y.regs rk < insts.length) :
    ∃ z, ExecWithin w (mix3Body C) y z 18 ∧ M3Inv C insts z₀ F₀ w (y.regs rk + 1) z ∧
      z.regs rk = y.regs rk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs rk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yfr, ych, ylow, yregs⟩ := hy
  set c := insts.length - 1 - k with hc
  have hcl : c < insts.length := by omega
  obtain ⟨hLf, hLlen, hLK⟩ := hcls
  simp only [List.length_map] at hLf hLlen
  have hKc := hLK c (by simpa using hcl)
  simp only [List.getElem_map] at hKc
  obtain ⟨Kp, hKp⟩ : ∃ v, z₀.mem (Lc + 1 + c) = v := ⟨_, rfl⟩
  rw [hKp] at hKc
  have yK : y.mem (Lc + (insts.length - 1 - k) + 1) = Kp := by
    rw [ylow _ (by omega), ← hKp]; congr 1; omega
  have yL : y.regs rL = Lc := by
    rw [yregs rL (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hrL]
  have yA1 : y.regs rA1 = Pa1 := by
    rw [yregs rA1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hrA1]
  have ylen : y.regs rlen = insts.length := by
    rw [yregs rlen (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hlen]
  have yone : y.regs rone = 1 := by
    rw [yregs rone (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hone]
  have ytwo : y.regs rtwo = 2 := by
    rw [yregs rtwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), htwo]
  have hdrop : insts.drop (insts.length - (k + 1)) = insts[c] :: insts.drop (insts.length - k) := by
    rw [show insts.length - (k + 1) = c by omega, List.drop_eq_getElem_cons hcl]
    congr 2; omega
  have hAc : insts[c].A = A₁ := hA _ (List.getElem_mem hcl)
  have hKc₁ : HyperListAt w y.mem Kp insts[c].K (F₀ + 4 * k) :=
    (hKc.mono_mem ylow).mono (by omega)
  have hA₁₁ : VSetAt w y.mem Pa1 A₁ (F₀ + 4 * k) := (hA₁.mono_mem ylow).mono (by omega)
  have fE : Fits w (F₀ + 4 * k + 4) := hfit.of_le (by omega)
  have fL : Fits w (Lc + (insts.length - 1 - k) + 1) := hfit.of_le (by omega)
  unfold mix3Body
  wram_exec [ylen, yone, hk, yL, yK, yfr, ytwo, yA1]
  refine ⟨⟨by wram_simp; omega, ?_, fun a ha => by wram_simp; exact ylow a ha,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp; exact yregs r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩,
    by wram_simp⟩
  wram_simp
  rw [hdrop]
  refine ⟨by omega, ?_, ?_⟩
  · sw19co_upd
    rw [hyperUpd_eq _ (by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · have yK' : y.mem (Lc + 1 + (insts.length - 1 - k)) = Kp := by
        rw [ylow _ (by omega), ← hKp]
      sw19co_upd
      rw [hyperUpd_eq _ (by omega), yK']
      refine (hKc₁.mono_mem ?_).mono ?_
      · intro a ha; sw19co_upd
      · omega
    · rw [hyperUpd_eq _ (by omega), hAc]
      refine (hA₁₁.mono_mem ?_).mono ?_
      · intro a ha; sw19co_upd
      · omega
  · sw19co_upd
    rw [hyperUpd_eq _ (by omega)]
    refine (ych.mono_mem ?_).mono ?_
    · intro a ha; sw19co_upd
    · omega

set_option maxHeartbeats 16000000 in
/-- **The chain of the instances of the classes on the word RAM**, then the first request of the
iterated instance (`hyperIterHypStart`). -/
theorem mix3_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f N Lc Pa1 Pd : ℕ}
    {A₁ : Finset (Fin N)} {D : LCoset N} {insts : List (HyperInst N)}
    (hA : ∀ y ∈ insts, y.A = A₁) (hf : x.regs coFr = f) (hrL : x.regs rL = Lc)
    (hrA1 : x.regs rA1 = Pa1) (hrD : x.regs rD = Pd) (hN : x.regs rN = N)
    (hone : x.regs rone = 1) (hzero : x.regs rzero = 0) (htwo : x.regs rtwo = 2)
    (hthree : x.regs rthree = 3)
    (hcls : HyperListListAt w x.mem Lc (insts.map HyperInst.K) f)
    (hA₁ : VSetAt w x.mem Pa1 A₁ f) (hD : LCosetAt w x.mem Pd D f)
    (hfit : Fits w (f + mix3Alloc insts.length)) :
    ∃ y, ExecWithin w (mix3Code C) x y (mix3Time insts.length) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (hyperIterHypStart N insts D)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + mix3Alloc insts.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hal : mix3Alloc insts.length = 4 * insts.length + 12 := rfl
  have htm : mix3Time insts.length = insts.length * 25 + 50 := rfl
  have hLf := hcls.1
  have hLlen : x.mem Lc = insts.length := by have := hcls.2.1; simpa using this
  simp only [List.length_map] at hLf
  unfold mix3Code
  wram_exec [hrL, hLlen, hzero]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁k : z₁.regs rk = 0 := by subst hz₁; wram_simp
  have hI : M3Inv C insts z₁ f w (z₁.regs rk) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp [hf], ?_, fun c _ => rfl, fun r _ _ _ _ _ _ _ _ => rfl⟩
    rw [Nat.sub_zero, List.drop_length]; trivial
  obtain ⟨y₂, hy₂, ⟨y₂fr, y₂ch, y₂low, y₂regs⟩, y₂k⟩ :=
    ExecWithin.loop_count (index := rk) (limit := rlen) (body := mix3Body C)
      (N := insts.length) (T := 18) (M3Inv C insts z₁ f w)
      (fun z hz => by
        rw [hz.2.2.2 rlen (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp)]
        subst hz₁; wram_simp)
      (mix3_step C (z₀ := z₁) hA (by rw [em₁]; exact hcls) (by rw [em₁]; exact hA₁)
        (by subst hz₁; wram_simp [hrL]) (by subst hz₁; wram_simp [hrA1])
        (by subst hz₁; wram_simp) (by subst hz₁; wram_simp [hone])
        (by subst hz₁; wram_simp [htwo]) (hfit.of_le (by omega)))
      (by omega) hI
  rw [z₁k, Nat.sub_zero] at hy₂
  rw [Nat.sub_self, List.drop_zero] at y₂ch
  have y₂r : ∀ r : Fin (7 + (41 + bkH C)), r.val < 48 → r ≠ rp2 → r ≠ rt → r ≠ ru → r ≠ rv →
      r ≠ rch → r ≠ coFr → r ≠ rk → r ≠ rlen → y₂.regs r = x.regs r := by
    intro r h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [y₂regs r h0 h1 h2 h3 h4 h5 h6 h7]; subst hz₁; wram_simp
  have y₂len : y₂.regs rlen = insts.length := by
    rw [y₂regs rlen (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    subst hz₁; wram_simp
  have y₂lw : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [y₂low c hc, em₁]
  have hk : ∀ r : Fin (7 + (41 + bkH C)), r.val < 7 → r ≠ coFr → y₂.regs r = x.regs r :=
    fun r hr h => y₂r r (by omega) (fun e => by subst e; simp at hr)
      (fun e => by subst e; simp at hr) (fun e => by subst e; simp at hr)
      (fun e => by subst e; simp at hr) (fun e => by subst e; simp at hr) h
      (fun e => by subst e; simp at hr) (fun e => by subst e; simp at hr)
  have y₂one : y₂.regs rone = 1 := by
    rw [y₂r rone (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hone]
  have y₂zero : y₂.regs rzero = 0 := by
    rw [y₂r rzero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hzero]
  have y₂two : y₂.regs rtwo = 2 := by
    rw [y₂r rtwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), htwo]
  have y₂three : y₂.regs rthree = 3 := by
    rw [y₂r rthree (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hthree]
  have y₂N : y₂.regs rN = N := by
    rw [y₂r rN (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hN]
  have y₂D : y₂.regs rD = Pd := by
    rw [y₂r rD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hrD]
  have hD₂ : LCosetAt w y₂.mem Pd D (f + 4 * insts.length) :=
    (hD.mono_mem y₂lw).mono (by omega)
  rw [y₂fr] at y₂ch
  refine WP.of_execWithin hy₂ ?_
  cases insts with
  | nil =>
    have h0 : y₂.regs rlen = 0 := by rw [y₂len]; rfl
    wram_exec [h0, y₂zero, y₂fr, y₂one, y₂D]
    refine ⟨?_, by wram_simp; omega, by wram_simp; simp [mix3Alloc],
      fun c hc => by wram_simp; exact y₂lw c hc, fun j hj h₁ h₂ => by wram_simp; exact hk j hj h₁⟩
    show GYieldAt coRep (hyperStateAt O) w _ _ (.done ⟨N, D⟩) _
    refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ D _
    wram_simp
    exact (hD₂.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  | cons y₀ rest =>
    have hne : ¬ y₂.regs rlen = 0 := by rw [y₂len]; simp
    obtain ⟨Q, hQ⟩ : ∃ v, y₂.regs rch = v := ⟨_, rfl⟩
    rw [hQ] at y₂ch
    obtain ⟨hQf, hy0, hnext⟩ := y₂ch
    obtain ⟨Yp, hYp⟩ : ∃ v, y₂.mem Q = v := ⟨_, rfl⟩
    obtain ⟨Nx, hNx⟩ : ∃ v, y₂.mem (Q + 1) = v := ⟨_, rfl⟩
    rw [hYp] at hy0
    rw [hNx] at hnext
    have hlen' : y₂.regs rlen = rest.length + 1 := by rw [y₂len]; rfl
    have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
    have fl : Fits w (rest.length + 1) := hfit.of_le (by simp at hLf; omega)
    wram_exec [hne, y₂zero, hQ, hYp, hNx, y₂fr, y₂one, y₂two, y₂three, y₂N, y₂D, hlen']
    refine ⟨?_, by wram_simp; omega, by wram_simp; simp [mix3Alloc]; omega,
      fun c hc => by wram_simp; exact y₂lw c hc, fun j hj h₁ h₂ => by wram_simp; exact hk j hj h₁⟩
    show GYieldAt coRep (hyperStateAt O) w _ _ (.call (.hyper N y₀ D) (.iterHyp N rest)) _
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show HyperInstAt w _ _ y₀ _
        wram_simp
        exact (hy0.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ D _
        wram_simp
        exact (hD₂.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_, by wram_simp,
        by simp at hLf; wram_simp; omega⟩
      wram_simp
      exact (hnext.mono_mem fun c hc => by sw19co_upd).mono (by omega)

end Loop3

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
