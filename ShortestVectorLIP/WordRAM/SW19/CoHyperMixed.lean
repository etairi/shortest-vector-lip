import ShortestVectorLIP.WordRAM.SW19.CoHyperStartW

/-!
# [SW19, Lemma 12] on the word RAM: the classes of the case `1 < s < t`, part 1 (M9, W4)

After the answer to the last bundle, the resumption of CL_Hyper computes the instances of the
classes `hyperMixedOf (ser O) A₁ A₂ bs ans` (`WordRAM/SW19/CoHyper.lean`). Part 1 (`mixCode1`): for
each bundle `i` from the last to the first (following the chain of the answers, most recent first),
the record `[→bᵢ, →A₂]`, the relabeled object `(bᵢ, A₂)^{Θᵢ}` (`HyperEmbW`), its key `κᵢ` (`SerW`),
`Rᵢ = (bᵢ)₀.2 ∩ A₁` (`HyperSplitW`), and the cell `[→κᵢ, →Θᵢ, →Rᵢ, →next]` of a chain, which ends
in the order of the bundles (`MixChainAt`). No region is reserved while `SerW` runs. It proves no
numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

/-! ### The chain of the keys -/

section Chain

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **A chain of (key, answer, part)** at `q`: four-cell nodes `[→κ, →Θ, →R, →next]` with the key
a word list, the answer a coset node, the part a set of vertices, all below `f`. -/
def MixChainAt (w : ℕ) (m : ℕ → ℕ) : ℕ → List (List ℕ × LCoset N × Finset (Fin N)) → ℕ → Prop
  | _, [], _ => True
  | q, e :: rest, f => q + 3 < f ∧ WordListAt w m (m q) e.1 f ∧ LCosetAt w m (m (q + 1)) e.2.1 f ∧
      VSetAt w m (m (q + 2)) e.2.2 f ∧ MixChainAt w m (m (q + 3)) rest f

theorem MixChainAt.mono_mem {q f : ℕ} {l : List (List ℕ × LCoset N × Finset (Fin N))}
    (h : MixChainAt w m q l f) (hm : ∀ a < f, m' a = m a) : MixChainAt w m' q l f := by
  induction l generalizing q with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨hq, h1, h2, h3, hr⟩ := h
    refine ⟨hq, ?_, ?_, ?_, ?_⟩
    · rw [hm q (by omega)]; exact h1.mono_mem hm
    · rw [hm (q + 1) (by omega)]; exact h2.mono_mem hm
    · rw [hm (q + 2) (by omega)]; exact h3.mono_mem hm
    · rw [hm (q + 3) hq]; exact ih hr

theorem MixChainAt.mono {q f f' : ℕ} {l : List (List ℕ × LCoset N × Finset (Fin N))}
    (h : MixChainAt w m q l f) (hf : f ≤ f') : MixChainAt w m q l f' := by
  induction l generalizing q with
  | nil => trivial
  | cons e rest ih =>
    exact ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.1.mono hf, h.2.2.2.1.mono hf, ih h.2.2.2.2⟩

/-- The address of the `i`-th node of a chain of keys. -/
def mixCell (m : ℕ → ℕ) (q : ℕ) : ℕ → ℕ
  | 0 => q
  | i + 1 => mixCell m (m (q + 3)) i

/-- **The nodes of a stored chain of keys.** -/
theorem MixChainAt.cell : ∀ {q f : ℕ} {l : List (List ℕ × LCoset N × Finset (Fin N))},
    MixChainAt w m q l f → ∀ i (hi : i < l.length),
      mixCell m q i + 3 < f ∧ WordListAt w m (m (mixCell m q i)) l[i].1 f ∧
      LCosetAt w m (m (mixCell m q i + 1)) l[i].2.1 f ∧
      VSetAt w m (m (mixCell m q i + 2)) l[i].2.2 f
  | _, _, [], _, i, hi => absurd hi (by simp)
  | _, _, _ :: _, h, 0, _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  | _, _, _ :: rest, h, i + 1, hi => MixChainAt.cell h.2.2.2.2 i (by simp at hi; omega)

/-- The node after node `i`. -/
theorem mixCell_succ (m : ℕ → ℕ) : ∀ (q i : ℕ), mixCell m q (i + 1) = m (mixCell m q i + 3)
  | _, 0 => rfl
  | q, i + 1 => mixCell_succ m (m (q + 3)) i

end Chain

/-! ### Level F: the entries of the classes, by index -/

section LevelF

variable {N : ℕ}

/-- The default answer. -/
def mixDflt : LCoset N := (1, [])

/-- The key of bundle `i`: the canonical form `(bᵢ, A₂)^{Θᵢ}` (`hyperMixedKey`). -/
abbrev mixKey (O : MembershipOracle) (A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N)) (i : ℕ) : List ℕ :=
  hyperMixedKey (ser O) A₂ (bs.getD i [], ans.getD i mixDflt)

/-- The entry of bundle `i`: its key, its answer, `Rᵢ = hyperBundleKey A₁ bᵢ`. -/
abbrev mixEntry (O : MembershipOracle) (A₁ A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N)) (i : ℕ) :
    List ℕ × LCoset N × Finset (Fin N) :=
  (mixKey O A₂ bs ans i, ans.getD i mixDflt, hyperBundleKey A₁ (bs.getD i []))

/-- The size of the relabeled object of a bundle. -/
abbrev mixObjSize (A₂ : Finset (Fin N)) (b : List (LCoset N × Finset (Fin N))) : ℕ :=
  Keys.objSize (hyperEmb ⟨b, A₂⟩)

/-- The key of a bundle is the serialization of its relabeled object. -/
theorem mixKey_eq (O : MembershipOracle) (A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N)) (i : ℕ) :
    mixKey O A₂ bs ans i = ser O (CanonTransporter.relabelObj (ans.getD i mixDflt).1
      (hyperEmb ⟨bs.getD i [], A₂⟩)) :=
  rfl

/-- `Rᵢ` from the first hyperedge of a nonempty bundle. -/
theorem hyperBundleKey_eq_getElem {A₁ : Finset (Fin N)} {b : List (LCoset N × Finset (Fin N))}
    (hb : b ≠ []) : hyperBundleKey A₁ b = (b[0]'(List.length_pos_of_ne_nil hb)).2 ∩ A₁ := by
  cases b with
  | nil => exact absurd rfl hb
  | cons p rest => rfl

end LevelF

variable {O : MembershipOracle}

/-! ### The program -/

section Program

variable (C : MembershipCode O)

/-- `HyperEmbW` in the bank. -/
def embCode : Code .standard (7 + (41 + bkH C)) := HyperEmbW.program.rename (b60 C)
/-- `SerW` in the bank. -/
def serCode : Code .standard (7 + (41 + bkH C)) := (SerW.program C).rename (bse C)

/-- One bundle `i = s - 1 - k`: the record, the object, its key, `Rᵢ`, the chain node. -/
def mix1Body : Code .standard (7 + (41 + bkH C)) := ram[
  rp2 ← rs - rone; rp2 ← rp2 - rk; rlam ← *rcur;
  rt ← rL + rone; rt ← rt + rp2; ru ← *rt;
  rX ← coFr; *rX ← ru; rt ← rX + rone; *rt ← rA2; rt ← rt + rone; coFr ← rt;
  rt ← rlam + rone; rt ← *rt;
  ePx ← rX; ePp ← rt; eFr ← coFr; ⟪embCode C⟫; rnode ← eRes; coFr ← eFr;
  qPtr ← rnode; qBeta ← coBeta; qHalf ← coHalf; qFr ← coFr; ⟪serCode C⟫; rkap ← qPtr; coFr ← qFr;
  rt ← ru + rtwo; rv ← *rt;
  xPx ← rv; xPy ← rA1; xFr ← coFr; ⟪splitCode C⟫; rp1 ← xR1; coFr ← xFr;
  rt ← coFr; *rt ← rkap; rv ← rt + rone; *rv ← rlam; rv ← rv + rone; *rv ← rp1; rv ← rv + rone;
  *rv ← rch; rch ← rt; rv ← rv + rone; coFr ← rv;
  rt ← rcur + rone; rcur ← *rt; rk ← rk + rone ]

/-- All bundles, from the last to the first. -/
def mix1Loop : Code .standard (7 + (41 + bkH C)) := .loop (.lt rk rs) (mix1Body C)

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of one bundle. -/
def mixStepTime {N : ℕ} (A₂ : Finset (Fin N)) (b : List (LCoset N × Finset (Fin N))) : ℕ :=
  HyperEmbW.time N b.length (hyperGens b) + SerW.time C N (mixObjSize A₂ b) +
    HyperSplitW.time N + 80

/-- The cells of one bundle. -/
def mixStepAlloc {N : ℕ} (A₂ : Finset (Fin N)) (b : List (LCoset N × Finset (Fin N))) : ℕ :=
  HyperEmbW.alloc N b.length (hyperGens b) + SerW.alloc C N (mixObjSize A₂ b) +
    HyperSplitW.alloc N + 7

/-- The uniform instruction bound of a bundle (the sum over the bundles). -/
def mixT {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) : ℕ :=
  (bs.map (mixStepTime C A₂)).sum

/-- The uniform cell bound of a bundle (the sum over the bundles). -/
def mixA {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) : ℕ :=
  (bs.map (mixStepAlloc C A₂)).sum

end Costs

/-! ### The loop -/

section Loop

variable (C : MembershipCode O)

/-- The registers kept by one bundle. -/
abbrev mixKeep (r : Fin (7 + (41 + bkH C))) : Prop :=
  r.val < 5 ∨ r.val = 7 ∨ (9 ≤ r.val ∧ r.val < 12) ∨ (14 ≤ r.val ∧ r.val < 20) ∨
    (21 ≤ r.val ∧ r.val < 28) ∨
    r.val = 30 ∨ r.val = 34 ∨ r.val = 35 ∨ (36 ≤ r.val ∧ r.val < 39) ∨ (40 ≤ r.val ∧ r.val < 43)

/-- The invariant after `k` bundles (from the back): the frontier, the cursor in the chain `l` of
the answers (most recent first), the chain of the entries of the bundles `s - k, …, s - 1`. -/
def MInv {N : ℕ} (A₁ A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N))))
    (l : List (LCoset N)) (z₀ : Data (7 + (41 + bkH C))) (F₀ w : ℕ) (k : ℕ)
    (y : Data (7 + (41 + bkH C))) : Prop :=
  F₀ ≤ y.regs coFr ∧ y.regs coFr ≤ F₀ + k * mixA C A₂ bs ∧
    MatchChainAt w y.mem (y.regs rcur) (l.drop k) (y.regs coFr) ∧
    MixChainAt w y.mem (y.regs rch)
      ((List.range' (bs.length - k) k).map (mixEntry O A₁ A₂ bs l.reverse)) (y.regs coFr) ∧
    (∀ c < F₀, y.mem c = z₀.mem c) ∧
    ∀ r : Fin (7 + (41 + bkH C)), mixKeep C r → y.regs r = z₀.regs r

/-- The bank registers set by one bundle are distinct. -/
theorem mixRoles :
    (ePx (C := C)) ≠ ePp ∧ (ePx (C := C)) ≠ eFr ∧ (ePp (C := C)) ≠ eFr ∧
    (qPtr (C := C)) ≠ qBeta ∧ (qPtr (C := C)) ≠ qHalf ∧ (qPtr (C := C)) ≠ qFr ∧
    (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧ (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank, GMachineDriver.bank] at this

set_option maxHeartbeats 32000000 in
theorem mix1_step {w : ℕ} (hw : 2 ≤ w) {N F₀ Pl Pa1 Pa2 : ℕ} {A₁ A₂ : Finset (Fin N)}
    {bs : List (List (LCoset N × Finset (Fin N)))} {l : List (LCoset N)}
    {z₀ : Data (7 + (41 + bkH C))} (hl : l.length = bs.length) (hne : ∀ b ∈ bs, b ≠ [])
    (hbs : HyperListListAt w z₀.mem Pl bs F₀) (hA₁ : VSetAt w z₀.mem Pa1 A₁ F₀)
    (hA₂ : VSetAt w z₀.mem Pa2 A₂ F₀) (hrL : z₀.regs rL = Pl) (hrA1 : z₀.regs rA1 = Pa1)
    (hrA2 : z₀.regs rA2 = Pa2) (hrs : z₀.regs rs = bs.length) (hone : z₀.regs rone = 1)
    (htwo : z₀.regs rtwo = 2) (hbeta : z₀.regs coBeta = radix w)
    (hhalf : z₀.regs coHalf = w / 2) (hfit : Fits w (F₀ + bs.length * mixA C A₂ bs))
    (y : Data (7 + (41 + bkH C))) (hy : MInv C A₁ A₂ bs l z₀ F₀ w (y.regs rk) y)
    (hlt : y.regs rk < bs.length) :
    ∃ z, ExecWithin w (mix1Body C) y z (mixT C A₂ bs) ∧
      MInv C A₁ A₂ bs l z₀ F₀ w (y.regs rk + 1) z ∧ z.regs rk = y.regs rk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs rk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ylo, yhi, ycur, ych, ymem, yregs⟩ := hy
  obtain ⟨F, hF⟩ : ∃ v, y.regs coFr = v := ⟨_, rfl⟩
  rw [hF] at ylo yhi ycur ych
  set i := bs.length - 1 - k with hi
  have hil : i < bs.length := by omega
  have hbi : bs[i] ∈ bs := List.getElem_mem hil
  have hbne := hne _ hbi
  have hbpos : 0 < bs[i].length := List.length_pos_of_ne_nil hbne
  -- the uniform bounds
  have hsT : mixStepTime C A₂ bs[i] ≤ mixT C A₂ bs :=
    List.le_sum_of_mem (List.mem_map.2 ⟨_, hbi, rfl⟩)
  have hsA : mixStepAlloc C A₂ bs[i] ≤ mixA C A₂ bs :=
    List.le_sum_of_mem (List.mem_map.2 ⟨_, hbi, rfl⟩)
  have hkA : k * mixA C A₂ bs + mixA C A₂ bs ≤ bs.length * mixA C A₂ bs := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  have hstA : mixStepAlloc C A₂ bs[i] = HyperEmbW.alloc N bs[i].length (hyperGens bs[i]) +
      SerW.alloc C N (mixObjSize A₂ bs[i]) + HyperSplitW.alloc N + 7 := rfl
  have hstT : mixStepTime C A₂ bs[i] = HyperEmbW.time N bs[i].length (hyperGens bs[i]) +
      SerW.time C N (mixObjSize A₂ bs[i]) + HyperSplitW.time N + 80 := rfl
  have hsa : HyperSplitW.alloc N = 2 * N + 2 := rfl
  have hEa : HyperEmbW.alloc N (⟨bs[i], A₂⟩ : HyperInst N).K.length
      (hyperGens (⟨bs[i], A₂⟩ : HyperInst N).K) =
      HyperEmbW.alloc N bs[i].length (hyperGens bs[i]) := rfl
  have hEt : HyperEmbW.time N (⟨bs[i], A₂⟩ : HyperInst N).K.length
      (hyperGens (⟨bs[i], A₂⟩ : HyperInst N).K) =
      HyperEmbW.time N bs[i].length (hyperGens bs[i]) := rfl
  -- the registers
  have yk : ∀ r : Fin (7 + (41 + bkH C)), mixKeep C r → ∀ v, z₀.regs r = v → y.regs r = v :=
    fun r hr v hv => by rw [yregs r hr, hv]
  have yL : y.regs rL = Pl := yk rL (by simp [mixKeep]) _ hrL
  have yA1 : y.regs rA1 = Pa1 := yk rA1 (by simp [mixKeep]) _ hrA1
  have yA2 : y.regs rA2 = Pa2 := yk rA2 (by simp [mixKeep]) _ hrA2
  have ys : y.regs rs = bs.length := yk rs (by simp [mixKeep]) _ hrs
  have yone : y.regs rone = 1 := yk rone (by simp [mixKeep]) _ hone
  have ytwo : y.regs rtwo = 2 := yk rtwo (by simp [mixKeep]) _ htwo
  have ybeta : y.regs coBeta = radix w := yk coBeta (by simp [mixKeep]) _ hbeta
  have yhalf : y.regs coHalf = w / 2 := yk coHalf (by simp [mixKeep]) _ hhalf
  -- the memory
  have hbsf := hbs.1
  have hbs₁ : HyperListListAt w y.mem Pl bs F := (hbs.mono_mem ymem).mono ylo
  have hA1₁ : VSetAt w y.mem Pa1 A₁ F := (hA₁.mono_mem ymem).mono ylo
  have hA2₁ : VSetAt w y.mem Pa2 A₂ F := (hA₂.mono_mem ymem).mono ylo
  obtain ⟨Kb, hKb⟩ : ∃ v, y.mem (Pl + 1 + i) = v := ⟨_, rfl⟩
  have hKbi : HyperListAt w y.mem Kb bs[i] F := by rw [← hKb]; exact hbs₁.2.2 i hil
  have hKbf := hKbi.1
  obtain ⟨Sp, hSp⟩ : ∃ v, y.mem (Kb + 2 + 2 * 0) = v := ⟨_, rfl⟩
  have hS0 : VSetAt w y.mem Sp (bs[i][0]'hbpos).2 F := by rw [← hSp]; exact (hKbi.2.2 0 hbpos).2
  have hSp' : y.mem (Kb + 2) = Sp := hSp
  obtain ⟨Q, hQ⟩ : ∃ v, y.regs rcur = v := ⟨_, rfl⟩
  rw [hQ] at ycur
  have hkl : k < l.length := by omega
  rw [List.drop_eq_getElem_cons hkl] at ycur
  obtain ⟨hQf, hΘ, hnext⟩ := ycur
  obtain ⟨Tp, hTp⟩ : ∃ v, y.mem Q = v := ⟨_, rfl⟩
  obtain ⟨Nx, hNx⟩ : ∃ v, y.mem (Q + 1) = v := ⟨_, rfl⟩
  rw [hTp] at hΘ
  rw [hNx] at hnext
  have hli : l[k] = l.reverse.getD i mixDflt := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  obtain ⟨Rp, hRp⟩ : ∃ v, y.mem (Tp + 1) = v := ⟨_, rfl⟩
  have hperm : PermAt w y.mem Rp l[k].1 F := by rw [← hRp]; exact hΘ.rep
  have hΘf := hΘ.1
  have hPl' : y.mem (Pl + (bs.length - 1 - k) + 1) = Kb := by rw [← hKb]; congr 1; omega
  have fT : Fits w (F + 3) := hfit.of_le (by omega)
  have fL : Fits w (Pl + (bs.length - 1 - k) + 1) := hfit.of_le (by omega)
  obtain ⟨de1, de2, de3, dq1, dq2, dq3, dq4, dq5, dq6⟩ := mixRoles C
  obtain ⟨dx1, dx2, dx3, -⟩ := startRoles C
  unfold mix1Body
  -- the record and the object
  wram_exec [ys, yone, hk, hQ, hTp, yL, hPl', hF, yA2, hRp]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : ∀ c < F, z₁.mem c = y.mem c := fun c hc => by subst hz₁; wram_simp
  have z₁rec : HyperInstAt w z₁.mem F ⟨bs[i], A₂⟩ (F + 2) := by
    refine ⟨by omega, ?_, ?_⟩
    · have e : z₁.mem F = Kb := by subst hz₁; wram_simp; exact hKb
      rw [e]; exact (hKbi.mono_mem em₁).mono (by omega)
    · have e : z₁.mem (F + 1) = Pa2 := by subst hz₁; wram_simp
      rw [e]; exact (hA2₁.mono_mem em₁).mono (by omega)
  wram_call (HyperEmbW.exec (z₁.comap (b60 C)) (N := N) (f := F + 2) (xi := ⟨bs[i], A₂⟩)
      (π := l[k].1)
      (by show z₁.regs eFr = F + 2; subst hz₁; wram_simp)
      (by show HyperInstAt w z₁.mem (z₁.regs ePx) _ (F + 2)
          have e : z₁.regs ePx = F := by subst hz₁; wram_simp
          rw [e]; exact z₁rec)
      (by show PermAt w z₁.mem (z₁.regs ePp) l[k].1 (F + 2)
          have e : z₁.regs ePp = Rp := by subst hz₁; wram_simp
          rw [e]; exact (hperm.mono_mem em₁).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hX₁, hres₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l' => abank_ne C _ l' j hj
  have hX₁' : HFObjAt w u₁.mem (u₁.regs eRes)
      (CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩)) (u₁.regs eFr) := hX₁
  have hres₁' : F + 2 ≤ u₁.regs eRes := hres₁
  have hhi₁' : u₁.regs eFr ≤ F + 2 + HyperEmbW.alloc N bs[i].length (hyperGens bs[i]) := hhi₁
  obtain ⟨Xp, hXp⟩ : ∃ v, u₁.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs eFr = v := ⟨_, rfl⟩
  rw [hXp, hF₁] at hX₁'
  rw [hXp] at hres₁'
  rw [hF₁] at hhi₁'
  have hlo₁ : F + 2 ≤ F₁ := by have := hfObjAt_lt hX₁'; omega
  have u₁low : ∀ c < F, u₁.mem c = y.mem c := fun c hc => by
    rw [hmem₁ c (by omega), em₁ c hc]
  have u₁beta : u₁.regs coBeta = radix w := by rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp [ybeta]
  have u₁half : u₁.regs coHalf = w / 2 := by rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp [yhalf]
  -- its key
  wram_exec [hXp, hF₁, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  have hsz : Keys.objSize (CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩)) =
      mixObjSize A₂ bs[i] := objSize_relabelObj _ _
  have hsT : SerW.time C N (Keys.objSize (CanonTransporter.relabelObj l[k].1
      (hyperEmb ⟨bs[i], A₂⟩))) = SerW.time C N (mixObjSize A₂ bs[i]) := by rw [hsz]
  wram_call (SerW.exec C hw (z₂.comap (bse C)) (N := N) (f := F₁)
      (X := CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩))
      (by show z₂.regs qFr = F₁; subst hz₂; wram_simp)
      (by show HFObjAt w z₂.mem (z₂.regs qPtr) _ F₁
          rw [em₂]; subst hz₂; wram_simp; exact hX₁')
      (by show z₂.regs qBeta = radix w; subst hz₂; wram_simp)
      (by show z₂.regs qHalf = w / 2; subst hz₂; wram_simp)
      (hfit.of_le (by rw [hsz]; omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l' => abank_ne C _ l' j hj
  have hK₂' : WordListAt w u₂.mem (u₂.regs qPtr)
      (ser O (CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩))) (u₂.regs qFr) := hK₂
  have hlo₂' : F₁ ≤ u₂.regs qFr := hlo₂
  have hhi₂' : u₂.regs qFr ≤ F₁ + SerW.alloc C N
      (Keys.objSize (CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩))) := hhi₂
  rw [hsz] at hhi₂'
  obtain ⟨Kp, hKp⟩ : ∃ v, u₂.regs qPtr = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs qFr = v := ⟨_, rfl⟩
  rw [hKp, hF₂] at hK₂'
  rw [hF₂] at hlo₂' hhi₂'
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂u : u₂.regs ru = Kb := by
    rw [k₂ ru (by simp)]; subst hz₂; wram_simp; rw [k₁ ru (by simp)]; subst hz₁; wram_simp
    exact hKb
  have u₂two : u₂.regs rtwo = 2 := by
    rw [k₂ rtwo (by simp)]; subst hz₂; wram_simp; rw [k₁ rtwo (by simp)]; subst hz₁
    wram_simp [ytwo]
  have u₂A1 : u₂.regs rA1 = Pa1 := by
    rw [k₂ rA1 (by simp)]; subst hz₂; wram_simp; rw [k₁ rA1 (by simp)]; subst hz₁
    wram_simp [yA1]
  have hlowF : ∀ c < F, u₂.mem c = y.mem c := fun c hc => by
    rw [u₂low c (by omega), u₁low c hc]
  have hSp₂ : u₂.mem (Kb + 2) = Sp := by rw [hlowF _ (by omega), hSp']
  -- `Rᵢ`
  wram_exec [hKp, hF₂, u₂u, u₂two, hSp₂, u₂A1]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (HyperSplitW.exec (z₃.comap (b24 C)) (N := N) (f := F₂) (X := (bs[i][0]'hbpos).2)
      (Y := A₁)
      (by show z₃.regs xFr = F₂; subst hz₃; wram_simp)
      (by show VSetAt w z₃.mem (z₃.regs xPx) _ F₂
          have e : z₃.regs xPx = Sp := by subst hz₃; wram_simp
          rw [em₃, e]; exact (hS0.mono_mem hlowF).mono (by omega))
      (by show VSetAt w z₃.mem (z₃.regs xPy) A₁ F₂
          have e : z₃.regs xPy = Pa1 := by subst hz₃; wram_simp
          rw [em₃, e]; exact (hA1₁.mono_mem hlowF).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₃ ⟨⟨hr1₃, -, hR₃, -, -, -, -, hfr₃, hmem₃, -, -⟩,
      hframe₃⟩
  have k₃ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l' => abank_ne C _ l' j hj
  have hr1₃' : u₃.regs xR1 = F₂ := hr1₃
  have hfr₃' : u₃.regs xFr = F₂ + HyperSplitW.alloc N := hfr₃
  have hR₃' : VSetAt w u₃.mem F₂ ((bs[i][0]'hbpos).2 ∩ A₁) (u₃.regs xFr) := hR₃
  rw [hfr₃'] at hR₃'
  have hR1a : u₃.regs (abank C (le_24 C) HyperSplitW.res1) = F₂ := hr1₃
  have hFa : u₃.regs (abank C (le_24 C) HyperSplitW.frontier) = F₂ + HyperSplitW.alloc N := hfr₃
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have hlow₃ : ∀ c < F, u₃.mem c = y.mem c := fun c hc => by
    rw [u₃low c (by omega), hlowF c hc]
  have u₃r : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₃.regs j = z₃.regs j := k₃
  have u₃kap : u₃.regs rkap = Kp := by rw [k₃ rkap (by simp)]; subst hz₃; wram_simp
  have u₃lam : u₃.regs rlam = Tp := by
    rw [k₃ rlam (by simp)]; subst hz₃; wram_simp; rw [k₂ rlam (by simp)]; subst hz₂; wram_simp
    rw [k₁ rlam (by simp)]; subst hz₁; wram_simp
  have u₃ch : u₃.regs rch = y.regs rch := by
    rw [k₃ rch (by simp)]; subst hz₃; wram_simp; rw [k₂ rch (by simp)]; subst hz₂; wram_simp
    rw [k₁ rch (by simp)]; subst hz₁; wram_simp
  have u₃cur : u₃.regs rcur = Q := by
    rw [k₃ rcur (by simp)]; subst hz₃; wram_simp; rw [k₂ rcur (by simp)]; subst hz₂; wram_simp
    rw [k₁ rcur (by simp)]; subst hz₁; wram_simp [hQ]
  have u₃one : u₃.regs rone = 1 := by
    rw [k₃ rone (by simp)]; subst hz₃; wram_simp; rw [k₂ rone (by simp)]; subst hz₂; wram_simp
    rw [k₁ rone (by simp)]; subst hz₁; wram_simp [yone]
  have u₃k : u₃.regs rk = k := by
    rw [k₃ rk (by simp)]; subst hz₃; wram_simp; rw [k₂ rk (by simp)]; subst hz₂; wram_simp
    rw [k₁ rk (by simp)]; subst hz₁; wram_simp [hk]
  have u₃keep : ∀ r : Fin (7 + (41 + bkH C)), mixKeep C r → u₃.regs r = z₀.regs r := by
    intro r hr
    rw [k₃ r (by omega)]; subst hz₃; wram_simp; rw [k₂ r (by omega)]; subst hz₂; wram_simp
    rw [k₁ r (by omega)]; subst hz₁; wram_simp; exact yregs r hr
  have hNx₃ : u₃.mem (Q + 1) = Nx := by rw [hlow₃ _ (by omega), hNx]
  have hch₃ : MixChainAt w u₃.mem (y.regs rch)
      ((List.range' (bs.length - k) k).map (mixEntry O A₁ A₂ bs l.reverse))
      (F₂ + HyperSplitW.alloc N) := (ych.mono_mem hlow₃).mono (by omega)
  have hΘ₃ : LCosetAt w u₃.mem Tp l[k] (F₂ + HyperSplitW.alloc N) :=
    (hΘ.mono_mem hlow₃).mono (by omega)
  have hnext₃ : MatchChainAt w u₃.mem Nx (l.drop (k + 1)) (F₂ + HyperSplitW.alloc N) :=
    (hnext.mono_mem hlow₃).mono (by omega)
  have hK₃ : WordListAt w u₃.mem Kp
      (ser O (CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩)))
      (F₂ + HyperSplitW.alloc N) := (hK₂'.mono_mem u₃low).mono (by omega)
  have fE : Fits w (F₂ + HyperSplitW.alloc N + 4) := hfit.of_le (by omega)
  have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  -- the chain node, the cursor
  wram_exec [hr1₃', hfr₃', hR1a, hFa, u₃kap, u₃lam, u₃ch, u₃cur, u₃one, u₃k, hNx₃]
  have hent : mixEntry O A₁ A₂ bs l.reverse i =
      (ser O (CanonTransporter.relabelObj l[k].1 (hyperEmb ⟨bs[i], A₂⟩)), l[k],
        (bs[i][0]'hbpos).2 ∩ A₁) := by
    have h1 : bs.getD i [] = bs[i] := List.getD_eq_getElem _ _ hil
    show (hyperMixedKey (ser O) A₂ (bs.getD i [], l.reverse.getD i mixDflt),
      l.reverse.getD i mixDflt, hyperBundleKey A₁ (bs.getD i [])) = _
    rw [h1, ← hli, hyperBundleKey_eq_getElem hbne]
    rfl
  have hrange : List.range' (bs.length - (k + 1)) (k + 1) =
      i :: List.range' (bs.length - k) k := by
    rw [show bs.length - (k + 1) = i by omega, List.range'_succ]
    congr 2; omega
  refine ⟨⟨by wram_simp; omega, by wram_simp; rw [Nat.succ_mul]; omega, ?_, ?_,
    fun c hc => by wram_simp; rw [hlow₃ c (by omega), ymem c hc], fun r hr => ?_⟩, by wram_simp⟩
  · wram_simp
    exact (hnext₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    rw [hrange, List.map_cons, hent]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · sw19co_upd
      rw [hyperUpd_eq _ (by omega)]
      exact (hK₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · sw19co_upd
      rw [hyperUpd_eq _ (by omega)]
      exact (hΘ₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · sw19co_upd
      rw [hyperUpd_eq _ (by omega)]
      exact (hR₃'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · rw [hyperUpd_eq _ (by omega)]
      exact (hch₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    exact u₃keep r hr

end Loop

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
