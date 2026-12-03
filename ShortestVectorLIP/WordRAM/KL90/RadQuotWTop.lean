import ShortestVectorLIP.WordRAM.KL90.RadQuotWTrans

/-!
# [KL90] stage W9 on the word RAM: the top level of RadQ, the embedding

The top level `radQuot O sf gG gK` (`Algorithm/KL90/RadQuot.lean`) embeds `Sym(Fin N)` into
`Sym(Fin (N + N²))` (`radEmb N g = pairPerm N (N²) g 1`), runs RadQ with fuel `N² + 1` and pulls
the answer back. This file fixes the register file of the top-level program and proves its first
stage, the embedding of the generators. No result of the paper is proved here.

## Level F

* `radQ_slpMap_nil_right`: `slpMap O S [] x = 1` (a program evaluated on no generators is `1`);
* `radQ_pairGens_emb`: `pairGens U (U.map (slpMap O S [])) = U.map (radEmb n)`: the embedded
  generators are the pairs with the list of identities, which `SLPMapListW` computes from `[]`.

## The register file (`Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C))`)

The generic driver in the prefix (`dk Dd`), the own registers `pG … pAns` at `z = 14 + Dd.r`, and
one bank at `z + 32` for `SLPMapListW`, `PairGensW` and `PreimageGensW`.

## The embedding `RadTopW.embedCode` (`RadTopW.embed_exec`)

`N` from the first generator of `gG` (`gG ≠ []`), `N²`, `D = N + N²`; the empty list `[]` at the
frontier `f` (one cell `0`); `SLPMapListW` on `([], [], gG)` and `([], [], gK)` (the lists of
identities of degree `N²`); `PairGensW` gives `gG.map (radEmb N)`, `gK.map (radEmb N)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle) {n m : ℕ}

/-- **A program evaluated on no generators** is `1`, so `slpMap O S []` is constant `1`. -/
theorem radQ_slpMap_nil_right (S : List (Equiv.Perm (Fin n))) (x : Equiv.Perm (Fin n)) :
    slpMap O S ([] : List (Equiv.Perm (Fin m))) x = 1 := by
  unfold slpMap
  cases h : O.run S x with
  | none => rfl
  | some p =>
    show SLP.eval [] p = 1
    have he := SLP.eval_map (1 : Equiv.Perm (Fin m) →* Equiv.Perm (Fin m)) [] p
    simpa using he

/-- **The embedded generators** are the pairs with the images under `slpMap O S []`. -/
theorem radQ_pairGens_emb (S U : List (Equiv.Perm (Fin n))) :
    pairGens U (U.map (slpMap O S ([] : List (Equiv.Perm (Fin (n * n)))))) =
      U.map (radEmb n) := by
  rw [List.map_congr_left fun x _ => radQ_slpMap_nil_right O S x, pairGens_map]
  rfl

end LevelF

/-- The empty list at a cell holding `0`. -/
theorem radQ_permListAt_nil {w q f N : ℕ} {m : ℕ → ℕ} (h0 : m q = 0) (hq : q < f) :
    PermListAt w m q ([] : List (Equiv.Perm (Fin N))) f :=
  ⟨by simp only [List.length_nil]; omega, by rw [h0, List.length_nil],
    fun k hk => absurd hk (by simp)⟩

namespace RadTopW

variable {O : MembershipOracle}

/-! ### The register file -/

theorem slp_le_preBk (C : MembershipCode O) : 16 + SLPMapListW.bk C ≤ 16 + PreimageGensW.bk C := by
  unfold PreimageGensW.bk; omega

theorem le_preBk (C : MembershipCode O) : 32 ≤ 16 + PreimageGensW.bk C := by
  unfold PreimageGensW.bk SLPMapListW.bk; omega

/-- **The bank**: register `j` of a program with at most `16 + PreimageGensW.bk C` registers is
register `z + 32 + j`. -/
abbrev tbk (C : MembershipCode O) {z r : ℕ} (h : r ≤ 16 + PreimageGensW.bk C) (j : Fin r) :
    Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + j.val, by have := j.2; omega⟩

theorem tbk_injective (C : MembershipCode O) {z r : ℕ} (h : r ≤ 16 + PreimageGensW.bk C) :
    (tbk C (z := z) h).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only at this; exact Fin.ext (by omega)

theorem tbk_ne (C : MembershipCode O) {z r : ℕ} (h : r ≤ 16 + PreimageGensW.bk C) (j : Fin r)
    (i : Fin (z + 32 + (16 + PreimageGensW.bk C))) (hi : i.val < z + 32) : tbk C h j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only at this; omega

section Regs

variable {z M : ℕ}

/-- Input: the generators `gG` (kept). -/
abbrev pG : Fin (z + 32 + M) := ⟨z, by omega⟩
/-- Input: the generators `gK` (kept). -/
abbrev pK : Fin (z + 32 + M) := ⟨z + 1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (z + 32 + M) := ⟨z + 2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (z + 32 + M) := ⟨z + 3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (z + 32 + M) := ⟨z + 4, by omega⟩
/-- Output: the generators `radQuot O sf gG gK`. -/
abbrev res : Fin (z + 32 + M) := ⟨z + 5, by omega⟩
/-- Constant zero. -/
abbrev c0 : Fin (z + 32 + M) := ⟨z + 6, by omega⟩
/-- Constant one. -/
abbrev c1 : Fin (z + 32 + M) := ⟨z + 7, by omega⟩
/-- Scratch. -/
abbrev t : Fin (z + 32 + M) := ⟨z + 8, by omega⟩
/-- `|gG|`. -/
abbrev nG : Fin (z + 32 + M) := ⟨z + 9, by omega⟩
/-- The degree `N`. -/
abbrev nN : Fin (z + 32 + M) := ⟨z + 10, by omega⟩
/-- `N²`. -/
abbrev n2 : Fin (z + 32 + M) := ⟨z + 11, by omega⟩
/-- `D = N + N²`. -/
abbrev dD : Fin (z + 32 + M) := ⟨z + 12, by omega⟩
/-- The empty list (a cell `0`). -/
abbrev pE : Fin (z + 32 + M) := ⟨z + 13, by omega⟩
/-- The identities for `gG`. -/
abbrev pOG : Fin (z + 32 + M) := ⟨z + 14, by omega⟩
/-- The identities for `gK`. -/
abbrev pOK : Fin (z + 32 + M) := ⟨z + 15, by omega⟩
/-- `gG.map (radEmb N)`. -/
abbrev pG2 : Fin (z + 32 + M) := ⟨z + 16, by omega⟩
/-- `gK.map (radEmb N)`. -/
abbrev pK2 : Fin (z + 32 + M) := ⟨z + 17, by omega⟩
/-- The environment cell. -/
abbrev pEnv : Fin (z + 32 + M) := ⟨z + 18, by omega⟩
/-- The request record. -/
abbrev pRq : Fin (z + 32 + M) := ⟨z + 19, by omega⟩
/-- The fuel. -/
abbrev vv : Fin (z + 32 + M) := ⟨z + 20, by omega⟩
/-- The answer of the driver. -/
abbrev pAns : Fin (z + 32 + M) := ⟨z + 21, by omega⟩

end Regs

section BankRegs

variable {C : MembershipCode O} {z : ℕ}

/-- `SLPMapListW.pS`. -/
abbrev sS : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 0, by have := le_preBk C; omega⟩
/-- `SLPMapListW.pT`. -/
abbrev sT : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 1, by have := le_preBk C; omega⟩
/-- `SLPMapListW.pU`. -/
abbrev sU : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 2, by have := le_preBk C; omega⟩
/-- `SLPMapListW.mm`. -/
abbrev sMM : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 3, by have := le_preBk C; omega⟩
/-- `SLPMapListW.beta`. -/
abbrev sBeta : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 4, by have := le_preBk C; omega⟩
/-- `SLPMapListW.half`. -/
abbrev sHalf : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 5, by have := le_preBk C; omega⟩
/-- `SLPMapListW.frontier`. -/
abbrev sFr : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 6, by have := le_preBk C; omega⟩
/-- `SLPMapListW.res`. -/
abbrev sRes : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 7, by have := le_preBk C; omega⟩
/-- `PairGensW.pS`. -/
abbrev aS : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 0, by have := le_preBk C; omega⟩
/-- `PairGensW.pT`. -/
abbrev aT : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 1, by have := le_preBk C; omega⟩
/-- `PairGensW.frontier`. -/
abbrev aFr : Fin (z + 32 + (16 + PreimageGensW.bk C)) := ⟨z + 32 + 2, by have := le_preBk C; omega⟩
/-- `PairGensW.res`. -/
abbrev aRes : Fin (z + 32 + (16 + PreimageGensW.bk C)) :=
  ⟨z + 32 + 3, by have := le_preBk C; omega⟩

end BankRegs

/-! ### The embedding -/

/-- **The embedding of the generators**: `N`, `N²`, `D`, the empty list, the identities and the
pairs `gG.map (radEmb N)`, `gK.map (radEmb N)`. -/
def embedCode (C : MembershipCode O) (Dd : GCodeData) :
    Code .standard (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)) := ram[
  t ← pG + c1; t ← *t; nN ← *t; n2 ← nN * nN; dD ← nN + n2;
  pE ← frontier; *pE ← c0; frontier ← frontier + c1;
  sS ← pE; sT ← pE; sU ← pG; sMM ← n2; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SLPMapListW.program C).rename (tbk C (slp_le_preBk C))⟫; pOG ← sRes; frontier ← sFr;
  sS ← pE; sT ← pE; sU ← pK; sMM ← n2; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SLPMapListW.program C).rename (tbk C (slp_le_preBk C))⟫; pOK ← sRes; frontier ← sFr;
  aS ← pG; aT ← pOG; aFr ← frontier; ⟪PairGensW.program.rename (tbk C (le_preBk C))⟫;
  pG2 ← aRes; frontier ← aFr;
  aS ← pK; aT ← pOK; aFr ← frontier; ⟪PairGensW.program.rename (tbk C (le_preBk C))⟫;
  pK2 ← aRes; frontier ← aFr ]

/-- The instruction bound of the embedding (degree `N`, `|gG| = g`, `|gK| = k`). -/
def embTime (C : MembershipCode O) (N g k : ℕ) : ℕ :=
  SLPMapListW.time C N (N * N) 0 g + SLPMapListW.time C N (N * N) 0 k +
    PairGensW.time N (N * N) g + PairGensW.time N (N * N) k + 60

/-- The cells allocated by the embedding (with `N² + N` for the words `N²`, `D`). -/
def embAlloc (C : MembershipCode O) (N g k : ℕ) : ℕ :=
  1 + SLPMapListW.alloc C N (N * N) 0 g + SLPMapListW.alloc C N (N * N) 0 k +
    PairGensW.alloc N (N * N) g + PairGensW.alloc N (N * N) k + (N * N + N)

set_option maxHeartbeats 16000000 in
/-- **The embedding.** With `gG ≠ []` and `gK` (`PermListAt`, degree `N`) at `pG`, `pK` below the
frontier `f`, the program leaves `N`, `N²`, `N + N²` in `nN`, `n2`, `dD`, the empty list at
`pE = f`, and pointers to `gG.map (radEmb N)`, `gK.map (radEmb N)` in `pG2`, `pK2`. -/
theorem embed_exec (C : MembershipCode O) (Dd : GCodeData) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (14 + Dd.r + 32 + (16 + PreimageGensW.bk C))) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hne : gG ≠ []) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hc0 : x.regs c0 = 0)
    (hc1 : x.regs c1 = 1) (hG : PermListAt w x.mem (x.regs pG) gG f)
    (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + embAlloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w (embedCode C Dd) x y (embTime C N gG.length gK.length) ∧
      y.regs nN = N ∧ y.regs n2 = N * N ∧ y.regs dD = N + N * N ∧ y.regs pE = f ∧
      y.mem f = 0 ∧ PermListAt w y.mem (y.regs pG2) (gG.map (radEmb N)) (y.regs frontier) ∧
      PermListAt w y.mem (y.regs pK2) (gK.map (radEmb N)) (y.regs frontier) ∧
      f + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + embAlloc C N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pG = x.regs pG ∧ y.regs pK = x.regs pK ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs c0 = 0 ∧ y.regs c1 = 1 := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pG = p := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ p, x.regs pK = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPK] at hK
  have hGf := hG.1
  have hpos : 0 < gG.length := List.length_pos_iff.2 hne
  have hN : x.mem (x.mem (PG + 1)) = N := by
    have h := (hG.2.2 0 hpos).2.1
    simpa using h
  have hal : embAlloc C N gG.length gK.length =
      1 + SLPMapListW.alloc C N (N * N) 0 gG.length + SLPMapListW.alloc C N (N * N) 0 gK.length +
        PairGensW.alloc N (N * N) gG.length + PairGensW.alloc N (N * N) gK.length + (N * N + N) :=
    rfl
  have fa1 : Fits w (PG + 1) := hfit.of_le (by omega)
  have fnn : Fits w (N * N) := hfit.of_le (by omega)
  have fd : Fits w (N + N * N) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hlg : (gG.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
      ([] : List (Equiv.Perm (Fin (N * N)))))).length = gG.length := List.length_map _
  have hlk : (gK.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
      ([] : List (Equiv.Perm (Fin (N * N)))))).length = gK.length := List.length_map _
  unfold embedCode embTime
  wram_exec [hPG, hc1, hN, hc0, hf, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  have y₁f : y₁.mem f = 0 := by subst hy₁; wram_simp
  have hE₁ : PermListAt w y₁.mem f ([] : List (Equiv.Perm (Fin N))) (f + 1) :=
    radQ_permListAt_nil y₁f (by omega)
  have hE₁' : PermListAt w y₁.mem f ([] : List (Equiv.Perm (Fin (N * N)))) (f + 1) :=
    radQ_permListAt_nil y₁f (by omega)
  -- the identities for `gG`
  obtain ⟨y₂, hy₂, hres₂, hOG₂, hhi₂, hmem₂, -, -, -, -, -, -, hframe₂⟩ :=
    SLPMapListW.exec_rename C (tbk C (slp_le_preBk C)) (tbk_injective _ _) hw y₁ (a := N)
      (b := N * N) (f := f + 1) (S := []) (T := []) (U := gG)
      (by show y₁.regs sFr = f + 1; subst hy₁; wram_simp)
      (by show y₁.regs sMM = N * N; subst hy₁; wram_simp)
      (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs sS) _ (f + 1); have e : y₁.regs sS = f := by
            subst hy₁; wram_simp
          rw [e]; exact hE₁)
      (by show PermListAt w y₁.mem (y₁.regs sT) _ (f + 1); have e : y₁.regs sT = f := by
            subst hy₁; wram_simp
          rw [e]; exact hE₁')
      (by show PermListAt w y₁.mem (y₁.regs sU) gG (f + 1); have e : y₁.regs sU = PG := by
            subst hy₁; wram_simp
          rw [e]; exact (hG.mono_mem m₁).mono (by omega))
      (hfit.of_le (by simp only [List.length_nil]; omega))
  simp only [List.length_nil] at hy₂ hhi₂
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      y₂.regs q = y₁.regs q := fun q hq => hframe₂ q fun k => tbk_ne _ _ k q hq
  obtain ⟨F1, hF1⟩ : ∃ p, y₂.regs sFr = p := ⟨_, rfl⟩
  have hres₂' : y₂.regs sRes = f + 1 := hres₂
  have hOG₂' : PermListAt w y₂.mem (f + 1) (gG.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
      ([] : List (Equiv.Perm (Fin (N * N)))))) F1 := by rw [← hF1]; exact hOG₂
  have hhi₂' : F1 ≤ f + 1 + SLPMapListW.alloc C N (N * N) 0 gG.length := by rw [← hF1]; exact hhi₂
  have hlo₂' : f + 1 ≤ F1 := by have := hOG₂'.1; omega
  have m₂ : ∀ a < f + 1, y₂.mem a = y₁.mem a := hmem₂
  have y₂n2 : y₂.regs n2 = N * N := by rw [k₂ n2 (by simp)]; subst hy₁; wram_simp
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₂pE : y₂.regs pE = f := by rw [k₂ pE (by simp)]; subst hy₁; wram_simp
  have y₂pK : y₂.regs pK = PK := by rw [k₂ pK (by simp)]; subst hy₁; wram_simp [hPK]
  wram_exec [hres₂', hF1, y₂pE, y₂pK, y₂n2, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₃ : ∀ a < f + 1, y₃.mem a = y₁.mem a := fun a ha => by rw [em₃, m₂ a ha]
  -- the identities for `gK`
  obtain ⟨y₄, hy₄, hres₄, hOK₄, hhi₄, hmem₄, -, -, -, -, -, -, hframe₄⟩ :=
    SLPMapListW.exec_rename C (tbk C (slp_le_preBk C)) (tbk_injective _ _) hw y₃ (a := N)
      (b := N * N) (f := F1) (S := []) (T := []) (U := gK)
      (by show y₃.regs sFr = F1; subst hy₃; wram_simp)
      (by show y₃.regs sMM = N * N; subst hy₃; wram_simp)
      (by show y₃.regs sBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs sHalf = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs sS) _ F1; have e : y₃.regs sS = f := by
            subst hy₃; wram_simp
          rw [e]; exact (hE₁.mono_mem m₃).mono hlo₂')
      (by show PermListAt w y₃.mem (y₃.regs sT) _ F1; have e : y₃.regs sT = f := by
            subst hy₃; wram_simp
          rw [e]; exact (hE₁'.mono_mem m₃).mono hlo₂')
      (by show PermListAt w y₃.mem (y₃.regs sU) gK F1; have e : y₃.regs sU = PK := by
            subst hy₃; wram_simp
          rw [e]
          exact ((hK.mono_mem fun a ha => by rw [m₃ a (by omega), m₁ a ha]).mono (by omega)))
      (hfit.of_le (by simp only [List.length_nil]; omega))
  simp only [List.length_nil] at hy₄ hhi₄
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      y₄.regs q = y₃.regs q := fun q hq => hframe₄ q fun k => tbk_ne _ _ k q hq
  obtain ⟨F2, hF2⟩ : ∃ p, y₄.regs sFr = p := ⟨_, rfl⟩
  have hres₄' : y₄.regs sRes = F1 := hres₄
  have hOK₄' : PermListAt w y₄.mem F1 (gK.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
      ([] : List (Equiv.Perm (Fin (N * N)))))) F2 := by rw [← hF2]; exact hOK₄
  have hhi₄' : F2 ≤ F1 + SLPMapListW.alloc C N (N * N) 0 gK.length := by rw [← hF2]; exact hhi₄
  have hlo₄' : F1 ≤ F2 := by have := hOK₄'.1; omega
  have m₄ : ∀ a < F1, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have back₄ : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      q ≠ pOK → q ≠ frontier → q ≠ pOG → y₄.regs q = y₁.regs q := by
    intro q hq e1 e2 e3
    rw [k₄ q hq]; subst hy₃; wram_simp; rw [k₂ q hq]
  have y₄pG : y₄.regs pG = PG := by
    rw [back₄ pG (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hPG]
  have y₄pK : y₄.regs pK = PK := by
    rw [back₄ pK (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hPK]
  have y₄pOG : y₄.regs pOG = f + 1 := by rw [k₄ pOG (by simp)]; subst hy₃; wram_simp
  have hG₄ : PermListAt w y₄.mem PG gG F2 :=
    (hG.mono_mem fun a ha => by rw [m₄ a (by omega), m₂ a (by omega), m₁ a ha]).mono (by omega)
  have hK₄ : PermListAt w y₄.mem PK gK F2 :=
    (hK.mono_mem fun a ha => by rw [m₄ a (by omega), m₂ a (by omega), m₁ a ha]).mono (by omega)
  have hOG₄ : PermListAt w y₄.mem (f + 1) (gG.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
      ([] : List (Equiv.Perm (Fin (N * N)))))) F2 := (hOG₂'.mono_mem m₄).mono hlo₄'
  wram_exec [hres₄', hF2, y₄pG, y₄pOG]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- `gG.map (radEmb N)`
  obtain ⟨y₆, hy₆, hres₆, hG₆, hhi₆, hmem₆, -, -, hframe₆⟩ :=
    PairGensW.exec_rename (tbk C (le_preBk C)) (tbk_injective _ _) y₅ (f := F2) (S := gG)
      (T := gG.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
        ([] : List (Equiv.Perm (Fin (N * N))))))
      (by show y₅.regs aFr = F2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs aS) gG F2; rw [em₅]; subst hy₅; wram_simp
          exact hG₄)
      (by show PermListAt w y₅.mem (y₅.regs aT) _ F2; rw [em₅]; subst hy₅; wram_simp
          exact hOG₄)
      (hfit.of_le (by rw [hlg, min_self]; omega))
  rw [hlg, min_self] at hy₆ hhi₆
  rw [radQ_pairGens_emb O [] gG] at hG₆
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      y₆.regs q = y₅.regs q := fun q hq => hframe₆ q fun k => tbk_ne _ _ k q hq
  obtain ⟨F3, hF3⟩ : ∃ p, y₆.regs aFr = p := ⟨_, rfl⟩
  have hres₆' : y₆.regs aRes = F2 := hres₆
  have hG₆' : PermListAt w y₆.mem F2 (gG.map (radEmb N)) F3 := by rw [← hF3]; exact hG₆
  have hhi₆' : F3 ≤ F2 + PairGensW.alloc N (N * N) gG.length := by rw [← hF3]; exact hhi₆
  have hlo₆' : F2 ≤ F3 := by have := hG₆'.1; omega
  have m₆ : ∀ a < F2, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  have y₆pK : y₆.regs pK = PK := by rw [k₆ pK (by simp)]; subst hy₅; wram_simp [y₄pK]
  have y₆pOK : y₆.regs pOK = F1 := by
    rw [k₆ pOK (by simp)]; subst hy₅; wram_simp
  wram_exec [hres₆', hF3, y₆pK, y₆pOK]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  -- `gK.map (radEmb N)`
  obtain ⟨y₈, hy₈, hres₈, hK₈, hhi₈, hmem₈, -, -, hframe₈⟩ :=
    PairGensW.exec_rename (tbk C (le_preBk C)) (tbk_injective _ _) y₇ (f := F3) (S := gK)
      (T := gK.map (slpMap O ([] : List (Equiv.Perm (Fin N)))
        ([] : List (Equiv.Perm (Fin (N * N))))))
      (by show y₇.regs aFr = F3; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs aS) gK F3; rw [em₇]; subst hy₇; wram_simp
          exact (hK₄.mono_mem m₆).mono hlo₆')
      (by show PermListAt w y₇.mem (y₇.regs aT) _ F3; rw [em₇]; subst hy₇; wram_simp
          exact ((hOK₄'.mono_mem fun a ha => m₆ a (by omega)).mono (by omega)))
      (hfit.of_le (by rw [hlk, min_self]; omega))
  rw [hlk, min_self] at hy₈ hhi₈
  rw [radQ_pairGens_emb O [] gK] at hK₈
  refine WP.of_execWithin hy₈ ?_
  have k₈ : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      y₈.regs q = y₇.regs q := fun q hq => hframe₈ q fun k => tbk_ne _ _ k q hq
  obtain ⟨F4, hF4⟩ : ∃ p, y₈.regs aFr = p := ⟨_, rfl⟩
  have hres₈' : y₈.regs aRes = F3 := hres₈
  have hK₈' : PermListAt w y₈.mem F3 (gK.map (radEmb N)) F4 := by rw [← hF4]; exact hK₈
  have hhi₈' : F4 ≤ F3 + PairGensW.alloc N (N * N) gK.length := by rw [← hF4]; exact hhi₈
  have hlo₈' : F3 ≤ F4 := by have := hK₈'.1; omega
  have m₈ : ∀ a < F3, y₈.mem a = y₆.mem a := fun a ha => by rw [hmem₈ a ha, em₇]
  have back : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      q ≠ pOK → q ≠ frontier → q ≠ pOG → q ≠ pG2 → y₈.regs q = y₁.regs q := by
    intro q hq e1 e2 e3 e4
    rw [k₈ q hq]; subst hy₇; wram_simp; rw [k₆ q hq]; subst hy₅; wram_simp
    exact back₄ q hq e1 e2 e3
  have y₈pG2 : y₈.regs pG2 = F2 := by rw [k₈ pG2 (by simp)]; subst hy₇; wram_simp
  wram_exec [hres₈', hF4]
  have bk : ∀ q : Fin (14 + Dd.r + 32 + (16 + PreimageGensW.bk C)), q.val < 14 + Dd.r + 32 →
      q ≠ pOK → q ≠ frontier → q ≠ pOG → q ≠ pG2 → q ≠ pK2 →
      y₈.regs q = y₁.regs q := fun q hq e1 e2 e3 e4 _ => back q hq e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [bk nN (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hN]
  · wram_simp [bk n2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hN]
  · wram_simp [bk dD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hN]
  · wram_simp [bk pE (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hf]
  · wram_simp
    rw [m₈ f (by omega), m₆ f (by omega), m₄ f (by omega), m₂ f (by omega)]
    exact y₁f
  · wram_simp [y₈pG2]
    exact (hG₆'.mono_mem m₈).mono hlo₈'
  · wram_simp
    exact hK₈'
  · wram_simp
    rw [m₈ a (by omega), m₆ a (by omega), m₄ a (by omega), m₂ a (by omega), m₁ a ha]
  · wram_simp [bk pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hPG]
  · wram_simp [bk pK (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hPK]
  · wram_simp [bk beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hbeta]
  · wram_simp [bk half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hhalf]
  · wram_simp [bk c0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hc0]
  · wram_simp [bk c1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁
    wram_simp [hc1]

end RadTopW

end ShortestVectorLIP.WordRAM.KL90W
