import SingleExponentialLIP.WordRAM.Groups.Lemma10
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter3

/-!
# Lemma 10 on the word RAM: the main theorem

The refinement theorem for the program `Lemma10W.program K` of `WordRAM/Groups/Lemma10.lean`
(Lemma 10 of the paper, *A faithful permutation action of small degree*): the program computes
`Algorithm.Lemma10.lemma10F M P16 O15 O11 O6 OL S` exactly, calling the cited codes `K` exactly as
`lemma10F` calls the oracles. No numbered result of the paper is proved here; the correctness of
the outputs is `lemma10F_spec` (Level F).

## Main results

* `Lemma10W.exec`: for the generators `S` at `pS` (`GLListAt`), entries of the generators within
  `2^b` and a digit bound `L` on the entries of every element of `⟨S⟩`, within `time K S L b`
  instructions and `alloc K S L b` cells the program leaves `(lemma10F …).m` in `resM`,
  `(lemma10F …).gens` at `resG` (`GLListAt`) and at `resGP` (`GLPairListAt`),
  `(lemma10F …).perms` at `resP` (`PermListAt`) and `(lemma10F …).T` at `resT`
  (`GLPairListAt`). No validity hypothesis on `S` is needed for exactness: every matrix handled
  lies in `⟨S⟩`. `exec_rename`: the same on renamed registers.
* `exec_isometry`: for `Q`-isometries `S` of a positive definite `Q` whose entries have numerators
  and denominators within `2^bQ` (the hypotheses of `lemma10F_spec`), the digit bounds are
  explicit: `b = isoB d bQ` (`IntBoundW.isoBits`) and `L = isoL d bQ` (`VecTransporterW.isoL`,
  Lemma 8, Eq. (20)).
* `exec_citedRun`: the `CitedRun` shape of `WordRAM/OracleContracts.lean` with
  `ctime K Q S = time + alloc` at `bQ = qBits Q` (`le_qBits`), `keep = [beta, half]`: the shape
  of the contract `PointFilterW.Lemma10Code` of Corollary 1's outer loop (see the agent report).
* Level F, all `rfl`: `lemma10F_m`, `lemma10F_gens`, `lemma10F_perms`, `lemma10F_T`.
* Bounds on the counts in the costs: `length_gRF_le` (the radical, at most
  `rB K d |S| = (c₁₆ (3^d + |S| + 1))^c₁₆`, from `run_size` of P16), `length_TsF_le` (at most
  `(3^d)²` socle factors), `length_ibIdx_le_TsF`, `length_hT_snd_le` (`|T₁| ≤ 3^{3d} 2^{3d}`,
  Lemma 9), `length_PTF_le` (the transversal of `H/J` has at most `|S_B|² ≤ 240^{2d}` elements,
  assuming [GK00] and [Rob24]); the stage-6 bounds `time6a_le`, `alloc6a_le`, `time6b_le`,
  `alloc6b_le` at the orbit bound `240^{2d}` (never `N!`); and stage 3 in closed form
  (`time3_le`: in `3^d`, `|S|` and the contract constants only, through
  `SocleFactorsW.time_le_poly` and `iterTimeBound_le`; `alloc3_le_time3`).

## Not done here

Closed forms for the remaining data-dependent counts: the generators of the factors (`facL`),
`|H|` and `|gens|`, the program lengths `progL`, and the cost of the assignment
(`AssignW.time`, which needs closed forms of `GenPairW.time`, i.e. monotonicity of `OrderW.time`
and `ValsW.time` in the degree). The cost functions of these files are not yet in
`WordRAM/CostMono.lean`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma10W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm TupleTransporterW

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle}
  {O6 : QuotientCentralizerOracle} {OL : SimpleQuotientRepOracle}

/-! ### Lemma 10 on the word RAM -/

/-- The degree of `lemma10F`. -/
theorem lemma10F_m {d : ℕ} (S : List (GL (Fin d) ℤ)) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m =
      AltFactors.altTotal M OL (TsF P16 O15 O11 O6 S) (gRF P16 S) +
        (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length := rfl

/-- The generators of `J` of `lemma10F`. -/
theorem lemma10F_gens {d : ℕ} (S : List (GL (Fin d) ℤ)) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens = GF M P16 O15 O11 O6 OL S := rfl

/-- The images of the generators of `J` of `lemma10F`. -/
theorem lemma10F_perms {d : ℕ} (S : List (GL (Fin d) ℤ)) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms = (GF M P16 O15 O11 O6 OL S).map fun g =>
      Lemma10.omegaPerm M OL (TsF P16 O15 O11 O6 S) (gRF P16 S) (permOf3 g) := rfl

/-- The transversal of `lemma10F`. -/
theorem lemma10F_T {d : ℕ} (S : List (GL (Fin d) ℤ)) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T = TF M P16 O15 O11 O6 OL S := rfl

set_option maxHeartbeats 64000000 in
/-- **Lemma 10 on the word RAM** (refines `lemma10F M P16 O15 O11 O6 OL S` of
`Algorithm/Lemma10F.lean` exactly). For `w ≥ 2`, the generators `S` of `G ≤ GL_d(ℤ)` at `pS`
(`GLListAt`) below the frontier `f`, `d` in `dd`, `radix w` in `beta`, `w / 2` in `half`, entries
of the generators within `2^b`, a digit bound `L` for the entries of every element of `⟨S⟩`, and
`f + alloc K S L b` fitting a word, `program K` runs the cited codes `K` (constructive
membership, [KL90] P16(i), P15(i), P11(iii), P6(i), [LST26]) exactly as `lemma10F` calls the
oracles, and within `time K S L b` instructions leaves the degree `m = |Ω|` in `resM`, the
generators of `J` at `resG` (`GLListAt`) and at `resGP` (`GLPairListAt`, with inverses), their
images under `ρ` at `resP` (`PermListAt`) and the left transversal `T` of `G/J` at `resT`
(`GLPairListAt`), all valid below the final frontier. Memory below `f` and the input registers
(`pS`, `dd`, `beta`, `half` and the unused `pq`, `ph`) are unchanged. -/
theorem exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkSize K))
    {d L b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLListAt w x.mem (x.regs pS) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc K S L b)) :
    ∃ y, ExecWithin w (program K) x y (time K S L b) ∧
      y.regs resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs resG) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resGP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs resP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc K S L b ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 ∧ y.regs pq = x.regs pq ∧ y.regs ph = x.regs ph := by
  -- Level-F facts: digit bounds for every matrix handled
  have hLS : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L :=
    fun g hg => hL g (Subgroup.subset_closure hg)
  have hclH := closureList_hT_le M P16 S
  have hLb : ∀ g ∈ Subgroup.closure {u | u ∈ (hT M P16 S).1}, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ L := fun g hg => hL g (hclH hg)
  have hLH : ∀ g ∈ (hT M P16 S).1, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L :=
    fun g hg => hLb g (Subgroup.subset_closure hg)
  have hL₁ : ∀ t ∈ (hT M P16 S).2, ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L := by
    intro t ht r c
    have htS := (hT_mem M P16 S).2 t ht
    exact ⟨hL t htS r c, hL _ (inv_mem htS) r c⟩
  have h1L : ∀ i j, digitLen w ((1 : GL (Fin d) ℤ).1 i j).natAbs ≤ L := hL 1 (one_mem _)
  have hLg : ∀ g ∈ GF M P16 O15 O11 O6 OL S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L := by
    intro g hg
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hg
    exact hLb _ (SLP.eval_mem_closure _ _)
  have hal : alloc K S L b = alloc1 K d S.length L b + alloc2 K d S.length + alloc3 K S +
      alloc4 K S + alloc5 K S + alloc6a K S + alloc6b K S + alloc7a K S L + alloc7b K S L +
      alloc8a K S + alloc8b K S := rfl
  have ha1 : 1 + RemoveRadicalW.alloc K.CP K.CM d S.length L b ≤ alloc1 K d S.length L b := by
    unfold alloc1; exact Nat.le_add_right _ _
  have hSf := hS.1
  -- stage 1
  obtain ⟨y₁, hy₁, p₁⟩ := stage1_exec K hw x hf hdd hbeta hhalf hS hb hL (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  have lo₁ : f + 1 ≤ F₁ := by rw [← hF₁]; exact p₁.lo
  have hi₁ : F₁ ≤ f + alloc1 K d S.length L b := by have := p₁.hi; omega
  have k₁ := p₁.keep
  have y₁pS : y₁.regs pS = x.regs pS := k₁ pS (by simp) (by simp)
  have y₁dd : y₁.regs dd = d := (k₁ dd (by simp) (by simp)).trans hdd
  have y₁beta : y₁.regs beta = radix w := (k₁ beta (by simp) (by simp)).trans hbeta
  have y₁half : y₁.regs half = w / 2 := (k₁ half (by simp) (by simp)).trans hhalf
  have hH₁ : GLPairListAt w y₁.mem (y₁.regs pH) (hT M P16 S).1 F₁ := by
    rw [← hF₁]; exact p₁.hH
  have hT1₁ : GLPairListAt w y₁.mem (y₁.regs pT1) (hT M P16 S).2 F₁ := by
    rw [← hF₁]; exact p₁.hT1
  have hHL₁ : GLListAt w y₁.mem (y₁.regs pHL) (hT M P16 S).1 F₁ := by
    rw [← hF₁]; exact p₁.hHL
  have hS₁ : GLListAt w y₁.mem (y₁.regs pS) S F₁ := by
    rw [y₁pS]; exact (hS.mono_mem p₁.mem_lt).mono (by omega)
  have hE₁ : PermListAt w y₁.mem (y₁.regs pE) ([] : List (Equiv.Perm (Fin (3 ^ d)))) F₁ := by
    rw [p₁.pE_eq]; exact ⟨by omega, p₁.empty, fun k hk => absurd hk (by simp)⟩
  -- stage 2
  obtain ⟨y₂, hy₂, p₂⟩ := stage2_exec K hw y₁ (L := L) hF₁ y₁beta y₁half hS₁ hLS hE₁
    (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  have lo₂ : F₁ ≤ F₂ := by rw [← hF₂]; exact p₂.lo
  have hi₂ : F₂ ≤ F₁ + alloc2 K d S.length := by rw [← hF₂]; exact p₂.hi
  have k₂ := p₂.keep
  have m₂ := p₂.mem_lt
  have y₂n3 : y₂.regs n3 = 3 ^ d := (k₂ n3 (by simp) (by simp)).trans p₁.n3_eq
  have y₂dd : y₂.regs dd = d := (k₂ dd (by simp) (by simp)).trans y₁dd
  have y₂beta : y₂.regs beta = radix w := (k₂ beta (by simp) (by simp)).trans y₁beta
  have y₂half : y₂.regs half = w / 2 := (k₂ half (by simp) (by simp)).trans y₁half
  have h3S₂ : PermListAt w y₂.mem (y₂.regs p3S) (S.map permOf3) F₂ := by
    rw [← hF₂]; exact p₂.h3S
  have hR₂ : PermListAt w y₂.mem (y₂.regs pR) (gRF P16 S) F₂ := by rw [← hF₂]; exact p₂.hR
  have hH₂ : GLPairListAt w y₂.mem (y₂.regs pH) (hT M P16 S).1 F₂ := by
    rw [k₂ pH (by simp) (by simp)]; exact (hH₁.mono_mem m₂).mono lo₂
  have hT1₂ : GLPairListAt w y₂.mem (y₂.regs pT1) (hT M P16 S).2 F₂ := by
    rw [k₂ pT1 (by simp) (by simp)]; exact (hT1₁.mono_mem m₂).mono lo₂
  have hHL₂ : GLListAt w y₂.mem (y₂.regs pHL) (hT M P16 S).1 F₂ := by
    rw [k₂ pHL (by simp) (by simp)]; exact (hHL₁.mono_mem m₂).mono lo₂
  -- stage 3
  obtain ⟨y₃, hy₃, p₃⟩ := stage3_exec K hw y₂ hF₂ y₂n3 y₂beta y₂half h3S₂ hR₂
    (hfit.of_le (by omega))
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  have lo₃ : F₂ ≤ F₃ := by rw [← hF₃]; exact p₃.lo
  have hi₃ : F₃ ≤ F₂ + alloc3 K S := by rw [← hF₃]; exact p₃.hi
  have k₃ := p₃.keep
  have m₃ := p₃.mem_lt
  have y₃n3 : y₃.regs n3 = 3 ^ d := (k₃ n3 (by simp) (by simp)).trans y₂n3
  have y₃dd : y₃.regs dd = d := (k₃ dd (by simp) (by simp)).trans y₂dd
  have y₃beta : y₃.regs beta = radix w := (k₃ beta (by simp) (by simp)).trans y₂beta
  have y₃half : y₃.regs half = w / 2 := (k₃ half (by simp) (by simp)).trans y₂half
  have hTs₃ : PermListListAt w y₃.mem (y₃.regs pTs) (TsF P16 O15 O11 O6 S) F₃ := by
    rw [← hF₃]; exact p₃.hTs
  have hR₃ : PermListAt w y₃.mem (y₃.regs pR) (gRF P16 S) F₃ := by
    rw [k₃ pR (by simp) (by simp)]; exact (hR₂.mono_mem m₃).mono lo₃
  have hH₃ : GLPairListAt w y₃.mem (y₃.regs pH) (hT M P16 S).1 F₃ := by
    rw [k₃ pH (by simp) (by simp)]; exact (hH₂.mono_mem m₃).mono lo₃
  have hT1₃ : GLPairListAt w y₃.mem (y₃.regs pT1) (hT M P16 S).2 F₃ := by
    rw [k₃ pT1 (by simp) (by simp)]; exact (hT1₂.mono_mem m₃).mono lo₃
  have hHL₃ : GLListAt w y₃.mem (y₃.regs pHL) (hT M P16 S).1 F₃ := by
    rw [k₃ pHL (by simp) (by simp)]; exact (hHL₂.mono_mem m₃).mono lo₃
  -- stage 4
  obtain ⟨y₄, hy₄, p₄⟩ := stage4_exec K hw y₃ hF₃ y₃n3 y₃beta y₃half hTs₃ hR₃
    (hfit.of_le (by omega))
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  have lo₄ : F₃ ≤ F₄ := by rw [← hF₄]; exact p₄.lo
  have hi₄ : F₄ ≤ F₃ + alloc4 K S := by rw [← hF₄]; exact p₄.hi
  have k₄ := p₄.keep
  have m₄ := p₄.mem_lt
  have y₄n3 : y₄.regs n3 = 3 ^ d := (k₄ n3 (by simp) (by simp)).trans y₃n3
  have y₄dd : y₄.regs dd = d := (k₄ dd (by simp) (by simp)).trans y₃dd
  have y₄beta : y₄.regs beta = radix w := (k₄ beta (by simp) (by simp)).trans y₃beta
  have y₄half : y₄.regs half = w / 2 := (k₄ half (by simp) (by simp)).trans y₃half
  have hB₄ : WordsAt y₄.mem (y₄.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₄ := by
    rw [← hF₄]; exact p₄.hB
  have hnB₄ := p₄.nB_eq
  have hIB₄ : PermListListAt w y₄.mem (y₄.regs pIB) (IBF M P16 O15 O11 O6 OL S) F₄ := by
    rw [← hF₄]; exact p₄.hIB
  have hTs₄ : PermListListAt w y₄.mem (y₄.regs pTs) (TsF P16 O15 O11 O6 S) F₄ := by
    rw [k₄ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₃.mono_mem m₄) lo₄
  have hR₄ : PermListAt w y₄.mem (y₄.regs pR) (gRF P16 S) F₄ := by
    rw [k₄ pR (by simp) (by simp)]; exact (hR₃.mono_mem m₄).mono lo₄
  have hH₄ : GLPairListAt w y₄.mem (y₄.regs pH) (hT M P16 S).1 F₄ := by
    rw [k₄ pH (by simp) (by simp)]; exact (hH₃.mono_mem m₄).mono lo₄
  have hT1₄ : GLPairListAt w y₄.mem (y₄.regs pT1) (hT M P16 S).2 F₄ := by
    rw [k₄ pT1 (by simp) (by simp)]; exact (hT1₃.mono_mem m₄).mono lo₄
  have hHL₄ : GLListAt w y₄.mem (y₄.regs pHL) (hT M P16 S).1 F₄ := by
    rw [k₄ pHL (by simp) (by simp)]; exact (hHL₃.mono_mem m₄).mono lo₄
  -- stage 5
  obtain ⟨y₅, hy₅, p₅⟩ := stage5_exec K hw y₄ (L := L) hF₄ y₄n3 y₄beta y₄half hHL₄ hLH hIB₄ hR₄
    (hfit.of_le (by omega))
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  have lo₅ : F₄ ≤ F₅ := by rw [← hF₅]; exact p₅.lo
  have hi₅ : F₅ ≤ F₄ + alloc5 K S := by rw [← hF₅]; exact p₅.hi
  have k₅ := p₅.keep
  have m₅ := p₅.mem_lt
  have y₅n3 : y₅.regs n3 = 3 ^ d := (k₅ n3 (by simp) (by simp)).trans y₄n3
  have y₅dd : y₅.regs dd = d := (k₅ dd (by simp) (by simp)).trans y₄dd
  have y₅beta : y₅.regs beta = radix w := (k₅ beta (by simp) (by simp)).trans y₄beta
  have y₅half : y₅.regs half = w / 2 := (k₅ half (by simp) (by simp)).trans y₄half
  have hH3₅ : PermListAt w y₅.mem (y₅.regs pH3) (gHF M P16 S) F₅ := by
    rw [← hF₅]; exact p₅.hH3
  have hA₅ : PairStabW.PairListAt w y₅.mem (y₅.regs pA)
      (PairStabilizer.assignment M OL (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)) F₅ := by
    rw [← hF₅]; exact p₅.hA
  have hB₅ : WordsAt y₅.mem (y₅.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₅ := by
    rw [k₅ pB (by simp) (by simp)]; exact (hB₄.mono_mem m₅).mono lo₅
  have hnB₅ : y₅.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    (k₅ nB (by simp) (by simp)).trans hnB₄
  have hTs₅ : PermListListAt w y₅.mem (y₅.regs pTs) (TsF P16 O15 O11 O6 S) F₅ := by
    rw [k₅ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₄.mono_mem m₅) lo₅
  have hR₅ : PermListAt w y₅.mem (y₅.regs pR) (gRF P16 S) F₅ := by
    rw [k₅ pR (by simp) (by simp)]; exact (hR₄.mono_mem m₅).mono lo₅
  have hH₅ : GLPairListAt w y₅.mem (y₅.regs pH) (hT M P16 S).1 F₅ := by
    rw [k₅ pH (by simp) (by simp)]; exact (hH₄.mono_mem m₅).mono lo₅
  have hT1₅ : GLPairListAt w y₅.mem (y₅.regs pT1) (hT M P16 S).2 F₅ := by
    rw [k₅ pT1 (by simp) (by simp)]; exact (hT1₄.mono_mem m₅).mono lo₅
  -- stage 6a
  obtain ⟨y₆, hy₆, p₆⟩ := stage6a_exec K hw y₅ hF₅ y₅n3 y₅beta y₅half hH3₅ hA₅ hR₅
    (hfit.of_le (by omega))
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs frontier = v := ⟨_, rfl⟩
  have lo₆ : F₅ ≤ F₆ := by rw [← hF₆]; exact p₆.lo
  have hi₆ : F₆ ≤ F₅ + alloc6a K S := by rw [← hF₆]; exact p₆.hi
  have k₆ := p₆.keep
  have m₆ := p₆.mem_lt
  have y₆n3 : y₆.regs n3 = 3 ^ d := (k₆ n3 (by simp) (by simp)).trans y₅n3
  have y₆dd : y₆.regs dd = d := (k₆ dd (by simp) (by simp)).trans y₅dd
  have y₆beta : y₆.regs beta = radix w := (k₆ beta (by simp) (by simp)).trans y₅beta
  have y₆half : y₆.regs half = w / 2 := (k₆ half (by simp) (by simp)).trans y₅half
  have hPT₆ : PermProgListAt w y₆.mem (y₆.regs pPT) (PTF M P16 O15 O11 O6 OL S) F₆ := by
    rw [← hF₆]; exact p₆.hPT
  have hH3₆ : PermListAt w y₆.mem (y₆.regs pH3) (gHF M P16 S) F₆ := by
    rw [k₆ pH3 (by simp) (by simp)]; exact (hH3₅.mono_mem m₆).mono lo₆
  have hA₆ : PairStabW.PairListAt w y₆.mem (y₆.regs pA)
      (PairStabilizer.assignment M OL (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)) F₆ := by
    rw [k₆ pA (by simp) (by simp)]; exact (hA₅.mono_mem m₆).mono lo₆
  have hB₆ : WordsAt y₆.mem (y₆.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₆ := by
    rw [k₆ pB (by simp) (by simp)]; exact (hB₅.mono_mem m₆).mono lo₆
  have hnB₆ : y₆.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    (k₆ nB (by simp) (by simp)).trans hnB₅
  have hTs₆ : PermListListAt w y₆.mem (y₆.regs pTs) (TsF P16 O15 O11 O6 S) F₆ := by
    rw [k₆ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₅.mono_mem m₆) lo₆
  have hR₆ : PermListAt w y₆.mem (y₆.regs pR) (gRF P16 S) F₆ := by
    rw [k₆ pR (by simp) (by simp)]; exact (hR₅.mono_mem m₆).mono lo₆
  have hH₆ : GLPairListAt w y₆.mem (y₆.regs pH) (hT M P16 S).1 F₆ := by
    rw [k₆ pH (by simp) (by simp)]; exact (hH₅.mono_mem m₆).mono lo₆
  have hT1₆ : GLPairListAt w y₆.mem (y₆.regs pT1) (hT M P16 S).2 F₆ := by
    rw [k₆ pT1 (by simp) (by simp)]; exact (hT1₅.mono_mem m₆).mono lo₆
  -- stage 6b
  obtain ⟨y₇, hy₇, p₇⟩ := stage6b_exec K hw y₆ hF₆ y₆n3 y₆beta y₆half hH3₆ hA₆ hR₆
    (hfit.of_le (by omega))
  obtain ⟨F₇, hF₇⟩ : ∃ v, y₇.regs frontier = v := ⟨_, rfl⟩
  have lo₇ : F₆ ≤ F₇ := by rw [← hF₇]; exact p₇.lo
  have hi₇ : F₇ ≤ F₆ + alloc6b K S := by rw [← hF₇]; exact p₇.hi
  have k₇ := p₇.keep
  have m₇ := p₇.mem_lt
  have y₇dd : y₇.regs dd = d := (k₇ dd (by simp) (by simp)).trans y₆dd
  have y₇beta : y₇.regs beta = radix w := (k₇ beta (by simp) (by simp)).trans y₆beta
  have y₇half : y₇.regs half = w / 2 := (k₇ half (by simp) (by simp)).trans y₆half
  have hPS₇ : PermProgListAt w y₇.mem (y₇.regs pPS) (PSF M P16 O15 O11 O6 OL S) F₇ := by
    rw [← hF₇]; exact p₇.hPS
  have hPT₇ : PermProgListAt w y₇.mem (y₇.regs pPT) (PTF M P16 O15 O11 O6 OL S) F₇ := by
    rw [k₇ pPT (by simp) (by simp)]; exact (hPT₆.mono_mem m₇).mono lo₇
  have hB₇ : WordsAt y₇.mem (y₇.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₇ := by
    rw [k₇ pB (by simp) (by simp)]; exact (hB₆.mono_mem m₇).mono lo₇
  have hnB₇ : y₇.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    (k₇ nB (by simp) (by simp)).trans hnB₆
  have hTs₇ : PermListListAt w y₇.mem (y₇.regs pTs) (TsF P16 O15 O11 O6 S) F₇ := by
    rw [k₇ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₆.mono_mem m₇) lo₇
  have hR₇ : PermListAt w y₇.mem (y₇.regs pR) (gRF P16 S) F₇ := by
    rw [k₇ pR (by simp) (by simp)]; exact (hR₆.mono_mem m₇).mono lo₇
  have hH₇ : GLPairListAt w y₇.mem (y₇.regs pH) (hT M P16 S).1 F₇ := by
    rw [k₇ pH (by simp) (by simp)]; exact (hH₆.mono_mem m₇).mono lo₇
  have hT1₇ : GLPairListAt w y₇.mem (y₇.regs pT1) (hT M P16 S).2 F₇ := by
    rw [k₇ pT1 (by simp) (by simp)]; exact (hT1₆.mono_mem m₇).mono lo₇
  -- stage 7a
  obtain ⟨y₈, hy₈, p₈⟩ := stage7a_exec K hw y₇ (L := L) hF₇ y₇dd y₇beta hPS₇ hH₇ hLb
    (hfit.of_le (by omega))
  obtain ⟨F₈, hF₈⟩ : ∃ v, y₈.regs frontier = v := ⟨_, rfl⟩
  have lo₈ : F₇ ≤ F₈ := by rw [← hF₈]; exact p₈.lo
  have hi₈ : F₈ ≤ F₇ + alloc7a K S L := by rw [← hF₈]; exact p₈.hi
  have k₈ := p₈.keep
  have m₈ := p₈.mem_lt
  have y₈dd : y₈.regs dd = d := (k₈ dd (by simp) (by simp)).trans y₇dd
  have y₈beta : y₈.regs beta = radix w := (k₈ beta (by simp) (by simp)).trans y₇beta
  have y₈half : y₈.regs half = w / 2 := (k₈ half (by simp) (by simp)).trans y₇half
  have hGP₈ : GLPairListAt w y₈.mem (y₈.regs resGP) (GF M P16 O15 O11 O6 OL S) F₈ := by
    rw [← hF₈]; exact p₈.hGP
  have hG₈ : GLListAt w y₈.mem (y₈.regs resG) (GF M P16 O15 O11 O6 OL S) F₈ := by
    rw [← hF₈]; exact p₈.hG
  have hPT₈ : PermProgListAt w y₈.mem (y₈.regs pPT) (PTF M P16 O15 O11 O6 OL S) F₈ := by
    rw [k₈ pPT (by simp) (by simp)]; exact (hPT₇.mono_mem m₈).mono lo₈
  have hB₈ : WordsAt y₈.mem (y₈.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₈ := by
    rw [k₈ pB (by simp) (by simp)]; exact (hB₇.mono_mem m₈).mono lo₈
  have hnB₈ : y₈.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    (k₈ nB (by simp) (by simp)).trans hnB₇
  have hTs₈ : PermListListAt w y₈.mem (y₈.regs pTs) (TsF P16 O15 O11 O6 S) F₈ := by
    rw [k₈ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₇.mono_mem m₈) lo₈
  have hR₈ : PermListAt w y₈.mem (y₈.regs pR) (gRF P16 S) F₈ := by
    rw [k₈ pR (by simp) (by simp)]; exact (hR₇.mono_mem m₈).mono lo₈
  have hH₈ : GLPairListAt w y₈.mem (y₈.regs pH) (hT M P16 S).1 F₈ := by
    rw [k₈ pH (by simp) (by simp)]; exact (hH₇.mono_mem m₈).mono lo₈
  have hT1₈ : GLPairListAt w y₈.mem (y₈.regs pT1) (hT M P16 S).2 F₈ := by
    rw [k₈ pT1 (by simp) (by simp)]; exact (hT1₇.mono_mem m₈).mono lo₈
  -- stage 7b
  obtain ⟨y₉, hy₉, p₉⟩ := stage7b_exec K hw y₈ (L := L) hF₈ y₈dd y₈beta hPT₈ hH₈ hT1₈ hLb hL₁
    (hfit.of_le (by omega))
  obtain ⟨F₉, hF₉⟩ : ∃ v, y₉.regs frontier = v := ⟨_, rfl⟩
  have lo₉ : F₈ ≤ F₉ := by rw [← hF₉]; exact p₉.lo
  have hi₉ : F₉ ≤ F₈ + alloc7b K S L := by rw [← hF₉]; exact p₉.hi
  have k₉ := p₉.keep
  have m₉ := p₉.mem_lt
  have y₉dd : y₉.regs dd = d := (k₉ dd (by simp) (by simp)).trans y₈dd
  have y₉beta : y₉.regs beta = radix w := (k₉ beta (by simp) (by simp)).trans y₈beta
  have y₉half : y₉.regs half = w / 2 := (k₉ half (by simp) (by simp)).trans y₈half
  have hTT₉ : GLPairListAt w y₉.mem (y₉.regs resT) (TF M P16 O15 O11 O6 OL S) F₉ := by
    rw [← hF₉]; exact p₉.hTT
  have hGP₉ : GLPairListAt w y₉.mem (y₉.regs resGP) (GF M P16 O15 O11 O6 OL S) F₉ := by
    rw [k₉ resGP (by simp) (by simp)]; exact (hGP₈.mono_mem m₉).mono lo₉
  have hG₉ : GLListAt w y₉.mem (y₉.regs resG) (GF M P16 O15 O11 O6 OL S) F₉ := by
    rw [k₉ resG (by simp) (by simp)]; exact (hG₈.mono_mem m₉).mono lo₉
  have hB₉ : WordsAt y₉.mem (y₉.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₉ := by
    rw [k₉ pB (by simp) (by simp)]; exact (hB₈.mono_mem m₉).mono lo₉
  have hnB₉ : y₉.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    (k₉ nB (by simp) (by simp)).trans hnB₈
  have hTs₉ : PermListListAt w y₉.mem (y₉.regs pTs) (TsF P16 O15 O11 O6 S) F₉ := by
    rw [k₉ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₈.mono_mem m₉) lo₉
  have hR₉ : PermListAt w y₉.mem (y₉.regs pR) (gRF P16 S) F₉ := by
    rw [k₉ pR (by simp) (by simp)]; exact (hR₈.mono_mem m₉).mono lo₉
  -- stage 8a
  obtain ⟨y₁₀, hy₁₀, p₁₀⟩ := stage8a_exec K hw y₉ (L := L) hF₉ y₉dd y₉beta y₉half hTs₉ hR₉ hB₉
    hnB₉ h1L (hfit.of_le (by omega))
  obtain ⟨F₁₀, hF₁₀⟩ : ∃ v, y₁₀.regs frontier = v := ⟨_, rfl⟩
  have lo₁₀ : F₉ ≤ F₁₀ := by rw [← hF₁₀]; exact p₁₀.lo
  have hi₁₀ : F₁₀ ≤ F₉ + alloc8a K S := by rw [← hF₁₀]; exact p₁₀.hi
  have k₁₀ := p₁₀.keep
  have m₁₀ := p₁₀.mem_lt
  have y₁₀beta : y₁₀.regs beta = radix w := (k₁₀ beta (by simp) (by simp)).trans y₉beta
  have y₁₀half : y₁₀.regs half = w / 2 := (k₁₀ half (by simp) (by simp)).trans y₉half
  have hTT₁₀ : GLPairListAt w y₁₀.mem (y₁₀.regs resT) (TF M P16 O15 O11 O6 OL S) F₁₀ := by
    rw [k₁₀ resT (by simp) (by simp)]; exact (hTT₉.mono_mem m₁₀).mono lo₁₀
  have hGP₁₀ : GLPairListAt w y₁₀.mem (y₁₀.regs resGP) (GF M P16 O15 O11 O6 OL S) F₁₀ := by
    rw [k₁₀ resGP (by simp) (by simp)]; exact (hGP₉.mono_mem m₁₀).mono lo₁₀
  have hG₁₀ : GLListAt w y₁₀.mem (y₁₀.regs resG) (GF M P16 O15 O11 O6 OL S) F₁₀ := by
    rw [k₁₀ resG (by simp) (by simp)]; exact (hG₉.mono_mem m₁₀).mono lo₁₀
  have hB₁₀ : WordsAt y₁₀.mem (y₁₀.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₁₀ := by
    rw [k₁₀ pB (by simp) (by simp)]; exact (hB₉.mono_mem m₁₀).mono lo₁₀
  have hnB₁₀ : y₁₀.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    (k₁₀ nB (by simp) (by simp)).trans hnB₉
  have hTs₁₀ : PermListListAt w y₁₀.mem (y₁₀.regs pTs) (TsF P16 O15 O11 O6 S) F₁₀ := by
    rw [k₁₀ pTs (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₉.mono_mem m₁₀) lo₁₀
  have hR₁₀ : PermListAt w y₁₀.mem (y₁₀.regs pR) (gRF P16 S) F₁₀ := by
    rw [k₁₀ pR (by simp) (by simp)]; exact (hR₉.mono_mem m₁₀).mono lo₁₀
  -- stage 8b
  obtain ⟨y₁₁, hy₁₁, p₁₁⟩ := stage8b_exec K hw y₁₀ (L := L) hF₁₀ y₁₀beta y₁₀half hG₁₀ hLg
    hTs₁₀ hR₁₀ hB₁₀ hnB₁₀ (hfit.of_le (by omega))
  obtain ⟨F₁₁, hF₁₁⟩ : ∃ v, y₁₁.regs frontier = v := ⟨_, rfl⟩
  have lo₁₁ : F₁₀ ≤ F₁₁ := by rw [← hF₁₁]; exact p₁₁.lo
  have hi₁₁ : F₁₁ ≤ F₁₀ + alloc8b K S := by rw [← hF₁₁]; exact p₁₁.hi
  have k₁₁ := p₁₁.keep
  have m₁₁ := p₁₁.mem_lt
  -- the whole program
  have kall := ((((((((((k₁.trans k₂).trans k₃).trans k₄).trans k₅).trans k₆).trans k₇).trans
    k₈).trans k₉).trans k₁₀).trans k₁₁)
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  refine WP.of_execWithin hy₄ ?_
  wram_exec
  refine WP.of_execWithin hy₅ ?_
  wram_exec
  refine WP.of_execWithin hy₆ ?_
  wram_exec
  refine WP.of_execWithin hy₇ ?_
  wram_exec
  refine WP.of_execWithin hy₈ ?_
  wram_exec
  refine WP.of_execWithin hy₉ ?_
  wram_exec
  refine WP.of_execWithin hy₁₀ ?_
  refine WP.of_execWithin hy₁₁ ?_
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, by omega, by omega, fun c hc => ?_,
    kall pS (by simp) (by simp), (kall dd (by simp) (by simp)).trans hdd,
    (kall beta (by simp) (by simp)).trans hbeta, (kall half (by simp) (by simp)).trans hhalf,
    kall pq (by simp) (by simp), kall ph (by simp) (by simp)⟩
  · rw [k₁₁ resM (by simp) (by simp)]
    exact p₁₀.resM_eq
  · rw [lemma10F_gens, k₁₁ resG (by simp) (by simp), hF₁₁]
    exact (hG₁₀.mono_mem m₁₁).mono lo₁₁
  · rw [lemma10F_gens, k₁₁ resGP (by simp) (by simp), hF₁₁]
    exact (hGP₁₀.mono_mem m₁₁).mono lo₁₁
  · rw [lemma10F_perms]
    exact p₁₁.hP
  · rw [lemma10F_T, k₁₁ resT (by simp) (by simp), hF₁₁]
    exact (hTT₁₀.mono_mem m₁₁).mono lo₁₁
  · rw [m₁₁ c (by omega), m₁₀ c (by omega), m₉ c (by omega), m₈ c (by omega), m₇ c (by omega),
      m₆ c (by omega), m₅ c (by omega), m₄ c (by omega), m₃ c (by omega), m₂ c (by omega),
      p₁.mem_lt c hc]

/-- **Lemma 10 on the word RAM, on renamed registers** (`exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents). -/
theorem exec_rename (K : Codes M P16 O15 O11 O6 OL) {r w : ℕ} (g : Fin (64 + bkSize K) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {d L b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : GLListAt w x.mem (x.regs (g pS)) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc K S L b)) :
    ∃ y, ExecWithin w ((program K).rename g) x y (time K S L b) ∧
      y.regs (g resM) = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs (g resG)) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs (g frontier)) ∧
      GLPairListAt w y.mem (y.regs (g resGP)) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs (g frontier)) ∧
      PermListAt w y.mem (y.regs (g resP)) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs (g frontier)) ∧
      GLPairListAt w y.mem (y.regs (g resT)) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc K S L b ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pS) = x.regs (g pS) ∧ y.regs (g dd) = d ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ y.regs (g pq) = x.regs (g pq) ∧ y.regs (g ph) = x.regs (g ph) ∧
      ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec K hw (x.comap g) hf hdd hbeta hhalf hS hb hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, hframe⟩

/-! ### For isometries of a positive definite form: explicit digit bounds -/

/-- A bit bound for the entries of a rational matrix: the sum of the numerators (in absolute
value) and denominators of its entries. -/
def qBits {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  ∑ i, ∑ j, ((Q i j).num.natAbs + (Q i j).den)

/-- The numerators and denominators of the entries of `Q` are at most `2 ^ qBits Q`. -/
theorem le_qBits {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    (Q i j).num.natAbs ≤ 2 ^ qBits Q ∧ (Q i j).den ≤ 2 ^ qBits Q := by
  have h₁ : (Q i j).num.natAbs + (Q i j).den ≤ ∑ j', ((Q i j').num.natAbs + (Q i j').den) :=
    Finset.single_le_sum (f := fun j' => (Q i j').num.natAbs + (Q i j').den)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h₂ : ∑ j', ((Q i j').num.natAbs + (Q i j').den) ≤ qBits Q :=
    Finset.single_le_sum (f := fun i' => ∑ j', ((Q i' j').num.natAbs + (Q i' j').den))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₃ : qBits Q ≤ 2 ^ qBits Q := (Nat.lt_two_pow_self).le
  omega

/-- The digit bound for the entries of `Q`-isometries (`VecTransporterW.isoL`). -/
abbrev isoL (d bQ : ℕ) : ℕ := VecTransporterW.isoL d bQ

/-- The bit bound for the entries of `Q`-isometries (`IntBoundW.isoBits`). -/
abbrev isoB (d bQ : ℕ) : ℕ := IntBoundW.isoBits d bQ

set_option maxHeartbeats 4000000 in
/-- **Lemma 10 on the word RAM, for isometries of a positive definite form** (the hypotheses of
`lemma10F_spec`): `exec` with the explicit bounds `b = isoBits d bQ` on the entries of the
generators and `L = isoL d bQ` on the digits of the entries of every element of `⟨S⟩` (Lemma 8,
Eq. (20)), for numerators and denominators of the entries of `Q` within `2^bQ`. -/
theorem exec_isometry (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d bQ f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLListAt w x.mem (x.regs pS) S f)
    (hQ : Q.PosDef) (hSQ : ∀ s ∈ S, IsQIsometry Q s)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ bQ ∧ (Q i j).den ≤ 2 ^ bQ)
    (hfit : Fits w (f + alloc K S (isoL d bQ) (isoB d bQ))) :
    ∃ y, ExecWithin w (program K) x y (time K S (isoL d bQ) (isoB d bQ)) ∧
      y.regs resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs resG) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resGP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs resP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc K S (isoL d bQ) (isoB d bQ) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 ∧ y.regs pq = x.regs pq ∧ y.regs ph = x.regs ph :=
  exec K hw x hf hdd hbeta hhalf hS
    (fun g hg i j => IntBoundW.natAbs_entry_le_of_isQIsometry hQ hbQ (hSQ g hg) i j)
    (fun g hg r c => VecTransporterW.digitLen_le_isoL hw hQ hbQ g (closure_le_aut hSQ hg) r c)
    hfit

/-- **The contract bound** used for the `CitedRun` form: instructions plus cells, at the digit
bounds of the isometries of `Q` (`qBits Q`). -/
def ctime (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) : ℕ :=
  time K S (isoL d (qBits Q)) (isoB d (qBits Q)) + alloc K S (isoL d (qBits Q)) (isoB d (qBits Q))

/-- The registers of the contract are distinct. -/
theorem roles_nodup (K : Codes M P16 O15 O11 O6 OL) :
    ([dd, pq, pS, ph, beta, half, frontier, resM, resG, resGP, resP, resT] :
      List (Fin (64 + bkSize K))).Nodup := by
  simp

set_option maxHeartbeats 4000000 in
/-- **Lemma 10 on the word RAM in the `CitedRun` shape** of `WordRAM/OracleContracts.lean`, for
isometries of a positive definite `Q` (the contract expected by Corollary 1's outer loop): within
`ctime K Q S` instructions (which also bounds the cells used) the program leaves the output of
`lemma10F` in `resM`, `resG`, `resGP`, `resP`, `resT`; the frontier ends in `[f, f + ctime]`,
memory below `f` is unchanged, and `beta`, `half` are preserved. -/
theorem exec_citedRun (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (x : Data (64 + bkSize K))
    {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hS : GLListAt w x.mem (x.regs pS) S f) (hQ : Q.PosDef)
    (hSQ : ∀ s ∈ S, IsQIsometry Q s) (hfit : Fits w (f + ctime K Q S)) :
    CitedRun w (program K) x frontier [beta, half] f (ctime K Q S) fun y =>
      y.regs resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs resG) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resGP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs resP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs frontier) := by
  have hc : ctime K Q S = time K S (isoL d (qBits Q)) (isoB d (qBits Q)) +
      alloc K S (isoL d (qBits Q)) (isoB d (qBits Q)) := rfl
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hlo, hhi, hmem, -, -, hb, hh, -, -⟩ :=
    exec_isometry K hw x hf hdd hbeta hhalf hS hQ hSQ (le_qBits Q) (hfit.of_le (by omega))
  refine ⟨y, hy.mono (by omega), ⟨h₁, h₂, h₃, h₄, h₅⟩, hlo, by omega, hmem, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · rw [hb, hbeta]
  · rw [hh, hhalf]

/-! ### Bounds on the counts in the costs -/

section Bounds

variable {d : ℕ}

/-- **The radical generators** number at most the output bound of [KL90, P16(i)]
(`QuotientSolvableRadicalCode.run_size`). -/
theorem length_gRF_le (K : Codes M P16 O15 O11 O6 OL) (S : List (GL (Fin d) ℤ)) :
    (gRF P16 S).length ≤ citedPolyBound K.CP.c (3 ^ d + S.length) := by
  have h := K.CP.run_size (S.map permOf3) []
  rwa [RadicalRemovalW.RadicalGensW.permListsSize_pair_nil, List.length_map] at h

/-- `|I_B|` is at most the number of socle factors. -/
theorem length_ibIdx_le_TsF (S : List (GL (Fin d) ℤ)) :
    (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length ≤
      (TsF P16 O15 O11 O6 S).length :=
  RemoveRadicalW.RhoW.length_ibIdx_le _ _

/-- **The transversal `T₁` of `G/H`** (Lemma 9) has at most `3^{3d} 2^{3d}` elements, for
isometries `S` of a positive definite `Q`. -/
theorem length_hT_snd_le {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    (hT M P16 S).2.length ≤ 3 ^ (3 * d) * 2 ^ (3 * d) := by
  unfold hT
  rcases hrr : RadicalRemoval.removeRadical M P16 S with _ | ⟨Hg, T₁⟩
  · simp
  · simp only [Option.getD_some]
    exact (RadicalRemoval.removeRadical_spec M P16 hQ hS hrr).2.2.2.2.2

/-- **The transversal of `H/J`** (the orbit of the assignment) has at most
`∏_{i∈I_B} |Sᵢ|² = |S_B|² ≤ 240^{2d}` elements, assuming [GK00] (generating pairs) and [Rob24]
(`|S_B| ≤ 240^d`), for isometries `S` of a positive definite `Q`. -/
theorem length_PTF_le (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) :
    (PTF M P16 O15 O11 O6 OL S).length ≤ 240 ^ d * 240 ^ d := by
  have hs := Lemma10.setup_factorsF P16 O15 O11 O6 S
  have hHG := closureList_hT_le M P16 S
  have hlen := PairStabilizer.length_pairTransversal_le hGK M OL hs.factors
    (Lemma10.ibGens_sublist (M := M) (OL := OL)) (gH := (hT M P16 S).1.map permOf3)
    (fun a ha => hs.normalIn.2 a (Lemma10.closureList_map_permOf3_le hHG ha))
    (fun h hh gT hgT => Lemma10.exists_ibGens_conj (M := M) (OL := OL) hs
      (Lemma10.closureList_map_permOf3_le hHG hh) hgT)
  have hsB := Lemma10.prod_relIndex_ibGens_le M P16 O15 O11 O6 OL hRob hQ hS
  have hsq : ∀ (l : List (List (Equiv.Perm (Fin (3 ^ d)))))
      (r : List (Equiv.Perm (Fin (3 ^ d))) → ℕ),
      (l.map fun x => r x ^ 2).prod = (l.map r).prod * (l.map r).prod := by
    intro l r
    simp only [sq]
    exact List.prod_map_mul
  refine hlen.trans ?_
  rw [hsq]
  exact Nat.mul_le_mul hsB hsB

/-- **Stage 6a within the orbit bound** (the time of `PairTransversalW` at `240^{2d}` in place
of the length of the transversal of `H/J`; never `N!`). -/
theorem time6a_le (K : Codes M P16 O15 O11 O6 OL) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    time6a K S ≤ PairStabW.PairTransversalW.time K.CM (3 ^ d) (gHF M P16 S).length
      (gRF P16 S).length (IBF M P16 O15 O11 O6 OL S).length (240 ^ d * 240 ^ d) + 10 := by
  have := PairStabW.ActOrbitW.transTime_mono PairStabW.conjPairsCode
    (PairStabW.pairSetEqvCode K.CM) (3 ^ d) (gHF M P16 S).length (gRF P16 S).length
    (IBF M P16 O15 O11 O6 OL S).length (length_PTF_le (M := M) (O15 := O15) (O11 := O11)
      (O6 := O6) (OL := OL) (P16 := P16) hGK hRob hQ hS)
  unfold time6a
  exact Nat.add_le_add_right this 10

/-- Stage 6a's cells within the orbit bound. -/
theorem alloc6a_le (K : Codes M P16 O15 O11 O6 OL) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    alloc6a K S ≤ PairStabW.PairTransversalW.alloc K.CM (3 ^ d) (gRF P16 S).length
      (IBF M P16 O15 O11 O6 OL S).length (240 ^ d * 240 ^ d) :=
  PairStabW.ActOrbitW.transAlloc_mono PairStabW.conjPairsCode (PairStabW.pairSetEqvCode K.CM)
    (3 ^ d) (gRF P16 S).length (IBF M P16 O15 O11 O6 OL S).length
    (length_PTF_le (M := M) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) (P16 := P16) hGK
      hRob hQ hS)

/-- **Stage 6b within the orbit bound.** -/
theorem time6b_le (K : Codes M P16 O15 O11 O6 OL) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    time6b K S ≤ PairStabW.PairStabGensW.time K.CM (3 ^ d) (gHF M P16 S).length
      (gRF P16 S).length (IBF M P16 O15 O11 O6 OL S).length (240 ^ d * 240 ^ d) + 10 := by
  have := PairStabW.PairStabGensW.time_mono K.CM (3 ^ d) (gHF M P16 S).length
    (gRF P16 S).length (IBF M P16 O15 O11 O6 OL S).length
    (length_PTF_le (M := M) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) (P16 := P16) hGK
      hRob hQ hS)
  unfold time6b
  omega

/-- Stage 6b's cells within the orbit bound. -/
theorem alloc6b_le (K : Codes M P16 O15 O11 O6 OL) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    alloc6b K S ≤ PairStabW.PairStabGensW.alloc K.CM (3 ^ d) (gHF M P16 S).length
      (gRF P16 S).length (IBF M P16 O15 O11 O6 OL S).length (240 ^ d * 240 ^ d) :=
  PairStabW.PairStabGensW.alloc_mono K.CM (3 ^ d) (gHF M P16 S).length (gRF P16 S).length
    (IBF M P16 O15 O11 O6 OL S).length
    (length_PTF_le (M := M) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) (P16 := P16) hGK
      hRob hQ hS)

/-- **The socle factors** number at most `(3^d)²` (`length_socleFactorsF_le`). -/
theorem length_TsF_le (S : List (GL (Fin d) ℤ)) :
    (TsF P16 O15 O11 O6 S).length ≤ 3 ^ d * 3 ^ d :=
  length_socleFactorsF_le O15 O11 O6 _ _

/-- `SocleFactorsW.iterTimeBound` is monotone in the number of radical generators and in the
bound on the products. -/
theorem iterTimeBound_le (C11 : QuotientChiefSeriesCode O11) (C6 : QuotientCentralizerCode O6)
    {N g r r' B B' : ℕ} (hr : r ≤ r') (hB : B ≤ B') :
    SocleFactorsW.iterTimeBound C11 C6 N g r B ≤ SocleFactorsW.iterTimeBound C11 C6 N g r' B' := by
  unfold SocleFactorsW.iterTimeBound
  have h₁ := SocleFactorsW.citedPolyBound_mono C11.c (show N + B + 2 * r ≤ N + B' + 2 * r' by omega)
  have h₂ := SocleFactorsW.citedPolyBound_mono C6.c
    (show N + g + r + B + citedPolyBound C11.c (N + B + 2 * r) ≤
      N + g + r' + B' + citedPolyBound C11.c (N + B' + 2 * r') by omega)
  omega

/-- The bound of [KL90, P16(i)] on the number of radical generators. -/
abbrev rB (K : Codes M P16 O15 O11 O6 OL) (d s : ℕ) : ℕ := citedPolyBound K.CP.c (3 ^ d + s)

/-- **Stage 3 in closed form**: the socle factors within a bound in `3^d`, `|S|` and the
contract constants only (`SocleFactorsW.time_le_poly`, the radical bounded by `rB`): at most
`(3^d)²` iterations, each charged the bounds of P11(iii) and P6(i). -/
theorem time3_le (K : Codes M P16 O15 O11 O6 OL) (S : List (GL (Fin d) ℤ)) :
    time3 K S ≤ citedPolyBound K.C15.c (3 ^ d + S.length + rB K d S.length) +
      3 ^ d * 3 ^ d * SocleFactorsW.iterTimeBound K.C11 K.C6 (3 ^ d) S.length (rB K d S.length)
        (max (citedPolyBound K.C15.c (3 ^ d + S.length + rB K d S.length))
          (citedPolyBound K.C6.c (3 ^ d + S.length + rB K d S.length))) +
      5 * (3 ^ d * 3 ^ d) + 52 := by
  have hR : (gRF P16 S).length ≤ rB K d S.length := length_gRF_le K S
  have h := SocleFactorsW.time_le_poly (C15 := K.C15) (C11 := K.C11) (C6 := K.C6)
    (gG := S.map permOf3) (gR := gRF P16 S)
  rw [SocleFactorsW.permListsSize_pair, List.length_map] at h
  have e₀ : 3 ^ d + S.length + (gRF P16 S).length ≤ 3 ^ d + S.length + rB K d S.length := by
    omega
  have e₁ := SocleFactorsW.citedPolyBound_mono K.C15.c e₀
  have e₂ := SocleFactorsW.citedPolyBound_mono K.C6.c e₀
  have e₃ := iterTimeBound_le K.C11 K.C6 (N := 3 ^ d) (g := S.length) hR (max_le_max e₁ e₂)
  have e₄ := Nat.mul_le_mul_left (3 ^ d * 3 ^ d) e₃
  unfold time3
  omega

/-- Stage 3's cells are within its instruction bound (`SocleFactorsW.alloc_le_time`). -/
theorem alloc3_le_time3 (K : Codes M P16 O15 O11 O6 OL) (S : List (GL (Fin d) ℤ)) :
    alloc3 K S ≤ time3 K S := by
  have := SocleFactorsW.alloc_le_time (C15 := K.C15) (C11 := K.C11) (C6 := K.C6)
    (gG := S.map permOf3) (gR := gRF P16 S)
  unfold alloc3 time3
  omega

end Bounds

end SingleExponentialLIP.WordRAM.Lemma10W
