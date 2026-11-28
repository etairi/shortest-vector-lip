import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.WordRAM.Groups.CanonTransporter2
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5
import SingleExponentialLIP.Algorithm.PointFilterF

/-!
# Corollary 1 (filtering by point records) on the word RAM, part 1

Corollary 1 of the paper filters a compact coset `C` by records: it returns the elements of the
coset carrying the record set `X` onto `Y`, as a new representative and generators
(`pointFilterF` of `Algorithm/PointFilterF.lean`, from Lemma 10 and the canonical labeling of
tuples). The word-RAM refinement is split over `PointFilter.lean` to `PointFilter4.lean`; this
part contains:

* **the guarded point filter** at Level F (namespace `Algorithm`): `pfGuard G C` (the reference
  basis `C.src` is linearly independent, `rankF (List.ofFn C.src) = C.d`, and every generator is
  an isometry of `C.gram G`; decidable), `guardedPF PF` (runs `PF` under the guard, `none`
  otherwise), whose specification is `PF`'s since a valid coset passes the guard
  (`pfGuard_of_valid`); under the guard and `G.PosDef` the Gram matrix `C.gram G` is positive
  definite (`posDef_gram_of_pfGuard`, from `posDef_gram_of_posDef`), and isometry is tested on the
  columns (`isQIsometry_iff_form_intCols`);
* the contract `Lemma10Code` of a word-RAM code for Lemma 10, and the contract
  `PointFilterCodeV`, of the shape of `ShellCoW.PointFilterCode` but assuming in addition
  `(C.gram G).PosDef` and isometric generators (the hypotheses under which the transporter
  `JTransW` and the digit bounds of the group elements hold);
* footprint lemmas for cells holding the sentinel `2^w - 1`, `RowsW` (the rows of a matrix),
  the coordinate records (`CoordRecsF.coordRecords_eq`; `CoordRecsW`, through `RatSolveW`) and
  `RecMapW` (the records `t⁻¹ Y₀`).
-/

namespace SingleExponentialLIP.Algorithm

/-! ### The guarded point filter (Level F) -/

/-- The columns of an integer matrix, as rational vectors: `intCols M i = (M l i)_l`. -/
def intCols {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (i : Fin d) : Vec d := fun l => ((M l i : ℤ) : ℚ)

/-- **Isometry through the columns**: `gᵀ Q g = Q` entrywise, the entry `(i, j)` of `gᵀ Q g` being
the form of the columns `i` and `j` of `g`. -/
theorem isQIsometry_iff_form_intCols {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (g : GL (Fin d) ℤ) :
    IsQIsometry Q g ↔ ∀ i j, form Q (intCols g.1 i) (intCols g.1 j) = Q i j := by
  unfold IsQIsometry
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.mul_mul_apply]
  rfl

/-- `rankF` of the list of a family `B` of `d` vectors is `d` exactly when `B` is linearly
independent. -/
theorem rankF_ofFn_eq_iff {n d : ℕ} (B : Fin d → Vec n) :
    rankF (List.ofFn B) = d ↔ LinearIndependent ℚ B := by
  have e : {x | x ∈ List.ofFn B} = Set.range B := by
    ext x
    simp [List.mem_ofFn]
  rw [rankF_eq_finrank_rat, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank, e, eq_comm]

/-- The form of a symmetric (Hermitian) rational matrix is symmetric. -/
theorem form_symm_of_isHermitian {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.IsHermitian)
    (x y : Vec n) : form G x y = form G y x := by
  have hT : Matrix.transpose G = G := by
    have h := hG.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  unfold form
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- **Positive definiteness of the Gram matrix of an independent family**: for positive definite
`G` and linearly independent `C.src`, the Gram matrix `C.gram G` is positive definite. -/
theorem posDef_gram_of_posDef {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef)
    {C : CosetF n n'} (hC : LinearIndependent ℚ C.src) : (C.gram G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, CosetF.gram_apply, CosetF.gram_apply,
      form_symm_of_isHermitian hG.isHermitian]
  · rw [star_trivial, CosetF.dotProduct_gram_mulVec]
    have hne : ∑ k, x k • C.src k ≠ 0 := fun h0 =>
      hx (funext fun k => Fintype.linearIndependent_iff.1 hC x h0 k)
    have h := hG.dotProduct_mulVec_pos hne
    rwa [star_trivial] at h

/-- **The guard of the point filter**: the reference basis `C.src` is linearly independent
(`rankF` of its list is `C.d`, a rank computation) and every generator of `C` is an isometry of
the Gram matrix `C.gram G` (an equality of rational matrices). -/
def pfGuard {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : Prop :=
  rankF (List.ofFn C.src) = C.d ∧ ∀ g ∈ C.gens, IsQIsometry (C.gram G) g

/-- The guard is decidable (an equality of naturals and equalities of rational matrices). -/
instance {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') :
    Decidable (pfGuard G C) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A valid coset passes the guard. -/
theorem pfGuard_of_valid {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} (hC : C.Valid G G') : pfGuard G C :=
  ⟨(rankF_ofFn_eq_iff C.src).2 hC.linearIndependent, hC.isQIsometry⟩

/-- Under the guard and `G.PosDef`, the Gram matrix `C.gram G` is positive definite. -/
theorem posDef_gram_of_pfGuard {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef)
    {C : CosetF n n'} (h : pfGuard G C) : (C.gram G).PosDef :=
  posDef_gram_of_posDef hG ((rankF_ofFn_eq_iff C.src).1 h.1)

/-- **The guarded point filter**: `PF.run G G' C X Y` when the guard `pfGuard G C` holds (an
independent reference basis and isometric generators), and `none` otherwise. Its specification is
that of `PF`: under `PointFilter.spec`'s hypothesis `C.Valid G G'` the guard holds
(`pfGuard_of_valid`). -/
def guardedPF (PF : PointFilter) : PointFilter where
  run G G' C X Y := if pfGuard G C then PF.run G G' C X Y else none
  spec G G' C X Y hV hQ hX := by
    simp only [ite_eq_left (pfGuard_of_valid hV)]
    exact PF.spec G G' C X Y hV hQ hX

/-- The guarded point filter runs `PF` under the guard. -/
theorem guardedPF_run_of_guard (PF : PointFilter) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} (h : pfGuard G C) :
    (guardedPF PF).run G G' C X Y = PF.run G G' C X Y :=
  ite_eq_left h

/-- The guarded point filter answers `none` when the guard fails. -/
theorem guardedPF_run_of_not_guard (PF : PointFilter) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} (h : ¬ pfGuard G C) :
    (guardedPF PF).run G G' C X Y = none :=
  ite_eq_right h

end SingleExponentialLIP.Algorithm

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm TupleTransporterW

/-! ### The contract for Lemma 10 -/

/-- **Word-RAM code for Lemma 10** (`Lemma10.lemma10F M P16 O15 O11 O6 OL S`; the code of
`Lemma10W` is one, `PointFilterW.lemma10Code` in `PointFilter3.lean`), as a parameter with a
contract in the shape of the cited contracts of
`WordRAM/OracleContracts.lean`. From the dimension `d` (in `dd`), pointers to the rows of a form
`Q` (`VecListAt`, at `pq`) and to generators `S` of `G = ⟨S⟩` as matrices (`GLListAt`, at `pl`) and
with their inverses (`GLPairListAt`, at `ph`), all below the frontier `f`, for a positive definite
`Q` of which every generator is an isometry, the program writes the output of `lemma10F`: the
degree `m` (in `resM`), the generators `gens` of `J` as matrices (`GLListAt`, at `resGl`) and with
inverses (`GLPairListAt`, at `resGp`), their images `perms` (`PermListAt`, at `resP`) and the
transversal `T` with inverses (`GLPairListAt`, at `resT`), within `time w Q S` instructions;
`beta` and `half` are preserved. The output may share cells below the final frontier with the
input or with cited outputs. The form `Q` is not read by `lemma10F`; it is an input so that an
implementation may use it (for instance for entry bounds of the elements of `G`), and the time
may depend on it. -/
structure Lemma10Code (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: the dimension `d`. -/
  dd : Fin r
  /-- Input: a pointer to the rows of `Q` (`VecListAt`). -/
  pq : Fin r
  /-- Input: a pointer to the generators `S` (`GLListAt`). -/
  pl : Fin r
  /-- Input: a pointer to the generators `S` with their inverses (`GLPairListAt`). -/
  ph : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the degree `m = |Ω|`. -/
  resM : Fin r
  /-- Output: a pointer to the generators of `J` (`GLListAt`). -/
  resGl : Fin r
  /-- Output: a pointer to the generators of `J` with inverses (`GLPairListAt`). -/
  resGp : Fin r
  /-- Output: a pointer to the permutation images of the generators (`PermListAt`). -/
  resP : Fin r
  /-- Output: a pointer to the transversal with inverses (`GLPairListAt`). -/
  resT : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [dd, pq, pl, ph, beta, half, frontier, resM, resGl, resGp, resP, resT].Nodup
  /-- The instruction bound. -/
  time : ℕ → {d : ℕ} → Matrix (Fin d) (Fin d) ℚ → List (GL (Fin d) ℤ) → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 →
    x.regs frontier = f → x.regs dd = d → VecListAt w x.mem (x.regs pq) Q f →
    GLListAt w x.mem (x.regs pl) S f → GLPairListAt w x.mem (x.regs ph) S f →
    Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) → Fits w (f + time w Q S) →
    CitedRun w code x frontier [beta, half] f (time w Q S) fun y =>
      y.regs resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs resGl) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resGp) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs resP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs frontier)

/-- `Lemma10Code.exec` for the program run on the registers chosen by an injective `g`. -/
theorem Lemma10Code.exec_rename {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
    {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle}
    {O6 : QuotientCentralizerOracle} {OL : SimpleQuotientRepOracle}
    (L : Lemma10Code M P16 O15 O11 O6 OL) {r' : ℕ} {g : Fin L.r → Fin r'} (hg : g.Injective)
    {w : ℕ} (x : Data r') {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    (hw : 2 ≤ w) (hbeta : x.regs (g L.beta) = radix w) (hhalf : x.regs (g L.half) = w / 2)
    (hf : x.regs (g L.frontier) = f) (hd : x.regs (g L.dd) = d)
    (hQ : VecListAt w x.mem (x.regs (g L.pq)) Q f) (hS : GLListAt w x.mem (x.regs (g L.pl)) S f)
    (hS' : GLPairListAt w x.mem (x.regs (g L.ph)) S f) (hQpd : Q.PosDef)
    (hSQ : ∀ s ∈ S, IsQIsometry Q s) (hfit : Fits w (f + L.time w Q S)) :
    CitedRunIn g w L.code x L.frontier [L.beta, L.half] f (L.time w Q S) fun y =>
      y.regs L.resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs L.resGl) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs L.frontier) ∧
      GLPairListAt w y.mem (y.regs L.resGp) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs L.frontier) ∧
      PermListAt w y.mem (y.regs L.resP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs L.frontier) ∧
      GLPairListAt w y.mem (y.regs L.resT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs L.frontier) :=
  (L.exec (x.comap g) hw hbeta hhalf hf hd hQ hS hS' hQpd hSQ hfit).rename hg

/-! ### The strengthened contract of the point filter -/

/-- **Word-RAM code for the point filter, for valid inputs** (`ShellCoW.PointFilterCode` with two
more hypotheses): as `ShellCoW.PointFilterCode PF`, but the contract assumes in addition that the
Gram matrix `C.gram G` of the reference basis is positive definite and that every generator of
`C` is an integral isometry of it (the field `CosetF.Valid.isQIsometry`). Both hold for the
cosets on which `PointFilter.spec` says anything (`C.Valid G G'` and `(C.gram G).PosDef`). They
are needed because the codes of Corollary 1's inner step (`JTransW`) and of Lemma 10
(`Lemma10Code`) refine their Level-F functions exactly only for isometries of a positive definite
form (their size bounds come from the finiteness of `O(Q) ∩ GL_d(ℤ)`). -/
structure PointFilterCodeV (PF : PointFilter) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to `G'`. -/
  pg' : Fin r
  /-- Input: a pointer to the coset `C`. -/
  pc : Fin r
  /-- Input: a pointer to the source records `X`. -/
  px : Fin r
  /-- Input: a pointer to the target records `Y`. -/
  py : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the result (`OptRepGensAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pg', pc, px, py, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ →
    CosetF n n' → List (Record n) → List (Record n') → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 →
    x.regs frontier = f → G.PosDef → G'.PosDef → (C.gram G).PosDef →
    (∀ g ∈ C.gens, IsQIsometry (C.gram G) g) → MatAt w x.mem (x.regs pg) G f →
    MatAt w x.mem (x.regs pg') G' f → CosetAt w x.mem (x.regs pc) C f →
    ShellCoW.RecordListAt w x.mem (x.regs px) X f →
    ShellCoW.RecordListAt w x.mem (x.regs py) Y f →
    Fits w (f + time w G G' C X Y) →
    CitedRun w code x frontier [beta, half] f (time w G G' C X Y)
      fun y => ShellCoW.OptRepGensAt w y.mem (y.regs res) (PF.run G G' C X Y) (y.regs frontier)

/-- `PointFilterCodeV.exec` for the program run on the registers chosen by an injective `g`. -/
theorem PointFilterCodeV.exec_rename {PF : PointFilter} (P : PointFilterCodeV PF) {r' : ℕ}
    {g : Fin P.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {n n' f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} (hw : 2 ≤ w)
    (hbeta : x.regs (g P.beta) = radix w) (hhalf : x.regs (g P.half) = w / 2)
    (hf : x.regs (g P.frontier) = f) (hG : G.PosDef) (hG' : G'.PosDef)
    (hQ : (C.gram G).PosDef) (hgQ : ∀ g ∈ C.gens, IsQIsometry (C.gram G) g)
    (hpg : MatAt w x.mem (x.regs (g P.pg)) G f) (hpg' : MatAt w x.mem (x.regs (g P.pg')) G' f)
    (hpc : CosetAt w x.mem (x.regs (g P.pc)) C f)
    (hpx : ShellCoW.RecordListAt w x.mem (x.regs (g P.px)) X f)
    (hpy : ShellCoW.RecordListAt w x.mem (x.regs (g P.py)) Y f)
    (hfit : Fits w (f + P.time w G G' C X Y)) :
    CitedRunIn g w P.code x P.frontier [P.beta, P.half] f (P.time w G G' C X Y)
      fun y => ShellCoW.OptRepGensAt w y.mem (y.regs P.res) (PF.run G G' C X Y)
        (y.regs P.frontier) :=
  (P.exec (x.comap g) hw hbeta hhalf hf hG hG' hQ hgQ hpg hpg' hpc hpx hpy hfit).rename hg

/-- `PointFilterCodeV.exec` from the hypotheses of `PointFilter.spec`: a valid coset whose
reference basis has a positive definite Gram matrix. -/
theorem PointFilterCodeV.exec_of_valid {PF : PointFilter} (P : PointFilterCodeV PF) {w : ℕ}
    (x : Data P.r) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {C : CosetF n n'} {X : List (Record n)} {Y : List (Record n')} (hw : 2 ≤ w)
    (hbeta : x.regs P.beta = radix w) (hhalf : x.regs P.half = w / 2) (hf : x.regs P.frontier = f)
    (hG : G.PosDef) (hG' : G'.PosDef) (hC : C.Valid G G') (hQ : (C.gram G).PosDef)
    (hpg : MatAt w x.mem (x.regs P.pg) G f) (hpg' : MatAt w x.mem (x.regs P.pg') G' f)
    (hpc : CosetAt w x.mem (x.regs P.pc) C f)
    (hpx : ShellCoW.RecordListAt w x.mem (x.regs P.px) X f)
    (hpy : ShellCoW.RecordListAt w x.mem (x.regs P.py) Y f)
    (hfit : Fits w (f + P.time w G G' C X Y)) :
    CitedRun w P.code x P.frontier [P.beta, P.half] f (P.time w G G' C X Y)
      fun y => ShellCoW.OptRepGensAt w y.mem (y.regs P.res) (PF.run G G' C X Y)
        (y.regs P.frontier) :=
  P.exec x hw hbeta hhalf hf hG hG' hQ hC.isQIsometry hpg hpg' hpc hpx hpy hfit

/-! ### Footprints: cells holding the sentinel `2^w - 1` -/

section Sentinel

variable {w : ℕ} {m m' : ℕ → ℕ} {F : ℕ}

/-- **Footprint.** Every cell of a natural number below a frontier `F` that fits a word holds a
value below the sentinel `2^w - 1` (the digit count, or a digit), so changing only cells holding
at least the sentinel keeps it. -/
theorem natAt_congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p N : ℕ} (h : NatAt w m p N F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : NatAt w m' p N F := by
  obtain ⟨⟨hl, hd⟩, hb⟩ := h
  have hFw : F < 2 ^ w := hF
  have hr := radix_le_sentinel hw
  have hb' := hb
  unfold blockEnd at hb'
  refine ⟨⟨?_, fun i hi => ?_⟩, hb⟩
  · rw [hm p (by rw [hl]; omega), hl]
  · have hlt : m (p + 1 + i) < 2 ^ w - 1 := by
      rw [hd i hi]
      have := getD_digitsOf_lt_radix hw N i
      omega
    rw [hm _ hlt, hd i hi]

/-- **Footprint.** The same for a rational (its two pointers and the two numbers). -/
theorem ratAt_congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p : ℕ} {q : ℚ} (h : RatAt w m p q F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : RatAt w m' p q F := by
  obtain ⟨hp, hnum, hden⟩ := h
  have hFw : F < 2 ^ w := hF
  have l₁ := IntAt.addr_le hnum
  have l₂ := hden.lt
  refine ⟨hp, ?_, ?_⟩
  · rw [hm p (by omega)]
    exact IntAt.congr_sent hw hF hnum hm
  · rw [hm (p + 1) (by omega)]
    exact natAt_congr_sent hw hF hden hm

/-- **Footprint.** The same for a vector of rationals (its length, its pointers and its
entries). -/
theorem vecAt_congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p k : ℕ} {v : Fin k → ℚ}
    (h : VecAt w m p v F) (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : VecAt w m' p v F := by
  obtain ⟨hp, hk, hv⟩ := h
  have hFw : F < 2 ^ w := hF
  refine ⟨hp, by rw [hm p (by omega), hk], fun i => ?_⟩
  have hi := hv i
  have hlt : m (p + 1 + i) + 1 < F := hi.1
  rw [hm _ (by omega)]
  exact ratAt_congr_sent hw hF hi hm

/-- **Footprint.** The same for a list of vectors whose length `k` is below the sentinel (for the
empty list the cell of `k` is not bounded by the frontier). -/
theorem vecListAt_congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p n k : ℕ} {V : Fin n → Fin k → ℚ}
    (h : VecListAt w m p V F) (hk : k < 2 ^ w - 1) (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) :
    VecListAt w m' p V F := by
  obtain ⟨hp, hn, hk', hV⟩ := h
  have hFw : F < 2 ^ w := hF
  refine ⟨hp, by rw [hm p (by omega), hn], by rw [hm (p + 1) (by omega), hk'], fun j => ?_⟩
  have hj := hV j
  have hlt : m (p + 2 + j) + k < F := hj.1
  rw [hm _ (by omega)]
  exact vecAt_congr_sent hw hF hj hm

/-- **A write into a cell holding the sentinel keeps a record** whose color cell is another
cell, for vectors of length below the sentinel. -/
theorem recordAt_update_sent (hw : 2 ≤ w) (hF : Fits w F) {q d : ℕ} {r : Record d}
    (h : ShellCoW.RecordAt w m q r F) (hd : d < 2 ^ w - 1) {c v : ℕ} (hc : m c = 2 ^ w - 1)
    (hcq : c ≠ q) : ShellCoW.RecordAt w (Function.update m c v) q r F := by
  obtain ⟨hq, hcol, hV⟩ := h
  have hFw : F < 2 ^ w := hF
  have hm : ∀ a, m a < 2 ^ w - 1 → Function.update m c v a = m a := fun a ha =>
    Function.update_of_ne (by rintro rfl; omega) _ _
  have hp := hV.1
  refine ⟨hq, by rw [Function.update_of_ne (Ne.symm hcq)]; exact hcol, ?_⟩
  rw [hm (q + 1) (by omega)]
  exact vecListAt_congr_sent hw hF hV hd hm

end Sentinel


/-! ### The rows of a rational matrix (`MatAt` to `VecListAt`) -/

namespace RowsW

/-- The address of the matrix (`MatAt`; preserved). -/
abbrev pm : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- The result: the address of the list of rows, the initial frontier. -/
abbrev res : Fin 16 := 2
/-- Constant one. -/
abbrev one : Fin 16 := 3
/-- Constant two. -/
abbrev two : Fin 16 := 4
/-- The number of rows `k`. -/
abbrev kk : Fin 16 := 5
/-- The number of columns `l`. -/
abbrev ll : Fin 16 := 6
/-- The row counter. -/
abbrev ii : Fin 16 := 7
/-- The entry counter. -/
abbrev jj : Fin 16 := 8
/-- The address of the current row vector. -/
abbrev rv : Fin 16 := 9
/-- Scratch. -/
abbrev sz : Fin 16 := 10
/-- Scratch. -/
abbrev t : Fin 16 := 11
/-- Scratch. -/
abbrev s : Fin 16 := 12
/-- The first entry pointer cell `pm + 2` of the matrix. -/
abbrev base : Fin 16 := 13
/-- Scratch. -/
abbrev u : Fin 16 := 14

/-- Entry `j` of row `i`: the pointer to `A i j` copied into the cell `rv + 1 + j`. -/
def entBody : Code .standard 16 := ram[
  s ← ii * ll; s ← s + jj; s ← base + s; s ← *s; u ← rv + one; u ← u + jj; *u ← s;
  jj ← jj + one ]

/-- The loop over the entries of a row. -/
def entLoop : Code .standard 16 := .loop (.lt jj ll) entBody

/-- Row `i`: its pointer in the list, its length cell, then `entLoop`. -/
def rowBody : Code .standard 16 := ram[
  t ← res + two; t ← t + ii; *t ← rv; *rv ← ll; jj ← #0; ⟪entLoop⟫; rv ← rv + one;
  rv ← rv + ll; ii ← ii + one ]

/-- **The rows of a rational matrix**: the header `k, l` and `k` pointer cells of the list at the
frontier `f`, then the rows (`l + 1` cells each: the length and the entry pointers of the matrix,
shared). -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; kk ← *pm; t ← pm + one; ll ← *t; base ← pm + two;
  res ← frontier; *res ← kk; t ← res + one; *t ← ll;
  rv ← res + two; rv ← rv + kk; ii ← #0;
  while ii < kk do [ ⟪rowBody⟫ ];
  frontier ← rv ]

/-- The instruction bound for a `k × l` matrix. -/
def time (k l : ℕ) : ℕ := k * (10 * l + 12) + 20

/-- The cells allocated: the list and the rows. -/
def alloc (k l : ℕ) : ℕ := 2 + k + k * (l + 1)

/-- The registers written by the loop over the entries. -/
def entRegs : List (Fin 16) := [s, u, jj]

/-- The invariant of the loop over the entries of row `i` (at `R`), for the matrix at `P`, the
memory `M₀` at the start of the row, after `j` entries. -/
def EntInv (l R P i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 16) (j : ℕ) (y : Data 16) : Prop :=
  (∀ q : Fin 16, q ∉ entRegs → y.regs q = x₀.regs q) ∧ (∀ a < R + 1, y.mem a = M₀ a) ∧
    ∀ j' < j, y.mem (R + 1 + j') = M₀ (P + 2 + (i * l + j'))

private theorem rows_ent_step {w k l R P i : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 16} (hi : i < k)
    (hx₀ii : x₀.regs ii = i) (hx₀ll : x₀.regs ll = l) (hx₀base : x₀.regs base = P + 2)
    (hx₀rv : x₀.regs rv = R) (hx₀one : x₀.regs one = 1) (hsz : P + 2 + k * l ≤ R)
    (hfit : Fits w (R + 1 + l)) (y : Data 16) (hy : EntInv l R P i M₀ x₀ (y.regs jj) y)
    (hj : y.regs jj < l) :
    ∃ z, ExecWithin w entBody y z 8 ∧ EntInv l R P i M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyM, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hdone ⊢
  have hyii : y.regs ii = i := (hfz ii (by decide)).trans hx₀ii
  have hyll : y.regs ll = l := (hfz ll (by decide)).trans hx₀ll
  have hybase : y.regs base = P + 2 := (hfz base (by decide)).trans hx₀base
  have hyrv : y.regs rv = R := (hfz rv (by decide)).trans hx₀rv
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hs : i * l + jv < k * l := by
    have := Nat.mul_le_mul_right l (show i + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this
    omega
  have h₁ : Fits w (i * l) := hfit.of_le (by omega)
  have h₂ : Fits w (i * l + jv) := hfit.of_le (by omega)
  have h₃ : Fits w (P + 2 + (i * l + jv)) := hfit.of_le (by omega)
  have h₄ : Fits w (R + 1) := hfit.of_le (by omega)
  have h₅ : Fits w (R + 1 + jv) := hfit.of_le (by omega)
  have h₆ : Fits w (jv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (P + 2 + (i * l + jv)) = M₀ (P + 2 + (i * l + jv)) := hyM _ (by omega)
  unfold entBody
  wram_exec [hyii, hyll, hjv, hybase, hrd, hyrv, hyone]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [entRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃⟩ := hq'
    wram_simp
    exact hfz q hq
  · have a₁ : R + 1 + jv ≠ a := by omega
    wram_simp
    exact hyM a ha
  · by_cases hcur : j' = jv
    · subst hcur
      wram_simp
    · have hj'' : j' < jv := by omega
      have m₁ : R + 1 + jv ≠ R + 1 + j' := by omega
      wram_simp
      exact hdone j' hj''

/-- The loop over the entries of row `i`. -/
private theorem rows_ents_exec {w k l R P i : ℕ} {M₀ : ℕ → ℕ} (x : Data 16) (hi : i < k)
    (hii : x.regs ii = i) (hll : x.regs ll = l) (hbase : x.regs base = P + 2)
    (hrv : x.regs rv = R) (hone : x.regs one = 1) (hjj : x.regs jj = 0)
    (hsz : P + 2 + k * l ≤ R) (hfit : Fits w (R + 1 + l)) (hx : EntInv l R P i M₀ x 0 x) :
    ∃ y, ExecWithin w entLoop x y (l * 10 + 2) ∧ EntInv l R P i M₀ x l y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := jj) (limit := ll) (N := l)
    (T := 8) (body := entBody) (x := x)
    (fun j y => EntInv l R P i M₀ x j y)
    (fun y hy => (hy.1 ll (by decide)).trans hll)
    (fun y hy hj => rows_ent_step hi hii hll hbase hrv hone hsz hfit y hy hj)
    (by omega) (by rw [hjj]; exact hx)
  rw [hjj, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), hyI⟩

/-- The invariant of the loop over the rows after `e` rows, for the matrix at `P`, the list at
`f` and the rows from `B = f + 2 + k`. -/
def Inv (x : Data 16) (k l P f B : ℕ) (e : ℕ) (y : Data 16) : Prop :=
  y.regs pm = P ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs kk = k ∧
    y.regs ll = l ∧ y.regs base = P + 2 ∧
    y.regs rv = B + e * (l + 1) ∧ y.mem f = k ∧ y.mem (f + 1) = l ∧
    (∀ e' < e, y.mem (f + 2 + e') = B + e' * (l + 1)) ∧
    (∀ e' < e, y.mem (B + e' * (l + 1)) = l ∧
      ∀ j < l, y.mem (B + e' * (l + 1) + 1 + j) = x.mem (P + 2 + (e' * l + j))) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- **One row.** -/
private theorem rows_body_exec {w : ℕ} (x : Data 16) {k l P f B : ℕ} (hB : B = f + 2 + k)
    (hPf : P + 2 + k * l ≤ f) (hfit : Fits w (B + k * (l + 1))) (y : Data 16)
    (hy : Inv x k l P f B (y.regs ii) y) (hlt : y.regs ii < k) :
    ∃ z, ExecWithin w rowBody y z (10 * l + 10) ∧ Inv x k l P f B (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ii = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pm, g_res, g_one, g_two, g_kk, g_ll, g_base, g_rv, hk0, hk1, hptr, hrows,
    hmem⟩ := hy
  obtain ⟨R, hR⟩ : ∃ R, B + e * (l + 1) = R := ⟨_, rfl⟩
  rw [hR] at g_rv
  have heS : (e + 1) * (l + 1) ≤ k * (l + 1) := Nat.mul_le_mul_right _ hlt
  have hsS : (e + 1) * (l + 1) = e * (l + 1) + (l + 1) := Nat.succ_mul _ _
  have hf₁ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hf₃ : Fits w (R + 1 + l) := hfit.of_le (by omega)
  have hf₃' : Fits w (R + 1) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  have hRf : f + 2 + e < R := by
    have := Nat.zero_le (e * (l + 1))
    omega
  unfold rowBody
  wram_exec [g_res, g_two, he, g_rv, g_ll]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a, a ≠ R → a ≠ f + 2 + e → x₁.mem a = y.mem a := fun a h₁ h₂ => by
    subst hx₁; wram_simp
  have em₁R : x₁.mem R = l := by subst hx₁; wram_simp
  have em₁p : x₁.mem (f + 2 + e) = R := by
    have n : f + 2 + e ≠ R := by omega
    subst hx₁; wram_simp
  have e₁ : x₁.regs ii = e ∧ x₁.regs ll = l ∧ x₁.regs base = P + 2 ∧ x₁.regs rv = R ∧
      x₁.regs one = 1 ∧ x₁.regs jj = 0 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [he, g_ll, g_base, g_rv, g_one]
  obtain ⟨e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆⟩ := e₁
  have hsz : P + 2 + k * l ≤ R := by omega
  wram_call (rows_ents_exec x₁ hlt e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ hsz (hfit.of_le (by omega))
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) with x₂ hI₂
  obtain ⟨hfz₂, hM₂, hdone₂⟩ := hI₂
  have k₂ : ∀ q : Fin 16, q ∉ entRegs → x₂.regs q = x₁.regs q := fun q hq => hfz₂ q hq
  have x₂ii : x₂.regs ii = e := by rw [k₂ ii (by decide), e₁₁]
  have x₂rv : x₂.regs rv = R := by rw [k₂ rv (by decide), e₁₄]
  have x₂ll : x₂.regs ll = l := by rw [k₂ ll (by decide), e₁₂]
  have x₂one : x₂.regs one = 1 := by rw [k₂ one (by decide), e₁₅]
  have hx₂y : ∀ a < R, a ≠ f + 2 + e → x₂.mem a = y.mem a := fun a ha h₂ => by
    rw [hM₂ a (by omega), em₁ a (by omega) h₂]
  wram_exec [x₂ii, x₂one, x₂rv, x₂ll]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_, fun e' he' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pm (by decide)]; subst hx₁; wram_simp [g_pm]
  · wram_simp; rw [k₂ res (by decide)]; subst hx₁; wram_simp [g_res]
  · wram_simp; exact x₂one
  · wram_simp; rw [k₂ two (by decide)]; subst hx₁; wram_simp [g_two]
  · wram_simp; rw [k₂ kk (by decide)]; subst hx₁; wram_simp [g_kk]
  · wram_simp; rw [k₂ ll (by decide), e₁₂]
  · wram_simp; rw [k₂ base (by decide), e₁₃]
  · wram_simp; rw [← hR, hsS]; omega
  · wram_simp; rw [hx₂y f (by omega) (by omega), hk0]
  · wram_simp; rw [hx₂y (f + 1) (by omega) (by omega), hk1]
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · rw [hx₂y _ (by omega) (by omega), hptr e' he'']
    · subst he''
      rw [hM₂ _ (by omega), em₁p, ← hR]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · have hS' : e' * (l + 1) + (l + 1) ≤ e * (l + 1) := by
        have := Nat.mul_le_mul_right (l + 1) (show e' + 1 ≤ e by omega)
        rw [Nat.succ_mul] at this
        exact this
      obtain ⟨r₀, r₁⟩ := hrows e' he''
      refine ⟨?_, fun j hj => ?_⟩
      · wram_simp
        rw [hx₂y _ (by omega) (by omega), r₀]
      · wram_simp
        rw [hx₂y _ (by omega) (by omega), r₁ j hj]
    · subst he''
      refine ⟨?_, fun j hj => ?_⟩
      · wram_simp
        rw [hR, hM₂ R (by omega), em₁R]
      · have hidx : e' * l + j < k * l := by
          have := Nat.mul_le_mul_right l (show e' + 1 ≤ k by omega)
          rw [Nat.succ_mul] at this
          omega
        wram_simp
        rw [hR, hdone₂ j hj, em₁ _ (by omega) (by omega), hmem _ (by omega)]
  · wram_simp
    rw [hx₂y a (by omega) (by omega), hmem a ha]

/-- **The rows of a rational matrix.** For a `k × l` rational matrix `A` at `pm` (`MatAt`) below
the frontier `f`, with `f + alloc k l` fitting a word, the program writes at `f` the list of the
rows of `A` (`VecListAt`; the rows share the rationals of `A`), leaves `f` in `res` and sets the
frontier to `f + alloc k l`, within `time k l` instructions. Memory below `f` and `pm` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {k l : ℕ} {A : Matrix (Fin k) (Fin l) ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hpm : MatAt w x.mem (x.regs pm) A f)
    (hfit : Fits w (f + alloc k l)) :
    ∃ y, ExecWithin w program x y (time k l) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun i j => A i j) (y.regs frontier) ∧
      y.regs frontier = f + alloc k l ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pm = x.regs pm := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  have hpm' := hpm
  rw [hP] at hpm'
  obtain ⟨hPsz, hPk, hPl, hPent⟩ := hpm'
  have hal : alloc k l = 2 + k + k * (l + 1) := rfl
  obtain ⟨B, hB⟩ : ∃ B, B = f + 2 + k := ⟨_, rfl⟩
  have hBS : f + alloc k l = B + k * (l + 1) := by rw [hal, hB]; omega
  have hkl : k * l ≤ k * (l + 1) := Nat.mul_le_mul_left _ (by omega)
  have hPf : P + 2 + k * l ≤ f := by
    rcases Nat.eq_zero_or_pos (k * l) with h0 | h0
    · rw [h0]
      have : P + 1 < f := by omega
      omega
    · omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hfP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + k) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hPk, hPl, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv x k l P f B (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hP], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hP],
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun e' he' => absurd he' (Nat.not_lt_zero _), fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hIy, -⟩ := ExecWithin.loop_count (index := ii) (limit := kk) (N := k)
    (body := rowBody) (Inv x k l P f B) (fun y hy => hy.2.2.2.2.1)
    (rows_body_exec x hB hPf (by rw [← hBS]; exact hfit)) (by omega) hx₀I
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨y_pm, y_res, -, -, -, -, -, y_rv, yk0, yk1, yptr, yrows, ymem⟩ := hIy
  wram_exec [y_rv]
  refine ⟨by unfold time; nlinarith, by wram_simp [y_res], ⟨by wram_simp; omega, by wram_simp [yk0],
    by wram_simp [yk1], fun j => ?_⟩, by wram_simp; omega, fun a ha => by wram_simp [ymem a ha],
    by wram_simp [y_pm, hP]⟩
  wram_simp
  rw [yptr j j.2]
  obtain ⟨r₀, r₁⟩ := yrows j j.2
  have hjS : (j : ℕ) * (l + 1) + (l + 1) ≤ k * (l + 1) := by
    have := Nat.mul_le_mul_right (l + 1) (show (j : ℕ) + 1 ≤ k from j.2)
    rw [Nat.succ_mul] at this
    exact this
  refine ⟨by omega, r₀, fun i => ?_⟩
  rw [r₁ i i.2]
  have hidx : (j : ℕ) * l + i < k * l := by
    have := Nat.mul_le_mul_right l (show (j : ℕ) + 1 ≤ k from j.2)
    rw [Nat.succ_mul] at this
    have := i.2
    omega
  exact ((hPent j i).mono_mem ymem).mono (by omega)

/-- **The rows of a rational matrix, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k l : ℕ} {A : Matrix (Fin k) (Fin l) ℚ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpm : MatAt w x.mem (x.regs (g pm)) A f) (hfit : Fits w (f + alloc k l)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k l) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (fun i j => A i j) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc k l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pm) = x.regs (g pm) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpm hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end RowsW


/-! ### Filling cells with the sentinel -/

namespace SentW

/-- The current cell. -/
abbrev fl : Fin 4 := 0
/-- The end of the cells to fill (preserved). -/
abbrev lim : Fin 4 := 1
/-- The sentinel `2^w - 1` (preserved). -/
abbrev vv : Fin 4 := 2
/-- Constant one (preserved). -/
abbrev one : Fin 4 := 3

/-- Fill the current cell. -/
def body : Code .standard 4 := ram[ *fl ← vv; fl ← fl + one ]

/-- **Fill `[fl, lim)` with the value of `vv`.** -/
def program : Code .standard 4 := .loop (.lt fl lim) body

/-- **Filling cells.** From `fl = A ≤ lim = B` with `B` fitting a word, the program writes the value
`v` of `vv` into the cells `[A, B)`, within `4 (B - A) + 2` instructions; the other cells and the
registers other than `fl` (which ends at `B`) are unchanged. -/
theorem exec {w : ℕ} (x : Data 4) {A B v : ℕ} (hA : x.regs fl = A) (hB : x.regs lim = B)
    (hAB : A ≤ B) (hv : x.regs vv = v) (hone : x.regs one = 1) (hfit : Fits w B) :
    ∃ y, ExecWithin w program x y ((B - A) * 4 + 2) ∧ (∀ c, A ≤ c → c < B → y.mem c = v) ∧
      (∀ c, (c < A ∨ B ≤ c) → y.mem c = x.mem c) ∧ y.regs fl = B ∧ y.regs lim = B ∧
      y.regs vv = v ∧ y.regs one = 1 := by
  obtain ⟨y, hy, ⟨-, g₁, g₂, g₃, gfill, gmem, gregs⟩, hfl⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := body) (N := B) (T := 2)
    (fun c y => A ≤ c ∧ y.regs vv = v ∧ y.regs lim = B ∧ y.regs one = 1 ∧
      (∀ e, A ≤ e → e < c → y.mem e = v) ∧ (∀ e, (e < A ∨ c ≤ e) → y.mem e = x.mem e) ∧
      ∀ r, r ≠ fl → y.regs r = x.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold body
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hA]; exact hAB)
    (by
      rw [hA]
      exact ⟨le_rfl, hv, hB, hone, fun e he₁ he₂ => absurd he₂ (by omega), fun e _ => rfl,
        fun r _ => rfl⟩)
  rw [hA] at hy
  exact ⟨y, hy.mono (by omega), gfill, gmem, hfl, g₂, g₁, g₃⟩

/-- **Filling cells, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 4 → Fin r) (hg : g.Injective) (x : Data r) {A B v : ℕ}
    (hA : x.regs (g fl) = A) (hB : x.regs (g lim) = B) (hAB : A ≤ B) (hv : x.regs (g vv) = v)
    (hone : x.regs (g one) = 1) (hfit : Fits w B) :
    ∃ y, ExecWithin w (program.rename g) x y ((B - A) * 4 + 2) ∧
      (∀ c, A ≤ c → c < B → y.mem c = v) ∧ (∀ c, (c < A ∨ B ≤ c) → y.mem c = x.mem c) ∧
      y.regs (g fl) = B ∧ y.regs (g lim) = B ∧ y.regs (g vv) = v ∧ y.regs (g one) = 1 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (w := w) (x.comap g) hA hB hAB hv hone hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SentW

/-- The facts used to compute the sentinel `2^w - 1` without overflow: `1 <<< (w - 1)`, minus one,
doubled, plus one. -/
theorem sentinel_facts {w : ℕ} (hw : 2 ≤ w) :
    (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) ∧ Fits w (w - 1) ∧ Fits w (2 ^ (w - 1)) ∧
      Fits w (2 ^ (w - 1) - 1) ∧ Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) ∧
      2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 ∧ Fits w (2 ^ w - 1) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  refine ⟨Nat.one_shiftLeft _, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  · show 2 ^ (w - 1) < 2 ^ w; omega
  · show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  · show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  · show 2 ^ w - 1 < 2 ^ w; omega

/-! ### Coordinates of records at Level F -/

namespace CoordRecsF

open PointFilterF

/-- The coordinates of `x` in the family `B` (`coordsIn`), or `0` outside the span. -/
def coordsOf {d m : ℕ} (B : Fin d → Vec m) (x : Vec m) : Fin d → ℚ := (coordsIn B x).getD 0

/-- The coordinate record of `r` in `B` (colors kept). -/
def coordRec {d m : ℕ} (B : Fin d → Vec m) (r : Record m) : Record d :=
  (r.1, r.2.map (coordsOf B))

/-- `coordsOf` is the value of `coordsIn` when it succeeds. -/
theorem coordsIn_eq_some_coordsOf {d m : ℕ} {B : Fin d → Vec m} {x : Vec m}
    (h : (coordsIn B x).isSome) : coordsIn B x = some (coordsOf B x) := by
  unfold coordsOf
  rcases hc : coordsIn B x with _ | c
  · rw [hc] at h; cases h
  · rfl

/-- Coordinates of a tuple: all of them, or `none`. -/
theorem mapM_coordsIn_eq {d m : ℕ} (B : Fin d → Vec m) :
    ∀ l : List (Vec m), l.mapM (coordsIn B) =
      if ∀ x ∈ l, (coordsIn B x).isSome then some (l.map (coordsOf B)) else none
  | [] => by simp
  | x :: l => by
    rw [List.mapM_cons, mapM_coordsIn_eq B l]
    by_cases hx : (coordsIn B x).isSome
    · rw [coordsIn_eq_some_coordsOf hx]
      by_cases hl : ∀ y ∈ l, (coordsIn B y).isSome
      · have hall : ∀ y ∈ x :: l, (coordsIn B y).isSome := by
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact hl y hy
        rw [ite_eq_left hl, ite_eq_left hall]
        rfl
      · have hall : ¬ ∀ y ∈ x :: l, (coordsIn B y).isSome := fun h =>
          hl fun y hy => h y (List.mem_cons_of_mem x hy)
        rw [ite_eq_right hl, ite_eq_right hall]
        rfl
    · have hn : coordsIn B x = none := Option.not_isSome_iff_eq_none.1 hx
      have hall : ¬ ∀ y ∈ x :: l, (coordsIn B y).isSome := fun h =>
        hx (h x List.mem_cons_self)
      rw [hn, ite_eq_right hall]
      rfl

/-- **`coordRecords` as all coordinates, or `none`.** -/
theorem coordRecords_eq {d m : ℕ} (B : Fin d → Vec m) :
    ∀ X : List (Record m), coordRecords B X =
      if ∀ r ∈ X, ∀ x ∈ r.2, (coordsIn B x).isSome then some (X.map (coordRec B)) else none
  | [] => by simp [coordRecords]
  | r :: rs => by
    simp only [coordRecords]
    rw [mapM_coordsIn_eq B r.2, coordRecords_eq B rs]
    by_cases hr : ∀ x ∈ r.2, (coordsIn B x).isSome
    · by_cases hrs : ∀ r' ∈ rs, ∀ x ∈ r'.2, (coordsIn B x).isSome
      · have hall : ∀ r' ∈ r :: rs, ∀ x ∈ r'.2, (coordsIn B x).isSome := by
          intro r' hr'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact hr
          · exact hrs r' hr'
        rw [ite_eq_left hr, ite_eq_left hrs, ite_eq_left hall]
        rfl
      · have hall : ¬ ∀ r' ∈ r :: rs, ∀ x ∈ r'.2, (coordsIn B x).isSome := fun h =>
          hrs fun r' hr' => h r' (List.mem_cons_of_mem r hr')
        rw [ite_eq_left hr, ite_eq_right hrs, ite_eq_right hall]
        rfl
    · have hall : ¬ ∀ r' ∈ r :: rs, ∀ x ∈ r'.2, (coordsIn B x).isSome := fun h =>
        hr (h r List.mem_cons_self)
      rw [ite_eq_right hr, ite_eq_right hall]
      rfl

/-- The solution read by `RatSolveW` is the coordinate vector `coordsOf`. -/
theorem coordsOf_eq_of_solution {d m : ℕ} {B : Fin d → Vec m} {x : Vec m} {s : List ℚ}
    (h : (Cslib.LinearAlgebra.ratSolve (coordSys B x)).solution = some s) :
    coordsOf B x = fun k : Fin d => s.getD k 0 := by
  unfold coordsOf
  rw [coordsIn_eq_map_solution, h]
  rfl

/-- `coordsIn` succeeds exactly when its linear system is solvable. -/
theorem isSome_coordsIn_iff {d m : ℕ} (B : Fin d → Vec m) (x : Vec m) :
    (coordsIn B x).isSome ↔ (Cslib.LinearAlgebra.ratSolve (coordSys B x)).solution.isSome := by
  rw [coordsIn_eq_map_solution, Option.isSome_map]

end CoordRecsF


/-! ### Coordinates of records on the word RAM: `coordRecords` -/

namespace CoordRecsW

open CoordRecsF PointFilterF Cslib.LinearAlgebra

/-- Bank register `RatSolveW.pa`. -/
abbrev sPa : Fin 150 := 111
/-- Bank register `RatSolveW.pb`. -/
abbrev sPb : Fin 150 := 112
/-- Bank register `RatSolveW.beta`. -/
abbrev sBeta : Fin 150 := 113
/-- Bank register `RatSolveW.half`. -/
abbrev sHalf : Fin 150 := 114
/-- Bank register `RatSolveW.frontier`. -/
abbrev sFrontier : Fin 150 := 115
/-- Bank register `RatSolveW.res`. -/
abbrev sRes : Fin 150 := 116
/-- Bank register `RatSolveW.flag`. -/
abbrev sFlag : Fin 150 := 117
/-- Bank register `ColTableW.pv`. -/
abbrev cPv : Fin 150 := 0
/-- Bank register `ColTableW.frontier`. -/
abbrev cFrontier : Fin 150 := 1
/-- Bank register `ColTableW.res`. -/
abbrev cRes : Fin 150 := 2
/-- Bank register `SentW.fl`. -/
abbrev eFl : Fin 150 := 0
/-- Bank register `SentW.lim`. -/
abbrev eLim : Fin 150 := 1
/-- Bank register `SentW.vv`. -/
abbrev eVv : Fin 150 := 2
/-- Bank register `SentW.one`. -/
abbrev eOne : Fin 150 := 3
/-- The address of the family `B` (`VecListAt`; preserved). -/
abbrev pb : Fin 150 := 124
/-- The address of the records `X` (`RecordListAt`; preserved). -/
abbrev px : Fin 150 := 125
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 150 := 126
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 150 := 127
/-- The frontier. -/
abbrev frontier : Fin 150 := 128
/-- The result: the address of the coordinate records (`RecordListAt`). -/
abbrev res : Fin 150 := 129
/-- The flag: `1` iff all coordinates exist. -/
abbrev ok : Fin 150 := 130
/-- The address of the column table of `B`. -/
abbrev pt : Fin 150 := 131
/-- The number of records. -/
abbrev nn : Fin 150 := 132
/-- The number `d` of vectors of `B`. -/
abbrev dd : Fin 150 := 133
/-- The record counter. -/
abbrev ii : Fin 150 := 134
/-- The vector counter. -/
abbrev jj : Fin 150 := 135
/-- The length of the current tuple. -/
abbrev kk : Fin 150 := 136
/-- The address of the current input tuple (`VecListAt`). -/
abbrev vp : Fin 150 := 137
/-- The address of the current output record block. -/
abbrev rb : Fin 150 := 138
/-- Constant one. -/
abbrev one : Fin 150 := 139
/-- Constant two. -/
abbrev two : Fin 150 := 140
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 150 := 141
/-- Scratch. -/
abbrev t : Fin 150 := 142
/-- Scratch. -/
abbrev a : Fin 150 := 143
/-- The flag of the last solve. -/
abbrev fg : Fin 150 := 144

/-- The bank of `RatSolveW`. -/
abbrev sbank : Fin 124 → Fin 150 := natBank (by norm_num)
/-- The bank of `ColTableW`. -/
abbrev cbank : Fin 16 → Fin 150 := natBank (by norm_num)
/-- The bank of `SentW`. -/
abbrev ebank : Fin 4 → Fin 150 := natBank (by norm_num)

/-- The sentinel, the column table of `B`, and the list of records (its pointer cells filled with
the sentinel). -/
def setup : Code .standard 150 := ram[
  one ← #1; two ← #2; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one; dd ← *pb;
  cPv ← pb; cFrontier ← frontier; ⟪ColTableW.program.rename cbank⟫; pt ← cRes;
  frontier ← cFrontier;
  nn ← *px; res ← frontier; *res ← nn; t ← res + one; a ← t + nn; frontier ← a;
  eFl ← t; eLim ← a; eVv ← vv; eOne ← one; ⟪SentW.program.rename ebank⟫;
  ok ← #1; ii ← #0 ]

/-- Vector `j` of the current tuple: its coordinates (`RatSolveW` on the column table), the flag
multiplied into `ok`, and the pointer stored in the cell `rb + 4 + j`. -/
def vecBody : Code .standard 150 := ram[
  t ← vp + two; t ← t + jj; t ← *t;
  sPa ← pt; sPb ← t; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪RatSolveW.program.rename sbank⟫;
  frontier ← sFrontier; fg ← sFlag; ok ← ok * fg; a ← sRes;
  t ← rb + two; t ← t + two; t ← t + jj; *t ← a; jj ← jj + one ]

/-- The vectors of the current tuple. -/
def vecLoop : Code .standard 150 := .loop (.lt jj kk) vecBody

/-- Record `i`: the block `[c, →V]` with `V = [k, d, sentinels]` at the frontier, the vectors,
and the pointer to the block in the list. -/
def recBody : Code .standard 150 := ram[
  t ← px + one; t ← t + ii; t ← *t; a ← *t; t ← t + one; vp ← *t; kk ← *vp;
  rb ← frontier; *rb ← a; t ← rb + one; a ← rb + two; *t ← a;
  *a ← kk; t ← a + one; *t ← dd; t ← t + one; a ← t + kk; frontier ← a;
  eFl ← t; eLim ← a; eVv ← vv; eOne ← one; ⟪SentW.program.rename ebank⟫;
  jj ← #0; ⟪vecLoop⟫;
  t ← res + one; t ← t + ii; *t ← rb; ii ← ii + one ]

/-- All records. -/
def recLoop : Code .standard 150 := .loop (.lt ii nn) recBody

/-- **The coordinate records** `coordRecords B X`. -/
def program : Code .standard 150 := ram[ ⟪setup⟫; ⟪recLoop⟫ ]

/-- The instruction bound of one solve. -/
def solveTime (n d b : ℕ) : ℕ := RatSolveW.time n d b (relK n d b)

/-- The cells allocated by one solve. -/
def solveAlloc (n d b : ℕ) : ℕ := RatSolveW.alloc n d b (relK n d b)

/-- The instruction bound of one vector. -/
def vecTime (n d b : ℕ) : ℕ := solveTime n d b + 17

/-- The instruction bound of one record of at most `K` vectors. -/
def recTime (n d b K : ℕ) : ℕ := K * (vecTime n d b + 6) + 31

/-- The cells allocated by one record of at most `K` vectors. -/
def recAlloc (n d b K : ℕ) : ℕ := 4 + K + K * solveAlloc n d b

/-- **The instruction bound**, for `d` vectors of length `n` in `B`, `N` records of at most `K`
vectors, and numerators and denominators at most `2^b`. -/
def time (n d b N K : ℕ) : ℕ := ColTableW.time n d + N * (recTime n d b K + 6) + 30

/-- **The cells allocated.** -/
def alloc (n d b N K : ℕ) : ℕ := ColTableW.alloc n d + 1 + N + N * recAlloc n d b K

/-- The records `[0, i)` have all their coordinates. -/
def RecsOK {n d : ℕ} (B : Fin d → Vec n) (X : List (Record n)) (i : ℕ) : Prop :=
  ∀ (i' : ℕ) (hi' : i' < X.length), i' < i → ∀ v ∈ X[i'].2, (coordsIn B v).isSome

/-- The vectors `[0, j)` of the record `r` have coordinates. -/
def VecsOK {n d : ℕ} (B : Fin d → Vec n) (r : Record n) (j : ℕ) : Prop :=
  ∀ (j' : ℕ) (hj' : j' < r.2.length), j' < j → (coordsIn B r.2[j']).isSome

/-- The invariant of the loop over the records after `i` records, for the list at `L`, the column
table at `T` and `A` cells per record. -/
def RInv (w : ℕ) (x : Data 150) {n d : ℕ} (B : Fin d → Vec n) (X : List (Record n))
    (f L T A : ℕ) (i : ℕ) (y : Data 150) : Prop :=
  y.regs pb = x.regs pb ∧ y.regs px = x.regs px ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs res = L ∧ y.regs pt = T ∧ y.regs nn = X.length ∧ y.regs dd = d ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs vv = 2 ^ w - 1 ∧ f ≤ L ∧
    L + 1 + X.length ≤ y.regs frontier ∧ y.regs frontier ≤ L + 1 + X.length + i * A ∧
    (∀ c < f, y.mem c = x.mem c) ∧ RatTableAt w y.mem T (cosetColTable B) L ∧
    y.mem L = X.length ∧ (∀ i', i ≤ i' → i' < X.length → y.mem (L + 1 + i') = 2 ^ w - 1) ∧
    (∀ i' < i, L + 1 + X.length ≤ y.mem (L + 1 + i') ∧ y.mem (L + 1 + i') + 1 < y.regs frontier) ∧
    y.regs ok ≤ 1 ∧ (y.regs ok = 1 ↔ RecsOK B X i) ∧
    (y.regs ok = 1 → ∀ (i' : ℕ) (hi' : i' < X.length), i' < i →
      ShellCoW.RecordAt w y.mem (y.mem (L + 1 + i')) (coordRec B X[i']) (y.regs frontier))

/-- The invariant of the loop over the vectors of record `i` (block at `R`, input tuple at `VP`)
after `j` vectors, with `SA` cells per solve. -/
def VInv (w : ℕ) (x : Data 150) {n d : ℕ} (B : Fin d → Vec n) (X : List (Record n))
    (f L T SA : ℕ) (i : ℕ) (hi : i < X.length) (R VP : ℕ) (j : ℕ) (y : Data 150) : Prop :=
  y.regs pb = x.regs pb ∧ y.regs px = x.regs px ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs res = L ∧ y.regs pt = T ∧ y.regs nn = X.length ∧ y.regs dd = d ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs ii = i ∧ y.regs kk = X[i].2.length ∧
    y.regs vp = VP ∧ y.regs rb = R ∧ f ≤ L ∧
    L + 1 + X.length ≤ R ∧ R + 4 + X[i].2.length ≤ y.regs frontier ∧
    y.regs frontier ≤ R + 4 + X[i].2.length + j * SA ∧
    (∀ c < f, y.mem c = x.mem c) ∧ RatTableAt w y.mem T (cosetColTable B) L ∧
    y.mem L = X.length ∧ (∀ i', i ≤ i' → i' < X.length → y.mem (L + 1 + i') = 2 ^ w - 1) ∧
    (∀ i' < i, L + 1 + X.length ≤ y.mem (L + 1 + i') ∧ y.mem (L + 1 + i') + 1 < R) ∧
    y.mem R = X[i].1 ∧ y.mem (R + 1) = R + 2 ∧ y.mem (R + 2) = X[i].2.length ∧
    y.mem (R + 3) = d ∧
    (∀ j', j ≤ j' → j' < X[i].2.length → y.mem (R + 4 + j') = 2 ^ w - 1) ∧
    y.regs ok ≤ 1 ∧ (y.regs ok = 1 ↔ RecsOK B X i ∧ VecsOK B X[i] j) ∧
    (y.regs ok = 1 → (∀ (i' : ℕ) (hi' : i' < X.length), i' < i →
      ShellCoW.RecordAt w y.mem (y.mem (L + 1 + i')) (coordRec B X[i']) (y.regs frontier)) ∧
      ∀ (j' : ℕ) (hj' : j' < X[i].2.length), j' < j →
        VecAt w y.mem (y.mem (R + 4 + j')) (coordsOf B X[i].2[j']) (y.regs frontier))


set_option maxHeartbeats 4000000 in
/-- **One vector.** -/
theorem vec_step {w : ℕ} (hw : 2 ≤ w) {x : Data 150} {n d : ℕ} {B : Fin d → Vec n}
    {X : List (Record n)} {f L T b i R VP : ℕ} (hi : i < X.length)
    (hB : VecListAt w x.mem (x.regs pb) B f) (hVP : VecListAt w x.mem VP X[i].2.get f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hXb : ∀ v ∈ X[i].2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hfit : Fits w (R + 4 + X[i].2.length + X[i].2.length * solveAlloc n d b))
    (y : Data 150) (hy : VInv w x B X f L T (solveAlloc n d b) i hi R VP (y.regs jj) y)
    (hlt : y.regs jj < X[i].2.length) :
    ∃ z, ExecWithin w vecBody y z (vecTime n d b) ∧
      VInv w x B X f L T (solveAlloc n d b) i hi R VP (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pb, g_px, g_beta, g_half, g_res, g_pt, g_nn, g_dd, g_one, g_two, g_vv, g_ii, g_kk,
    g_vp, g_rb, hfL, hLR, hRF, hFR, hmem, hT, hL0, hLs, hLdone, hR0, hR1, hR2, hR3, hRs, hok1,
    hokiff, hval⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hRF hFR hval
  have hSA : (j + 1) * solveAlloc n d b ≤ X[i].2.length * solveAlloc n d b :=
    Nat.mul_le_mul_right _ hlt
  have hSA' : j * solveAlloc n d b + solveAlloc n d b = (j + 1) * solveAlloc n d b := by ring
  obtain ⟨hVPf, hVPn, hVPk, hVPv⟩ := hVP
  have hv := hVPv ⟨j, hlt⟩
  have hvb := hv.1
  have hfF : f ≤ F := by omega
  have hdF : d < 2 ^ w - 1 := by
    have h₁ := hB.1
    have h₂ : F < 2 ^ w := hfit.of_le (by omega)
    omega
  have f₁ : Fits w (VP + 2) := hfit.of_le (by omega)
  have f₂ : Fits w (VP + 2 + j) := hfit.of_le (by omega)
  have hyv : y.mem (VP + 2 + j) = x.mem (VP + 2 + j) := hmem _ (by omega)
  have hTF : RatTableAt w y.mem T (cosetColTable B) F := hT.mono (by omega)
  have hvF : VecAt w y.mem (x.mem (VP + 2 + j)) X[i].2[j] F :=
    (hv.mono_mem hmem).mono hfF
  have hFS : Fits w (F + solveAlloc n d b) := hfit.of_le (by omega)
  unfold vecBody
  wram_exec [g_vp, g_two, hj, hyv, g_pt, g_beta, g_half, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ sPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ sPb := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ sBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ sHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ sFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  wram_call (ratSolveW_coords_exec hw (y₁.comap sbank)
      (B := B) (y := X[i].2[j]) (b := b) (f := F)
      (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [g_beta])
      (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [g_half])
      (by show y₁.regs sFrontier = F; subst hy₁; wram_simp [hF])
      (by show RatTableAt w y₁.mem (y₁.regs sPa) _ F
          rw [em₁]; subst hy₁; wram_simp [g_pt]; exact hTF)
      (by show VecAt w y₁.mem (y₁.regs sPb) _ F
          rw [em₁]; subst hy₁; wram_simp; exact hvF)
      hBb (hXb _ (List.getElem_mem hlt)) hFS)
    renamed (natBank_injective _) with y₂ ⟨⟨hflag₂, hsol₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs sFrontier = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + solveAlloc n d b := by rw [← hF₂]; exact hhi₂
  obtain ⟨Fl, hFl⟩ : ∃ v, y₂.regs sFlag = v := ⟨_, rfl⟩
  have hFle : Fl = if (ratSolve (coordSys B X[i].2[j])).solution.isSome then 1 else 0 := by
    rw [← hFl]; exact hflag₂
  have hFl1 : Fl ≤ 1 := by rw [hFle]; split_ifs <;> omega
  obtain ⟨Rs, hRs'⟩ : ∃ v, y₂.regs sRes = v := ⟨_, rfl⟩
  have k₂ : ∀ r : Fin 150, 124 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have kk₂ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → y₂.regs r = y.regs r :=
    fun r hr h₁ => by rw [k₂ r hr, g₁ r hr h₁]
  obtain ⟨Ok, hOk⟩ : ∃ v, y.regs ok = v := ⟨_, rfl⟩
  have y₂ok : y₂.regs ok = Ok := by rw [kk₂ ok (by decide) (by decide), hOk]
  have y₂rb : y₂.regs rb = R := by rw [kk₂ rb (by decide) (by decide), g_rb]
  have y₂two : y₂.regs two = 2 := by rw [kk₂ two (by decide) (by decide), g_two]
  have y₂jj : y₂.regs jj = j := by rw [kk₂ jj (by decide) (by decide), hj]
  have y₂one : y₂.regs one = 1 := by rw [kk₂ one (by decide) (by decide), g_one]
  have hOk1 : Ok ≤ 1 := by rw [← hOk]; exact hok1
  have hfOF : Fits w (Ok * Fl) :=
    (fits_one (by omega)).of_le ((Nat.mul_le_mul hOk1 hFl1).trans (by norm_num))
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have fR2 : Fits w (R + 2) := hfit.of_le (by omega)
  have fR4 : Fits w (R + 2 + 2) := hfit.of_le (by omega)
  have fR4j : Fits w (R + 2 + 2 + j) := hfit.of_le (by omega)
  have fj1 : Fits w (j + 1) := hfit.of_le (by omega)
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have hsentc : y₂.mem (R + 4 + j) = 2 ^ w - 1 := by
    rw [m₂ _ (by omega)]; exact hRs j le_rfl hlt
  have hc4 : R + 2 + 2 + j = R + 4 + j := by omega
  have keepV : ∀ {p k : ℕ} {v : Fin k → ℚ}, VecAt w y₂.mem p v F₂ →
      VecAt w (Function.update y₂.mem (R + 4 + j) Rs) p v F₂ := fun h =>
    vecAt_congr_sent hw fF₂ h fun a ha => by
      rw [Function.update_of_ne (fun e => by subst e; omega)]
  wram_exec [hF₂, hFl, y₂ok, hRs', y₂rb, y₂two, y₂jj, y₂one, hc4]
  have hregs : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ frontier → r ≠ fg → r ≠ ok → r ≠ a →
      r ≠ jj → y₂.regs r = y.regs r := fun r hr h₁ _ _ _ _ _ => kk₂ r hr h₁
  refine ⟨by unfold vecTime solveTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hfL, hLR, ?_, ?_, fun c hc => ?_, ?_, ?_, fun i' hi₁ hi₂ => ?_, fun i' hi' => ?_, ?_, ?_,
    ?_, ?_, fun j' hj₁ hj₂ => ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [hregs pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pb]
  · wram_simp; rw [hregs px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_px]
  · wram_simp; rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  · wram_simp; rw [hregs half (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  · wram_simp; rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_res]
  · wram_simp; rw [hregs pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pt]
  · wram_simp; rw [hregs nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_nn]
  · wram_simp; rw [hregs dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_dd]
  · wram_simp; exact y₂one
  · wram_simp; exact y₂two
  · wram_simp; rw [hregs vv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_vv]
  · wram_simp; rw [hregs ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_ii]
  · wram_simp; rw [hregs kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_kk]
  · wram_simp; rw [hregs vp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_vp]
  · wram_simp; exact y₂rb
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    refine (hT.mono_mem fun c hc => ?_)
    rw [Function.update_of_ne (by omega), m₂ c (by omega)]
  · wram_simp
    rw [m₂ L (by omega)]
    exact hL0
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hLs i' hi₁ hi₂
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hLdone i' hi'
  · wram_simp
    rw [m₂ R (by omega)]
    exact hR0
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hR1
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hR2
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hR3
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hRs j' (by omega) hj₂
  · wram_simp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hOk1 with h0 | h1
    · rw [h0]; omega
    · rw [h1, Nat.one_mul]; exact hFl1
  · wram_simp
    rw [hOk] at hokiff
    constructor
    · intro h1
      have hO : Ok = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hOk1 with h0 | h1'
        · rw [h0, Nat.zero_mul] at h1; exact absurd h1 (by norm_num)
        · exact h1'
      have hF1 : Fl = 1 := by rw [hO, Nat.one_mul] at h1; exact h1
      obtain ⟨hr, hvs⟩ := hokiff.1 hO
      refine ⟨hr, fun j' hj₁ hj₂ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj₂ with hj₃ | rfl
      · exact hvs j' hj₁ hj₃
      · rw [isSome_coordsIn_iff]
        rw [hFle] at hF1
        by_contra hc
        rw [ite_eq_right hc] at hF1
        exact absurd hF1 (by norm_num)
    · rintro ⟨hr, hvs⟩
      have hO : Ok = 1 := hokiff.2 ⟨hr, fun j' hj₁ hj₂ => hvs j' hj₁ (by omega)⟩
      have hs : (ratSolve (coordSys B X[i].2[j])).solution.isSome := by
        rw [← isSome_coordsIn_iff]; exact hvs j hlt (by omega)
      rw [hO, hFle, ite_eq_left hs]
  · wram_simp
    intro h1
    have hO : Ok = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hOk1 with h0 | h1'
      · rw [h0, Nat.zero_mul] at h1; exact absurd h1 (by norm_num)
      · exact h1'
    have hF1 : Fl = 1 := by rw [hO, Nat.one_mul] at h1; exact h1
    obtain ⟨hrecs, hvecs⟩ := hval (by rw [hOk]; exact hO)
    refine ⟨fun i' hi₁ hi₂ => ?_, fun j' hj₁ hj₂ => ?_⟩
    · obtain ⟨hq₁, hq₂⟩ := hLdone i' hi₂
      have hrec := hrecs i' hi₁ hi₂
      rw [m₂ (L + 1 + i') (by omega)]
      refine recordAt_update_sent hw fF₂ ?_ hdF hsentc (by omega)
      exact (hrec.mono_mem m₂).mono hlo₂'
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj₂ with hj₃ | rfl
      · have hne : R + 4 + j' ≠ R + 4 + j := by omega
        simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
        rw [m₂ (R + 4 + j') (by omega)]
        exact keepV ((hvecs j' hj₁ hj₃).mono_mem m₂ |>.mono hlo₂')
      · simp only [Data.write_mem_self]
        have hs : (ratSolve (coordSys B X[i].2[j'])).solution.isSome := by
          rw [hFle] at hF1
          by_contra hc
          rw [ite_eq_right hc] at hF1
          exact absurd hF1 (by norm_num)
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨-, hV⟩ := hsol₂ s hs'
        rw [coordsOf_eq_of_solution hs']
        have hV' : VecAt w y₂.mem Rs (fun k : Fin d => s.getD k 0) F₂ := by
          rw [← hRs', ← hF₂]; exact hV
        exact keepV hV'


/-- A record block `[c, R + 2, k, d, →v₀, …]` holds the coordinate record. -/
theorem recordAt_coordRec {w : ℕ} {m : ℕ → ℕ} {R F n d : ℕ} {B : Fin d → Vec n}
    {r : Record n} (hRF : R + 4 + r.2.length ≤ F) (h0 : m R = r.1) (h1 : m (R + 1) = R + 2)
    (h2 : m (R + 2) = r.2.length) (h3 : m (R + 3) = d)
    (hv : ∀ (j : ℕ) (hj : j < r.2.length), VecAt w m (m (R + 4 + j)) (coordsOf B r.2[j]) F) :
    ShellCoW.RecordAt w m R (coordRec B r) F := by
  refine ⟨by omega, h0, ?_⟩
  rw [h1]
  refine ⟨by simp only [coordRec, List.length_map]; omega, by simp only [coordRec, List.length_map, h2],
    by rw [show R + 2 + 1 = R + 3 by omega, h3], fun j => ?_⟩
  have hj : (j : ℕ) < r.2.length := by
    have := j.2
    simp only [coordRec, List.length_map] at this
    exact this
  rw [show R + 2 + 2 + (j : ℕ) = R + 4 + j by omega]
  have e : (coordRec B r).2.get j = coordsOf B r.2[(j : ℕ)] := by
    rw [List.get_eq_getElem]
    exact List.getElem_map _
  rw [e]
  exact hv j hj

/-- The records `[0, i]` have their coordinates once record `i` has all of its. -/
theorem recsOK_succ_iff {n d : ℕ} {B : Fin d → Vec n} {X : List (Record n)} {i : ℕ}
    (hi : i < X.length) : RecsOK B X i ∧ VecsOK B X[i] X[i].2.length ↔ RecsOK B X (i + 1) := by
  constructor
  · rintro ⟨hr, hv⟩ i' hi' hlt v hv'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | rfl
    · exact hr i' hi' hlt' v hv'
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'
      exact hv j hj hj
  · intro h
    exact ⟨fun i' hi' hlt v hv => h i' hi' (by omega) v hv,
      fun j hj _ => h i hi (by omega) _ (List.getElem_mem hj)⟩

/-- All records have their coordinates. -/
theorem recsOK_length_iff {n d : ℕ} {B : Fin d → Vec n} {X : List (Record n)} :
    RecsOK B X X.length ↔ ∀ r ∈ X, ∀ v ∈ r.2, (coordsIn B v).isSome := by
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact h i hi hi
  · intro h i hi _ v hv
    exact h _ (List.getElem_mem hi) v hv

/-- **The vectors of a record.** -/
theorem vecs_exec {w : ℕ} (hw : 2 ≤ w) {x : Data 150} {n d : ℕ} {B : Fin d → Vec n}
    {X : List (Record n)} {f L T b i R VP : ℕ} (hi : i < X.length)
    (hB : VecListAt w x.mem (x.regs pb) B f) (hVP : VecListAt w x.mem VP X[i].2.get f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hXb : ∀ v ∈ X[i].2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hfit : Fits w (R + 4 + X[i].2.length + X[i].2.length * solveAlloc n d b))
    (y : Data 150) (hjj : y.regs jj = 0)
    (hy : VInv w x B X f L T (solveAlloc n d b) i hi R VP 0 y) :
    ∃ z, ExecWithin w vecLoop y z (X[i].2.length * (vecTime n d b + 2) + 2) ∧
      VInv w x B X f L T (solveAlloc n d b) i hi R VP X[i].2.length z := by
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := jj) (limit := kk)
    (N := X[i].2.length) (body := vecBody) (VInv w x B X f L T (solveAlloc n d b) i hi R VP)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (vec_step hw hi hB hVP hBb hXb hfit) (by rw [hjj]; omega) (by rw [hjj]; exact hy)
  rw [hjj, Nat.sub_zero] at hz
  exact ⟨z, hz, hzI⟩


set_option maxHeartbeats 8000000 in
/-- **One record.** -/
theorem rec_step {w : ℕ} (hw : 2 ≤ w) {x : Data 150} {n d : ℕ} {B : Fin d → Vec n}
    {X : List (Record n)} {f L T b K : ℕ}
    (hB : VecListAt w x.mem (x.regs pb) B f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hXb : ∀ r ∈ X, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hK : ∀ r ∈ X, r.2.length ≤ K)
    (hfit : Fits w (L + 1 + X.length + X.length * recAlloc n d b K))
    (y : Data 150) (hy : RInv w x B X f L T (recAlloc n d b K) (y.regs ii) y)
    (hlt : y.regs ii < X.length) :
    ∃ z, ExecWithin w recBody y z (recTime n d b K) ∧
      RInv w x B X f L T (recAlloc n d b K) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pb, g_px, g_beta, g_half, g_res, g_pt, g_nn, g_dd, g_one, g_two, g_vv, hfL, hLF,
    hFL, hmem, hT, hL0, hLs, hLdone, hok1, hokiff, hval⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hLF hFL hLdone hval
  obtain ⟨P, hP⟩ : ∃ P, x.regs px = P := ⟨_, rfl⟩
  have hX' := hX
  rw [hP] at hX'
  obtain ⟨hXf, hXn, hXr⟩ := hX'
  obtain ⟨hq1, hqc, hqV⟩ := hXr i hlt
  obtain ⟨q, hq⟩ : ∃ q, x.mem (P + 1 + i) = q := ⟨_, rfl⟩
  rw [hq] at hq1 hqc hqV
  obtain ⟨VP, hVP⟩ : ∃ v, x.mem (q + 1) = v := ⟨_, rfl⟩
  rw [hVP] at hqV
  have hVPf := hqV.1
  have hVPn : x.mem VP = X[i].2.length := hqV.2.1
  have hkK : X[i].2.length ≤ K := hK _ (List.getElem_mem hlt)
  have hRA : recAlloc n d b K = 4 + K + K * solveAlloc n d b := rfl
  have hiRA : (i + 1) * recAlloc n d b K ≤ X.length * recAlloc n d b K :=
    Nat.mul_le_mul_right _ hlt
  have hiRA' : i * recAlloc n d b K + recAlloc n d b K = (i + 1) * recAlloc n d b K := by ring
  have hkSA : X[i].2.length * solveAlloc n d b ≤ K * solveAlloc n d b :=
    Nat.mul_le_mul_right _ hkK
  have hfF : f ≤ F := by omega
  have hdF : d < 2 ^ w - 1 := by
    have h₁ := hB.1
    have h₂ : F < 2 ^ w := hfit.of_le (by omega)
    omega
  have hyq : y.mem (P + 1 + i) = q := by rw [hmem _ (by omega), hq]
  have hyc : y.mem q = X[i].1 := by rw [hmem q (by omega), hqc]
  have hyVP : y.mem (q + 1) = VP := by rw [hmem _ (by omega), hVP]
  have hyk : y.mem VP = X[i].2.length := by rw [hmem VP (by omega), hVPn]
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP1i : Fits w (P + 1 + i) := hfit.of_le (by omega)
  have fq1 : Fits w (q + 1) := hfit.of_le (by omega)
  have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (F + 2) := hfit.of_le (by omega)
  have fF3 : Fits w (F + 2 + 1) := hfit.of_le (by omega)
  have fF4 : Fits w (F + 2 + 1 + 1) := hfit.of_le (by omega)
  have fF4k : Fits w (F + 2 + 1 + 1 + X[i].2.length) := hfit.of_le (by omega)
  unfold recBody
  wram_exec [g_px, hP, g_one, hi, hyq, hyc, hyVP, hyk, hF, g_two, g_dd, g_vv]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by subst hy₁; wram_simp
  have m₁0 : y₁.mem F = X[i].1 := by subst hy₁; wram_simp
  have m₁1 : y₁.mem (F + 1) = F + 2 := by subst hy₁; wram_simp
  have m₁2 : y₁.mem (F + 2) = X[i].2.length := by subst hy₁; wram_simp
  have m₁3 : y₁.mem (F + 3) = d := by subst hy₁; wram_simp
  have m₁h : ∀ c, F + 4 ≤ c → y₁.mem c = y.mem c := fun c hc => by subst hy₁; wram_simp
  have r₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ a → r ≠ vp → r ≠ kk → r ≠ rb →
      r ≠ frontier → y₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : r ≠ eFl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ eLim := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eVv := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eOne := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁; wram_simp
  have y₁vp : y₁.regs vp = VP := by subst hy₁; wram_simp
  have y₁kk : y₁.regs kk = X[i].2.length := by subst hy₁; wram_simp
  have y₁rb : y₁.regs rb = F := by subst hy₁; wram_simp
  have y₁fr : y₁.regs frontier = F + 4 + X[i].2.length := by subst hy₁; wram_simp
  wram_call (SentW.exec_rename ebank (natBank_injective _) y₁ (A := F + 4)
      (B := F + 4 + X[i].2.length) (v := 2 ^ w - 1)
      (by show y₁.regs eFl = F + 4; subst hy₁; wram_simp)
      (by show y₁.regs eLim = F + 4 + X[i].2.length; subst hy₁; wram_simp)
      (by omega) (by show y₁.regs eVv = 2 ^ w - 1; subst hy₁; wram_simp)
      (by show y₁.regs eOne = 1; subst hy₁; wram_simp) (hfit.of_le (by omega)))
    with y₂ ⟨hfill₂, hout₂, -, -, -, -, hframe₂⟩
  have k₂ : ∀ r : Fin 150, 4 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r (natBank_ne _ hr)
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ r : Fin 150, 4 ≤ r.val → r ≠ jj → y₃.regs r = y₁.regs r := fun r hr h => by
    rw [← k₂ r hr]; subst hy₃; wram_simp
  have y₃jj : y₃.regs jj = 0 := by subst hy₃; wram_simp
  have m₃ : ∀ c < F, y₃.mem c = y.mem c := fun c hc => by
    rw [em₃, hout₂ c (Or.inl (by omega)), m₁ c hc]
  have kr : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ a → r ≠ vp → r ≠ kk → r ≠ rb →
      r ≠ frontier → r ≠ jj → y₃.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [k₃ r (by omega) h₇, r₁ r hr h₁ h₂ h₃ h₄ h₅ h₆]
  have hV₃ : VInv w x B X f L T (solveAlloc n d b) i hlt F VP 0 y₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfL, hLF, ?_, ?_,
      fun c hc => ?_, ?_, ?_, fun i' hi₁ hi₂ => ?_, fun i' hi' => ?_, ?_, ?_, ?_, ?_,
      fun j' hj₁ hj₂ => ?_, ?_, ?_, ?_⟩
    · rw [kr pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_pb]
    · rw [kr px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_px]
    · rw [kr beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_beta]
    · rw [kr half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_half]
    · rw [kr res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_res]
    · rw [kr pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_pt]
    · rw [kr nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_nn]
    · rw [kr dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_dd]
    · rw [kr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_one]
    · rw [kr two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_two]
    · rw [kr vv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_vv]
    · rw [kr ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hi]
    · rw [k₃ kk (by decide) (by decide), y₁kk]
    · rw [k₃ vp (by decide) (by decide), y₁vp]
    · rw [k₃ rb (by decide) (by decide), y₁rb]
    · rw [k₃ frontier (by decide) (by decide), y₁fr]
    · rw [k₃ frontier (by decide) (by decide), y₁fr]; omega
    · rw [m₃ c (by omega)]; exact hmem c hc
    · exact hT.mono_mem fun c hc => m₃ c (by omega)
    · rw [m₃ L (by omega)]; exact hL0
    · rw [m₃ _ (by omega)]; exact hLs i' hi₁ hi₂
    · rw [m₃ _ (by omega)]
      obtain ⟨h₁, h₂⟩ := hLdone i' hi'
      exact ⟨h₁, h₂⟩
    · rw [em₃, hout₂ F (Or.inl (by omega)), m₁0]
    · rw [em₃, hout₂ _ (Or.inl (by omega)), m₁1]
    · rw [em₃, hout₂ _ (Or.inl (by omega)), m₁2]
    · rw [em₃, hout₂ _ (Or.inl (by omega)), m₁3]
    · rw [em₃]; exact hfill₂ _ (by omega) (by omega)
    · rw [kr ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact hok1
    · rw [kr ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hokiff]
      exact ⟨fun h => ⟨h, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _)⟩, fun h => h.1⟩
    · rw [kr ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₃ frontier (by decide) (by decide), y₁fr]
      intro h1
      refine ⟨fun i' hi₁ hi₂ => ?_, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
      rw [m₃ _ (by have := (hLdone i' hi₂).2; omega)]
      exact ((hval h1 i' hi₁ hi₂).mono_mem m₃).mono (by omega)
  have hVPx : VecListAt w x.mem VP X[i].2.get f := hqV
  wram_call (vecs_exec hw hlt hB hVPx hBb (hXb _ (List.getElem_mem hlt))
      (hfit.of_le (by omega)) y₃ y₃jj hV₃) with y₄ hI₄
  obtain ⟨y₄pb, y₄px, y₄beta, y₄half, y₄res, y₄pt, y₄nn, y₄dd, y₄one, y₄two, y₄vv, y₄ii, y₄kk,
    y₄vp, y₄rb, -, -, hRF₄, hFR₄, hmem₄, hT₄, hL0₄, hLs₄, hLdone₄, hR0₄, hR1₄, hR2₄, hR3₄, -,
    hok1₄, hokiff₄, hval₄⟩ := hI₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at hRF₄ hFR₄ hval₄
  have fL1i : Fits w (L + 1 + i) := hfit.of_le (by omega)
  have fi1 : Fits w (i + 1) := hfit.of_le (by omega)
  have fF₄ : Fits w F₄ := hfit.of_le (by omega)
  have hsentL : y₄.mem (L + 1 + i) = 2 ^ w - 1 := hLs₄ i le_rfl hlt
  have hkv : X[i].2.length * (vecTime n d b + 2) ≤ K * (vecTime n d b + 2) :=
    Nat.mul_le_mul_right _ hkK
  have hK6 : K * (vecTime n d b + 6) = K * (vecTime n d b + 2) + 4 * K := by ring
  have hsub : F + 4 + X[i].2.length - (F + 4) = X[i].2.length := by omega
  wram_exec [y₄res, y₄one, y₄ii, y₄rb]
  refine ⟨by unfold recTime; rw [hsub]; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfL, ?_, ?_,
    fun c hc => ?_, ?_, ?_, fun i' hi₁ hi₂ => ?_, fun i' hi' => ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp [y₄pb]
  · wram_simp [y₄px]
  · wram_simp [y₄beta]
  · wram_simp [y₄half]
  · wram_simp [y₄res]
  · wram_simp [y₄pt]
  · wram_simp [y₄nn]
  · wram_simp [y₄dd]
  · wram_simp [y₄one]
  · wram_simp [y₄two]
  · wram_simp [y₄vv]
  · wram_simp; rw [hF₄]; omega
  · wram_simp; rw [hF₄]; omega
  · wram_simp; exact hmem₄ c hc
  · wram_simp
    exact hT₄.mono_mem fun c hc => Function.update_of_ne (by omega) _ _
  · wram_simp; exact hL0₄
  · wram_simp; exact hLs₄ i' (by omega) hi₂
  · wram_simp
    rw [hF₄]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi'' | rfl
    · have hne : L + 1 + i' ≠ L + 1 + i := by omega
      simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
      obtain ⟨h₁, h₂⟩ := hLdone₄ i' hi''
      exact ⟨h₁, by omega⟩
    · simp only [Data.write_mem_self]
      exact ⟨hLF, by omega⟩
  · wram_simp; exact hok1₄
  · wram_simp
    rw [hokiff₄]
    exact recsOK_succ_iff hlt
  · wram_simp
    rw [hF₄]
    intro h1
    obtain ⟨hrecs, hvecs⟩ := hval₄ h1
    intro i' hi₁ hi₂
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi₂ with hi'' | rfl
    · have hne : L + 1 + i' ≠ L + 1 + i := by omega
      simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
      obtain ⟨h₁, h₂⟩ := hLdone₄ i' hi''
      exact recordAt_update_sent hw fF₄ (hrecs i' hi₁ hi'') hdF hsentL (by omega)
    · simp only [Data.write_mem_self]
      refine recordAt_update_sent hw fF₄ ?_ hdF hsentL (by omega)
      exact recordAt_coordRec hRF₄ hR0₄ hR1₄ hR2₄ hR3₄ fun j hj => hvecs j hj hj


set_option maxHeartbeats 4000000 in
/-- **The setup**: the sentinel, the column table of `B` at `f`, and the list of records at
`f + ColTableW.alloc n d` with its pointer cells filled with the sentinel. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 150) {n d f b K : ℕ} {B : Fin d → Vec n}
    {X : List (Record n)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hB : VecListAt w x.mem (x.regs pb) B f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc n d b X.length K)) :
    ∃ y, ExecWithin w setup x y (ColTableW.time n d + 4 * X.length + 27) ∧
      RInv w x B X f (f + ColTableW.alloc n d) f (recAlloc n d b K) 0 y ∧ y.regs ii = 0 := by
  have hal : alloc n d b X.length K =
      ColTableW.alloc n d + 1 + X.length + X.length * recAlloc n d b K := rfl
  obtain ⟨hsh, fw1, fp, fp1, fp2, hV2, fV⟩ := sentinel_facts hw
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  have hBd : x.mem (x.regs pb) = d := hB.2.1
  obtain ⟨P, hP⟩ : ∃ P, x.regs px = P := ⟨_, rfl⟩
  have hX' := hX
  rw [hP] at hX'
  obtain ⟨hXf, hXn, -⟩ := hX'
  unfold setup
  wram_exec [hsh, hV2, hBd, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ vv → r ≠ one → r ≠ two → r ≠ dd →
      y₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅
    have n₁ : r ≠ cPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁; wram_simp
  wram_call (ColTableW.exec (y₁.comap cbank) (m := n) (d := d) (B := B) (f := f)
      (by show y₁.regs cFrontier = f; subst hy₁; wram_simp [hf])
      (by show VecListAt w y₁.mem (y₁.regs cPv) B f
          rw [em₁, show y₁.regs cPv = x.regs pb by subst hy₁; wram_simp]; exact hB)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hT₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 150, 16 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  obtain ⟨L, hL⟩ : ∃ L, f + ColTableW.alloc n d = L := ⟨_, rfl⟩
  have y₂res : y₂.regs cRes = f := hres₂
  have y₂fr : y₂.regs cFrontier = L := by rw [← hL]; exact hfr₂
  have hT₂' : RatTableAt w y₂.mem f (cosetColTable B) L := by
    rw [← hL, ← hfr₂]; exact hT₂
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂px : y₂.regs px = P := by
    rw [k₂ px (by decide), g₁ px (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hP]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have y₂vv : y₂.regs vv = 2 ^ w - 1 := by rw [k₂ vv (by decide)]; subst hy₁; wram_simp
  have hyP : y₂.mem P = X.length := by rw [m₂ P (by omega), hXn]
  have fL1 : Fits w (L + 1) := hfit.of_le (by rw [hal]; omega)
  have fL1n : Fits w (L + 1 + X.length) := hfit.of_le (by rw [hal]; omega)
  wram_exec [y₂res, y₂fr, y₂px, hyP, y₂one, y₂vv]
  refine WP.name fun y₃ hy₃ => ?_
  have m₃ : ∀ c, c ≠ L → y₃.mem c = y₂.mem c := fun c hc => by subst hy₃; wram_simp
  have m₃L : y₃.mem L = X.length := by subst hy₃; wram_simp
  wram_call (SentW.exec_rename ebank (natBank_injective _) y₃ (A := L + 1)
      (B := L + 1 + X.length) (v := 2 ^ w - 1)
      (by show y₃.regs eFl = L + 1; subst hy₃; wram_simp)
      (by show y₃.regs eLim = L + 1 + X.length; subst hy₃; wram_simp)
      (by omega) (by show y₃.regs eVv = 2 ^ w - 1; subst hy₃; wram_simp [y₂vv])
      (by show y₃.regs eOne = 1; subst hy₃; wram_simp [y₂one]) fL1n)
    with y₄ ⟨hfill₄, hout₄, -, -, -, -, hframe₄⟩
  have k₄ : ∀ r : Fin 150, 4 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r (natBank_ne _ hr)
  have kk : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ vv → r ≠ one → r ≠ two → r ≠ dd →
      r ≠ pt → r ≠ frontier → r ≠ nn → r ≠ res → r ≠ a → y₄.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [k₄ r (by omega)]
    have n₁ : r ≠ eFl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ eLim := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eVv := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eOne := Fin.ne_of_val_ne (by simp; omega)
    have e : y₃.regs r = y₂.regs r := by subst hy₃; wram_simp
    rw [e, k₂ r (by omega), g₁ r hr h₁ h₂ h₃ h₄ h₅]
  have m₄ : ∀ c < L + 1, y₄.mem c = y₂.mem c ∨ c = L := fun c hc => by
    by_cases h : c = L
    · exact Or.inr h
    · left; rw [hout₄ c (Or.inl hc), m₃ c h]
  wram_exec
  rw [hL]
  have y₄reg : ∀ r : Fin 150, 4 ≤ r.val → y₄.regs r = y₃.regs r := k₄
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_,
    ?_, fun c hc => ?_, ?_, ?_, fun i' _ hi₂ => ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero _),
    by wram_simp, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [kk pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  · wram_simp
    rw [kk px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  · wram_simp
    rw [kk beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [kk half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [y₄reg res (by decide)]; subst hy₃; wram_simp
  · wram_simp; rw [y₄reg pt (by decide)]; subst hy₃; wram_simp [y₂res]
  · wram_simp; rw [y₄reg nn (by decide)]; subst hy₃; wram_simp
  · wram_simp; rw [y₄reg dd (by decide)]; subst hy₃; wram_simp
    rw [k₂ dd (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [y₄reg one (by decide)]; subst hy₃; wram_simp [y₂one]
  · wram_simp; rw [y₄reg two (by decide)]; subst hy₃; wram_simp
    rw [k₂ two (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [y₄reg vv (by decide)]; subst hy₃; wram_simp [y₂vv]
  · wram_simp; rw [y₄reg frontier (by decide)]; subst hy₃; wram_simp; omega
  · wram_simp; rw [y₄reg frontier (by decide)]; subst hy₃; wram_simp; omega
  · wram_simp
    rw [hout₄ c (Or.inl (by omega)), m₃ c (by omega), m₂ c hc]
  · wram_simp
    refine hT₂'.mono_mem fun c hc => ?_
    rw [hout₄ c (Or.inl (by omega)), m₃ c (by omega)]
  · wram_simp
    rw [hout₄ L (Or.inl (by omega)), m₃L]
  · wram_simp
    exact hfill₄ _ (by omega) (by omega)
  · wram_simp
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    intro i' _ hi'
    exact absurd hi' (Nat.not_lt_zero _)
  · wram_simp
    intros
    exfalso
    omega

/-- **Coordinates of records on the word RAM** (refines `coordRecords B X` exactly). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, a family `B` of `d` vectors of length `n` at `pb`
(`VecListAt`) and records `X` at `px` (`RecordListAt`), below the frontier `f`, with numerators and
denominators of the entries at most `2^b`, tuples of at most `K` vectors, and
`f + alloc n d b |X| K` fitting a word, the program sets `ok` to `1` if `coordRecords B X` is
`some X₀` and to `0` otherwise, and then leaves at `res` the list `X₀` (`RecordListAt`), within
`time n d b |X| K` instructions: the column table of `B` (`ColTableW`), the list of records
reserved and sentinel-filled, and for each record a block `[c, →V]`, `V = [k, d, …]` with
sentinel-filled pointer cells into which the solutions of `RatSolveW` are stored (the earlier
solutions stay valid by `vecAt_congr_sent`). Memory below `f` and the registers `pb`, `px`,
`beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 150) {n d f b K : ℕ} {B : Fin d → Vec n}
    {X : List (Record n)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hB : VecListAt w x.mem (x.regs pb) B f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hXb : ∀ r ∈ X, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hK : ∀ r ∈ X, r.2.length ≤ K) (hfit : Fits w (f + alloc n d b X.length K)) :
    ∃ y, ExecWithin w program x y (time n d b X.length K) ∧ y.regs ok ≤ 1 ∧
      (y.regs ok = 1 ↔ (coordRecords B X).isSome) ∧
      (∀ X₀, coordRecords B X = some X₀ →
        ShellCoW.RecordListAt w y.mem (y.regs res) X₀ (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n d b X.length K ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pb = x.regs pb ∧ y.regs px = x.regs px ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc n d b X.length K =
      ColTableW.alloc n d + 1 + X.length + X.length * recAlloc n d b K := rfl
  obtain ⟨y₁, hy₁, hI₁, hii₁⟩ := setup_exec (b := b) (K := K) hw x hbeta hhalf hf hB hX hfit
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := X.length)
    (body := recBody) (RInv w x B X f (f + ColTableW.alloc n d) f (recAlloc n d b K))
    (fun y hy => hy.2.2.2.2.2.2.1)
    (rec_step hw hB hX hBb hXb hK (hfit.of_le (by rw [hal]; omega))) (by rw [hii₁]; omega)
    (by rw [hii₁]; exact hI₁)
  rw [hii₁, Nat.sub_zero] at hy₂
  obtain ⟨y₂pb, y₂px, y₂beta, y₂half, y₂res, -, -, -, -, -, -, -, hLF, hFL, hmem, -, hL0, -, -,
    hok1, hokiff, hval⟩ := hI₂
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.of_execWithin hy₂ ?_
  have hiff : y₂.regs ok = 1 ↔ (coordRecords B X).isSome := by
    rw [hokiff, recsOK_length_iff, coordRecords_eq]
    split_ifs with h
    · exact ⟨fun _ => rfl, fun _ => h⟩
    · exact ⟨fun h' => absurd h' h, fun h' => by cases h'⟩
  have h6 : X.length * (recTime n d b K + 6) = X.length * (recTime n d b K + 2) + 4 * X.length := by
    ring
  refine ⟨by unfold time; omega, hok1, hiff, fun X₀ hX₀ => ?_, by omega,
    by rw [hal]; omega, hmem, y₂pb, y₂px, y₂beta, y₂half⟩
  have hsome : (coordRecords B X).isSome := by rw [hX₀]; rfl
  have h1 := hiff.2 hsome
  have hX₀' : X₀ = X.map (coordRec B) := by
    rw [coordRecords_eq] at hX₀
    split_ifs at hX₀ with h
    exact (Option.some.inj hX₀).symm
  subst hX₀'
  rw [y₂res]
  refine ⟨by rw [List.length_map]; omega, by rw [List.length_map]; exact hL0, fun i hi => ?_⟩
  rw [List.length_map] at hi
  rw [List.getElem_map]
  exact hval h1 i hi hi

/-- **Coordinates of records on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 150 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n d f b K : ℕ} {B : Fin d → Vec n} {X : List (Record n)}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hB : VecListAt w x.mem (x.regs (g pb)) B f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs (g px)) X f)
    (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hXb : ∀ r ∈ X, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (hK : ∀ r ∈ X, r.2.length ≤ K) (hfit : Fits w (f + alloc n d b X.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n d b X.length K) ∧ y.regs (g ok) ≤ 1 ∧
      (y.regs (g ok) = 1 ↔ (coordRecords B X).isSome) ∧
      (∀ X₀, coordRecords B X = some X₀ →
        ShellCoW.RecordListAt w y.mem (y.regs (g res)) X₀ (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n d b X.length K ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pb) = x.regs (g pb) ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hB hX hBb hXb hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CoordRecsW


/-! ### Records mapped by a matrix: `Y.map (recAct g)` -/

namespace RecMapW

open Algorithm.CanonTransporter

/-- The record `r` with every vector `c` replaced by the combination `Σ_k c k • V k` (for the
columns `V` of `ratMat A`, this is `ratMat A *ᵥ c`). -/
def mapRec {d : ℕ} (V : Fin d → Vec d) (r : Record d) : Record d :=
  (r.1, r.2.map fun c => ∑ k, c k • V k)

/-- With the columns of an integer matrix, `mapRec` is the action `recAct`. -/
theorem mapRec_cols {d : ℕ} (g : GL (Fin d) ℤ) (r : Record d) :
    mapRec (fun i l : Fin d => ((g.1 l i : ℤ) : ℚ)) r = recAct g r := by
  simp only [mapRec, recAct, tupAct]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ratMat,
    Matrix.map_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Bank register `ColCombW.pv`. -/
abbrev lPv : Fin 136 := 106
/-- Bank register `ColCombW.pm`. -/
abbrev lPm : Fin 136 := 107
/-- Bank register `ColCombW.ne`. -/
abbrev lNe : Fin 136 := 108
/-- Bank register `ColCombW.beta`. -/
abbrev lBeta : Fin 136 := 109
/-- Bank register `ColCombW.half`. -/
abbrev lHalf : Fin 136 := 110
/-- Bank register `ColCombW.frontier`. -/
abbrev lFr : Fin 136 := 111
/-- Bank register `ColCombW.res`. -/
abbrev lRes : Fin 136 := 112
/-- Bank register `SentW.fl`. -/
abbrev eFl : Fin 136 := 0
/-- Bank register `SentW.lim`. -/
abbrev eLim : Fin 136 := 1
/-- Bank register `SentW.vv`. -/
abbrev eVv : Fin 136 := 2
/-- Bank register `SentW.one`. -/
abbrev eOne : Fin 136 := 3
/-- The address of the vectors `V` (`VecListAt`; preserved). -/
abbrev pv : Fin 136 := 119
/-- The address of the records `Y` (`RecordListAt`; preserved). -/
abbrev py : Fin 136 := 120
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 136 := 121
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 136 := 122
/-- The frontier. -/
abbrev frontier : Fin 136 := 123
/-- The result: the address of the mapped records. -/
abbrev res : Fin 136 := 124
/-- The number of records. -/
abbrev nn : Fin 136 := 125
/-- The record counter. -/
abbrev ii : Fin 136 := 126
/-- Constant one. -/
abbrev one : Fin 136 := 127
/-- Constant two. -/
abbrev two : Fin 136 := 128
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 136 := 129
/-- Scratch. -/
abbrev t : Fin 136 := 130
/-- Scratch. -/
abbrev a : Fin 136 := 131
/-- The color of the current record. -/
abbrev c : Fin 136 := 132
/-- The address of the current output record. -/
abbrev rb : Fin 136 := 133

/-- The bank of `ColCombW`. -/
abbrev lbank : Fin 119 → Fin 136 := natBank (by norm_num)
/-- The bank of `SentW`. -/
abbrev ebank : Fin 4 → Fin 136 := natBank (by norm_num)

/-- The sentinel and the list of records (its pointer cells filled with the sentinel). -/
def setup : Code .standard 136 := ram[
  one ← #1; two ← #2; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one;
  nn ← *py; res ← frontier; *res ← nn; t ← res + one; a ← t + nn; frontier ← a;
  eFl ← t; eLim ← a; eVv ← vv; eOne ← one; ⟪SentW.program.rename ebank⟫; ii ← #0 ]

/-- Record `i`: the combinations of its vectors (`ColCombW`, on the pointer array of its tuple),
the record block `[c, →list]`, and its pointer in the list. -/
def recBody : Code .standard 136 := ram[
  t ← py + one; t ← t + ii; t ← *t; c ← *t; t ← t + one; t ← *t; lNe ← *t; lPm ← t + two;
  lPv ← pv; lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪ColCombW.program.rename lbank⟫;
  frontier ← lFr; a ← lRes;
  rb ← frontier; *rb ← c; t ← rb + one; *t ← a; frontier ← rb + two;
  t ← res + one; t ← t + ii; *t ← rb; ii ← ii + one ]

/-- All records. -/
def recLoop : Code .standard 136 := .loop (.lt ii nn) recBody

/-- **The records `Y` mapped by `mapRec V`.** -/
def program : Code .standard 136 := ram[ ⟪setup⟫; ⟪recLoop⟫ ]

/-- The instruction bound of one record of at most `K` vectors, for `d` vectors `V` of length
`d` and entries of at most `β` bits. -/
def recTime (d β K : ℕ) : ℕ := ColCombW.time K d d β + 23

/-- The cells allocated by one record. -/
def recAlloc (d β K : ℕ) : ℕ := ColCombW.alloc K d d β + 2

/-- **The instruction bound**, for `N` records. -/
def time (d β N K : ℕ) : ℕ := N * (recTime d β K + 6) + 30

/-- **The cells allocated.** -/
def alloc (d β N K : ℕ) : ℕ := 1 + N + N * recAlloc d β K

/-- A list of vectors given as the images of a list under `g` is the mapped list. -/
theorem vecListAt_map {w : ℕ} {m : ℕ → ℕ} {p F n k : ℕ} {l : List (Fin n → ℚ)}
    {g : (Fin n → ℚ) → (Fin k → ℚ)}
    (h : VecListAt w m p (fun j : Fin l.length => g (l.get j)) F) :
    VecListAt w m p (l.map g).get F := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [List.length_map]; exact h₁, by rw [List.length_map]; exact h₂, h₃, fun j => ?_⟩
  have hj : (j : ℕ) < l.length := by
    have := j.2
    simpa using this
  have e : (l.map g).get j = g (l.get ⟨j, hj⟩) := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_map _
  rw [e]
  exact h₄ ⟨j, hj⟩

/-- The invariant of the loop over the records after `i` records, for the list at `L` and `A`
cells per record. -/
def Inv (w : ℕ) (x : Data 136) {d : ℕ} (V : Fin d → Vec d) (Y : List (Record d)) (f L A : ℕ)
    (i : ℕ) (y : Data 136) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs py = x.regs py ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs res = L ∧ y.regs nn = Y.length ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs vv = 2 ^ w - 1 ∧ f ≤ L ∧
    L + 1 + Y.length ≤ y.regs frontier ∧ y.regs frontier ≤ L + 1 + Y.length + i * A ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem L = Y.length ∧
    (∀ i', i ≤ i' → i' < Y.length → y.mem (L + 1 + i') = 2 ^ w - 1) ∧
    (∀ i' < i, L + 1 + Y.length ≤ y.mem (L + 1 + i')) ∧
    ∀ (i' : ℕ) (hi' : i' < Y.length), i' < i →
      ShellCoW.RecordAt w y.mem (y.mem (L + 1 + i')) (mapRec V Y[i']) (y.regs frontier)


set_option maxHeartbeats 4000000 in
/-- **One record.** -/
theorem rec_step {w : ℕ} (hw : 2 ≤ w) {x : Data 136} {d : ℕ} {V : Fin d → Vec d}
    {Y : List (Record d)} {f L β K : ℕ}
    (hV : VecListAt w x.mem (x.regs pv) V f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hYb : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ β)
    (hK : ∀ r ∈ Y, r.2.length ≤ K)
    (hfit : Fits w (L + 1 + Y.length + Y.length * recAlloc d β K))
    (y : Data 136) (hy : Inv w x V Y f L (recAlloc d β K) (y.regs ii) y)
    (hlt : y.regs ii < Y.length) :
    ∃ z, ExecWithin w recBody y z (recTime d β K) ∧
      Inv w x V Y f L (recAlloc d β K) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pv, g_py, g_beta, g_half, g_res, g_nn, g_one, g_two, g_vv, hfL, hLF, hFL, hmem, hL0,
    hLs, hLdone, hval⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hLF hFL hval
  obtain ⟨P, hP⟩ : ∃ P, x.regs py = P := ⟨_, rfl⟩
  have hY' := hY
  rw [hP] at hY'
  obtain ⟨hYf, hYn, hYr⟩ := hY'
  obtain ⟨hq1, hqc, hqV⟩ := hYr i hlt
  obtain ⟨q, hq⟩ : ∃ q, x.mem (P + 1 + i) = q := ⟨_, rfl⟩
  rw [hq] at hq1 hqc hqV
  obtain ⟨p, hp⟩ : ∃ v, x.mem (q + 1) = v := ⟨_, rfl⟩
  rw [hp] at hqV
  have hpf := hqV.1
  have hpn : x.mem p = Y[i].2.length := hqV.2.1
  have hpv := hqV.2.2.2
  have hkK : Y[i].2.length ≤ K := hK _ (List.getElem_mem hlt)
  have hRA : recAlloc d β K = ColCombW.alloc K d d β + 2 := rfl
  have hiRA : (i + 1) * recAlloc d β K ≤ Y.length * recAlloc d β K :=
    Nat.mul_le_mul_right _ hlt
  have hiRA' : i * recAlloc d β K + recAlloc d β K = (i + 1) * recAlloc d β K := by ring
  have hCA : ColCombW.alloc Y[i].2.length d d β ≤ ColCombW.alloc K d d β := by
    unfold ColCombW.alloc
    have := Nat.mul_le_mul_right (LinComb.alloc d d β β) hkK
    omega
  have hCT : ColCombW.time Y[i].2.length d d β ≤ ColCombW.time K d d β := by
    unfold ColCombW.time
    have := Nat.mul_le_mul_right (LinComb.time d d β β + 15) hkK
    omega
  have hfF : f ≤ F := by omega
  have hdF : d < 2 ^ w - 1 := by
    have h₁ := hV.1
    have h₂ : F < 2 ^ w := hfit.of_le (by omega)
    omega
  have hyq : y.mem (P + 1 + i) = q := by rw [hmem _ (by omega), hq]
  have hyc : y.mem q = Y[i].1 := by rw [hmem q (by omega), hqc]
  have hyp : y.mem (q + 1) = p := by rw [hmem _ (by omega), hp]
  have hye : y.mem p = Y[i].2.length := by rw [hmem p (by omega), hpn]
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP1i : Fits w (P + 1 + i) := hfit.of_le (by omega)
  have fq1 : Fits w (q + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (p + 2) := hfit.of_le (by omega)
  have hFC : Fits w (F + ColCombW.alloc Y[i].2.length d d β) := hfit.of_le (by omega)
  have hVF : VecListAt w y.mem (x.regs pv) V F := Proj.vecListAt_mono (hV.mono_mem hmem) hfF
  unfold recBody
  wram_exec [g_py, hP, g_one, hi, hyq, hyc, hyp, hye, g_two, g_pv, g_beta, g_half, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 136, 119 ≤ r.val → r ≠ t → r ≠ c → y₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ lNe := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ lPm := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ lPv := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ lHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ lFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁; wram_simp
  have y₁c : y₁.regs c = Y[i].1 := by subst hy₁; wram_simp
  wram_call (ColCombW.exec hw (y₁.comap lbank) (m := d) (n := d) (e := Y[i].2.length) (V := V)
      (c := fun j => Y[i].2.get j) (f := F) (β := β)
      (by show y₁.regs lBeta = radix w; subst hy₁; wram_simp [g_beta])
      (by show y₁.regs lHalf = w / 2; subst hy₁; wram_simp [g_half])
      (by show y₁.regs lFr = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs lNe = Y[i].2.length; subst hy₁; wram_simp)
      (by show VecListAt w y₁.mem (y₁.regs lPv) V F
          rw [em₁]; subst hy₁; wram_simp; exact hVF)
      (by show y₁.regs lPm + Y[i].2.length ≤ F; subst hy₁; wram_simp; omega)
      (fun j => by
        show VecAt w y₁.mem (y₁.mem (y₁.regs lPm + j)) _ F
        have hj := hpv j
        rw [em₁, show y₁.regs lPm = p + 2 by subst hy₁; wram_simp, hmem _ (by omega)]
        exact (hj.mono_mem hmem).mono hfF)
      hVb (fun j k => hYb _ (List.getElem_mem hlt) _ (List.get_mem _ _) k) hFC)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hVL₂, -, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs lFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs lRes = F := hres₂
  have hVL₂' : VecListAt w y₂.mem F (fun j : Fin Y[i].2.length => ∑ k, (Y[i].2.get j) k • V k)
      F₂ := by rw [← hF₂]; exact hVL₂
  have hhi₂' : F₂ ≤ F + ColCombW.alloc Y[i].2.length d d β := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 1 + Y[i].2.length < F₂ := by have := hVL₂'.1; omega
  have k₂ : ∀ r : Fin 136, 119 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have kk₂ : ∀ r : Fin 136, 119 ≤ r.val → r ≠ t → r ≠ c → y₂.regs r = y.regs r :=
    fun r hr h₁ h₂ => by rw [k₂ r hr, g₁ r hr h₁ h₂]
  have y₂c : y₂.regs c = Y[i].1 := by rw [k₂ c (by decide), y₁c]
  have y₂one : y₂.regs one = 1 := by rw [kk₂ one (by decide) (by decide) (by decide), g_one]
  have y₂two : y₂.regs two = 2 := by rw [kk₂ two (by decide) (by decide) (by decide), g_two]
  have y₂res : y₂.regs res = L := by rw [kk₂ res (by decide) (by decide) (by decide), g_res]
  have y₂ii : y₂.regs ii = i := by rw [kk₂ ii (by decide) (by decide) (by decide), hi]
  have m₂ : ∀ c' < F, y₂.mem c' = y.mem c' := fun c' hc => by rw [hmem₂ c' hc, em₁]
  have fF₂2 : Fits w (F₂ + 2) := hfit.of_le (by omega)
  have fF₂1 : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have fL1i : Fits w (L + 1 + i) := hfit.of_le (by omega)
  have fi1 : Fits w (i + 1) := hfit.of_le (by omega)
  have fL1 : Fits w (L + 1) := hfit.of_le (by omega)
  have hsentL : y₂.mem (L + 1 + i) = 2 ^ w - 1 := by rw [m₂ _ (by omega)]; exact hLs i le_rfl hlt
  wram_exec [hF₂, hres₂', y₂c, y₂one, y₂two, y₂res, y₂ii]
  have hrec : ShellCoW.RecordAt w
      (Function.update (Function.update (Function.update y₂.mem F₂ Y[i].1) (F₂ + 1) F)
        (L + 1 + i) F₂) F₂ (mapRec V Y[i]) (F₂ + 2) := by
    have hm : ∀ a, (Function.update (Function.update y₂.mem F₂ Y[i].1) (F₂ + 1) F) a <
        2 ^ w - 1 → Function.update (Function.update (Function.update y₂.mem F₂ Y[i].1)
          (F₂ + 1) F) (L + 1 + i) F₂ a =
          Function.update (Function.update y₂.mem F₂ Y[i].1) (F₂ + 1) F a := fun a ha => by
      rw [Function.update_of_ne]
      rintro rfl
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsentL] at ha
      omega
    refine ⟨by omega, by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]; rfl, ?_⟩
    rw [Function.update_of_ne (by omega), Function.update_self]
    refine vecListAt_congr_sent hw fF₂2 ?_ hdF hm
    refine vecListAt_map (g := fun cv => ∑ k, cv k • V k) ?_
    refine Proj.vecListAt_mono (hVL₂'.mono_mem fun a ha => ?_) (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by unfold recTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfL, ?_, ?_,
    fun c' hc => ?_, ?_, fun i' hi₁ hi₂ => ?_, fun i' hi' => ?_, fun i' hi₁ hi₂ => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [kk₂ pv (by decide) (by decide) (by decide), g_pv]
  · wram_simp; rw [kk₂ py (by decide) (by decide) (by decide), g_py]
  · wram_simp; rw [kk₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [kk₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; exact y₂res
  · wram_simp; rw [kk₂ nn (by decide) (by decide) (by decide), g_nn]
  · wram_simp; exact y₂one
  · wram_simp; exact y₂two
  · wram_simp; rw [kk₂ vv (by decide) (by decide) (by decide), g_vv]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [m₂ c' (by omega)]; exact hmem c' hc
  · wram_simp; rw [m₂ L (by omega)]; exact hL0
  · wram_simp; rw [m₂ _ (by omega)]; exact hLs i' (by omega) hi₂
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi'' | rfl
    · have hne : L + 1 + i' ≠ L + 1 + i := by omega
      simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
      have hne₁ : L + 1 + i' ≠ F₂ + 1 := by omega
      have hne₂ : L + 1 + i' ≠ F₂ := by omega
      simp only [Data.write_mem_of_ne hne₁, Data.write_mem_of_ne hne₂, Data.set_mem_apply]
      rw [m₂ _ (by omega)]
      exact hLdone i' hi''
    · simp only [Data.write_mem_self]
      omega
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi₂ with hi'' | rfl
    · have hne : L + 1 + i' ≠ L + 1 + i := by omega
      simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
      have hne₁ : L + 1 + i' ≠ F₂ + 1 := by omega
      have hne₂ : L + 1 + i' ≠ F₂ := by omega
      simp only [Data.write_mem_of_ne hne₁, Data.write_mem_of_ne hne₂, Data.set_mem_apply]
      rw [m₂ _ (by omega)]
      have hq' := hLdone i' hi''
      have hr := hval i' hi₁ hi''
      have hr₂ : ShellCoW.RecordAt w (Function.update (Function.update y₂.mem F₂ Y[i].1) (F₂ + 1)
          F) (y.mem (L + 1 + i')) (mapRec V Y[i']) (F₂ + 2) := by
        refine (hr.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m₂ a ha]
      refine recordAt_update_sent hw fF₂2 hr₂ hdF ?_ (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsentL]
    · simp only [Data.write_mem_self]
      exact hrec

/-- **The setup**: the sentinel and the list of records at `f`, its pointer cells filled with the
sentinel. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {d f β K : ℕ} {V : Fin d → Vec d}
    {Y : List (Record d)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y f)
    (hfit : Fits w (f + alloc d β Y.length K)) :
    ∃ y, ExecWithin w setup x y (4 * Y.length + 23) ∧
      Inv w x V Y f f (recAlloc d β K) 0 y ∧ y.regs ii = 0 := by
  have hal : alloc d β Y.length K = 1 + Y.length + Y.length * recAlloc d β K := rfl
  obtain ⟨hsh, fw1, fp, fp1, fp2, hV2, fV⟩ := sentinel_facts hw
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  obtain ⟨P, hP⟩ : ∃ P, x.regs py = P := ⟨_, rfl⟩
  have hY' := hY
  rw [hP] at hY'
  obtain ⟨hYf, hYn, -⟩ := hY'
  have ff1 : Fits w (f + 1) := hfit.of_le (by rw [hal]; omega)
  have ff1n : Fits w (f + 1 + Y.length) := hfit.of_le (by rw [hal]; omega)
  unfold setup
  wram_exec [hsh, hV2, hP, hYn, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ c', c' ≠ f → y₁.mem c' = x.mem c' := fun c' hc => by subst hy₁; wram_simp
  have m₁f : y₁.mem f = Y.length := by subst hy₁; wram_simp
  wram_call (SentW.exec_rename ebank (natBank_injective _) y₁ (A := f + 1)
      (B := f + 1 + Y.length) (v := 2 ^ w - 1)
      (by show y₁.regs eFl = f + 1; subst hy₁; wram_simp)
      (by show y₁.regs eLim = f + 1 + Y.length; subst hy₁; wram_simp)
      (by omega) (by show y₁.regs eVv = 2 ^ w - 1; subst hy₁; wram_simp)
      (by show y₁.regs eOne = 1; subst hy₁; wram_simp) ff1n)
    with y₂ ⟨hfill₂, hout₂, -, -, -, -, hframe₂⟩
  have k₂ : ∀ r : Fin 136, 4 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r (natBank_ne _ hr)
  have kk : ∀ r : Fin 136, 119 ≤ r.val → r ≠ t → r ≠ vv → r ≠ one → r ≠ two → r ≠ nn →
      r ≠ res → r ≠ a → r ≠ frontier → y₂.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [k₂ r (by omega)]
    have n₁ : r ≠ eFl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ eLim := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eVv := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eOne := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁; wram_simp
  wram_exec
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_, fun c' hc => ?_, ?_,
    fun i' _ hi₂ => ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero _),
    fun i' _ hi' => absurd hi' (Nat.not_lt_zero _)⟩, by wram_simp⟩
  · wram_simp
    rw [kk pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  · wram_simp
    rw [kk py (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  · wram_simp
    rw [kk beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [kk half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [k₂ res (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ nn (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ one (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ two (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ vv (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ frontier (by decide)]; subst hy₁; wram_simp; omega
  · wram_simp; rw [k₂ frontier (by decide)]; subst hy₁; wram_simp; omega
  · wram_simp; rw [hout₂ c' (Or.inl (by omega)), m₁ c' (by omega)]
  · wram_simp; rw [hout₂ f (Or.inl (by omega)), m₁f]
  · wram_simp; exact hfill₂ _ (by omega) (by omega)

/-- **Records mapped by column combinations on the word RAM** (refines
`Y.map (mapRec V)`). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, `d` vectors `V` of length
`d` at `pv` (`VecListAt`) and records `Y` of such vectors at `py` (`RecordListAt`), below the
frontier `f`, with entries of at most `β` bits, tuples of at most `K` vectors, and
`f + alloc d β |Y| K` fitting a word, the program writes at `f` the list `Y.map (mapRec V)`
(`RecordListAt`; for each record `ColCombW` on the pointer array of its tuple, then the record
block `[c, →list]`; the list's pointer cells are sentinel-filled first), within
`time d β |Y| K` instructions. Memory below `f` and the registers `pv`, `py`, `beta`, `half` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {d f β K : ℕ} {V : Fin d → Vec d}
    {Y : List (Record d)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hV : VecListAt w x.mem (x.regs pv) V f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hYb : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ β)
    (hK : ∀ r ∈ Y, r.2.length ≤ K) (hfit : Fits w (f + alloc d β Y.length K)) :
    ∃ y, ExecWithin w program x y (time d β Y.length K) ∧ y.regs res = f ∧
      ShellCoW.RecordListAt w y.mem f (Y.map (mapRec V)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β Y.length K ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pv = x.regs pv ∧ y.regs py = x.regs py ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc d β Y.length K = 1 + Y.length + Y.length * recAlloc d β K := rfl
  obtain ⟨y₁, hy₁, hI₁, hii₁⟩ := setup_exec (V := V) (β := β) (K := K) hw x hbeta hhalf hf hY hfit
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := Y.length)
    (body := recBody) (Inv w x V Y f f (recAlloc d β K))
    (fun y hy => hy.2.2.2.2.2.1)
    (rec_step hw hV hY hVb hYb hK (hfit.of_le (by rw [hal]; omega))) (by rw [hii₁]; omega)
    (by rw [hii₁]; exact hI₁)
  rw [hii₁, Nat.sub_zero] at hy₂
  obtain ⟨y₂pv, y₂py, y₂beta, y₂half, y₂res, -, -, -, -, -, hLF, hFL, hmem, hL0, -, -, hval⟩ := hI₂
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.of_execWithin hy₂ ?_
  have h6 : Y.length * (recTime d β K + 6) = Y.length * (recTime d β K + 2) + 4 * Y.length := by
    ring
  refine ⟨by unfold time; omega, y₂res, ⟨by rw [List.length_map]; omega,
    by rw [List.length_map]; exact hL0, fun i hi => ?_⟩, by omega, by rw [hal]; omega, hmem,
    y₂pv, y₂py, y₂beta, y₂half⟩
  rw [List.length_map] at hi
  rw [List.getElem_map]
  exact hval i hi hi

/-- **Records mapped by column combinations, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 136 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d f β K : ℕ} {V : Fin d → Vec d} {Y : List (Record d)}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hV : VecListAt w x.mem (x.regs (g pv)) V f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs (g py)) Y f)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hYb : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ β)
    (hK : ∀ r ∈ Y, r.2.length ≤ K) (hfit : Fits w (f + alloc d β Y.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d β Y.length K) ∧ y.regs (g res) = f ∧
      ShellCoW.RecordListAt w y.mem f (Y.map (mapRec V)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d β Y.length K ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g py) = x.regs (g py) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hV hY hVb hYb hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end RecMapW


end PointFilterW

end SingleExponentialLIP.WordRAM
