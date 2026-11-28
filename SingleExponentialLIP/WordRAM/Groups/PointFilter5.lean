import SingleExponentialLIP.WordRAM.Groups.PointFilter3

/-!
# Corollary 1 on the word RAM: the repaired time bound

`PointFilterW.pointFilterCodeOfCodes` (`WordRAM/Groups/PointFilter3.lean`) is the total word-RAM
code of the guarded point filter (Corollary 1 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*). Its time bound `ttime` is not single-exponential
(`Cost/PointFilterClosed.lean`), for two reasons that concern only the bound, not the program:

1. Lemma 10's contract bound `Lemma10W.ctime K Q S` evaluates the costs at the digit bound
   `isoL d (qBits Q)`, where `qBits Q` sums the *magnitudes* of the numerators and denominators of
   the entries of `Q`, so the bound is exponential in their bit lengths.
2. `ttime` charges the point filter under validity (`vtime`, hence Lemma 10 and the transversal
   loop) also when the guard fails, where the program only writes `none` and the output sizes of
   Lemma 10 are not bounded by `lemma10F_spec`.

This file gives the same program with a repaired bound.

## Main definitions

* `PointFilterClosed.ctimeBits`, `PointFilterClosed.exec_citedRun_bits`,
  `PointFilterClosed.lemma10CodeBits`: Lemma 10's contract at `matBits Q` (the largest `ratBits`
  of an entry) in place of `qBits Q`; the same program (`lemma10CodeBits_code`, `rfl`).
* `PointFilterW.ttimeG`, `PointFilterW.texecG`, `PointFilterW.pointFilterCodeOfG`: the total point
  filter charging `vtime` only under `pfGuard G C`; the same program `tprogram`.
* **`PointFilterClosed.pointFilterCodeFixed`**: both repairs, a total
  `ShellCoW.PointFilterCode` for the guarded point filter with the program of
  `pointFilterCodeOfCodes` (`pointFilterCodeFixed_code`, `rfl`) and the time
  `ttimeG MC CLC (lemma10CodeBits K)` (`pointFilterCodeFixed_time`). This is the point filter
  code of the final theorem (`Final.lean`).
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm PointFilterW

/-! ### The repair: Lemma 10's contract at the bit lengths of `Q` -/

section Repair

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The numerators and denominators of the entries of `Q` are at most `2 ^ matBits Q`. -/
theorem le_matBits {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    (Q i j).num.natAbs ≤ 2 ^ Heights.matBits Q ∧ (Q i j).den ≤ 2 ^ Heights.matBits Q :=
  Heights.num_den_le_of_ratBits_le (Heights.ratBits_le_matBits Q i j)

/-- **Lemma 10's contract bound at the bit lengths of `Q`**: `Lemma10W.ctime` with `matBits Q` (the
largest `ratBits` of an entry) in place of `qBits Q`. It is irreducible, so that comparing the
repaired code with `lemma10Code K` (`pointFilterCodeOfCodesBits_code`) does not unfold the two time
bounds. -/
@[irreducible] def ctimeBits (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) : ℕ :=
  Lemma10W.time K S (Lemma10W.isoL d (Heights.matBits Q)) (Lemma10W.isoB d (Heights.matBits Q)) +
    Lemma10W.alloc K S (Lemma10W.isoL d (Heights.matBits Q)) (Lemma10W.isoB d (Heights.matBits Q))

set_option maxHeartbeats 4000000 in
/-- **Lemma 10 on the word RAM in the `CitedRun` shape, at the bit lengths of `Q`**
(`Lemma10W.exec_citedRun` with `matBits Q` in place of `qBits Q`; the proof is that of
`exec_citedRun` with `le_matBits` in place of `Lemma10W.le_qBits`). -/
theorem exec_citedRun_bits (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {w : ℕ}
    (x : Cslib.WordRAM.Data (64 + Lemma10W.bkSize K)) {d f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} (hw : 2 ≤ w)
    (hbeta : x.regs Lemma10W.beta = Cslib.WordRAM.Multiword.radix w)
    (hhalf : x.regs Lemma10W.half = w / 2) (hf : x.regs Lemma10W.frontier = f)
    (hdd : x.regs Lemma10W.dd = d) (hS : GLListAt w x.mem (x.regs Lemma10W.pS) S f)
    (hQ : Q.PosDef) (hSQ : ∀ s ∈ S, IsQIsometry Q s)
    (hfit : Cslib.WordRAM.Fits w (f + ctimeBits K Q S)) :
    CitedRun w (Lemma10W.program K) x Lemma10W.frontier [Lemma10W.beta, Lemma10W.half] f
      (ctimeBits K Q S) fun y =>
      y.regs Lemma10W.resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs Lemma10W.resG) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs Lemma10W.frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs Lemma10W.resGP)
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens (y.regs Lemma10W.frontier) ∧
      PermListAt w y.mem (y.regs Lemma10W.resP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs Lemma10W.frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs Lemma10W.resT)
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T (y.regs Lemma10W.frontier) := by
  have hc : ctimeBits K Q S =
      Lemma10W.time K S (Lemma10W.isoL d (Heights.matBits Q))
          (Lemma10W.isoB d (Heights.matBits Q)) +
        Lemma10W.alloc K S (Lemma10W.isoL d (Heights.matBits Q))
          (Lemma10W.isoB d (Heights.matBits Q)) := by
    unfold ctimeBits
    rfl
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hlo, hhi, hmem, -, -, hb, hh, -, -⟩ :=
    Lemma10W.exec_isometry K hw x hf hdd hbeta hhalf hS hQ hSQ (le_matBits Q)
      (hfit.of_le (by omega))
  refine ⟨y, hy.mono (by omega), ⟨h₁, h₂, h₃, h₄, h₅⟩, hlo, by omega, hmem, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · rw [hb, hbeta]
  · rw [hh, hhalf]

/-- **The Lemma 10 code with the repaired bound**: `lemma10Code K` (the same program, registers and
roles) with the time `ctimeBits K Q S`. -/
def lemma10CodeBits (K : Lemma10W.Codes M P16 O15 O11 O6 OL) : Lemma10Code M P16 O15 O11 O6 OL :=
  { lemma10Code K with
    time := fun _ {_} Q S => ctimeBits K Q S
    exec := fun {_} x {_ _ _ _} hw hbeta hhalf hf hd _ hS _ hQ hSQ hfit =>
      exec_citedRun_bits K x hw hbeta hhalf hf hd hS hQ hSQ hfit }

/-- The repaired Lemma 10 code has the program of `lemma10Code K`. -/
theorem lemma10CodeBits_code (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    (lemma10CodeBits K).code = (lemma10Code K).code :=
  rfl

/-- **The total point filter with the repaired Lemma 10 bound** (`pointFilterCodeOf` with
`lemma10CodeBits K`): a `ShellCoW.PointFilterCode` for the same guarded point filter as
`pointFilterCodeOfCodes`. -/
def pointFilterCodeOfCodesBits (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    ShellCoW.PointFilterCode (guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)) :=
  pointFilterCodeOf hHM hGK hRob MC CLC (lemma10CodeBits K)

set_option maxHeartbeats 2000000 in
/-- **The repair changes only the time bound**: the program of `pointFilterCodeOfCodesBits` is that
of `pointFilterCodeOfCodes` (`rfl`). -/
theorem pointFilterCodeOfCodesBits_code (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    (pointFilterCodeOfCodesBits hHM hGK hRob MC CLC K).code =
      (pointFilterCodeOfCodes hHM hGK hRob MC CLC K).code :=
  rfl

/-- The time of the repaired point filter: `ttime` with the repaired Lemma 10 code. -/
theorem pointFilterCodeOfCodesBits_time (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    (pointFilterCodeOfCodesBits hHM hGK hRob MC CLC K).time = ttime MC CLC (lemma10CodeBits K) :=
  rfl

end Repair

end SingleExponentialLIP.WordRAM.PointFilterClosed

/-! ### The repair of the guard's charge: `vtime` only under the guard -/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm

section GuardedTime

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
  {L10 : Lemma10Code M P16 O15 O11 O6 OL}

/-- **The instruction bound of the total point filter, charging the point filter under validity
only when the guard holds**: the guard (instructions and cells), `vtime` if `pfGuard G C`, and
`30`. When the guard fails, `tprogram` writes the record `none` (three instructions) after the
guard. Unlike `ttime`, this bound does not evaluate Lemma 10's cost at the generators of a coset
that fails the guard. -/
def ttimeG (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) : ℕ :=
  GuardW.time G C + GuardW.alloc G C +
    (if pfGuard G C then vtime MC CLC L10 w G G' C X Y else 0) + 30

/-- `ttimeG` is at most `ttime`. -/
theorem ttimeG_le_ttime (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) :
    ttimeG MC CLC L10 w G G' C X Y ≤ ttime MC CLC L10 w G G' C X Y := by
  unfold ttimeG ttime
  split_ifs <;> omega

/-- `ttimeG` when the guard fails: the guard and `30`. -/
theorem ttimeG_of_not_guard (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (G' : Matrix (Fin n') (Fin n') ℚ) {C : CosetF n n'} (X : List (Record n))
    (Y : List (Record n')) (hg : ¬ pfGuard G C) :
    ttimeG MC CLC L10 w G G' C X Y = GuardW.time G C + GuardW.alloc G C + 30 := by
  unfold ttimeG
  rw [ite_eq_right hg, Nat.add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The total point filter on the word RAM within `ttimeG`** (`texec` with the bound that charges
`vtime` only under the guard; the proof is that of `texec`). -/
theorem texecG (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448)) {n n' f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hGpd : G.PosDef) (hG : MatAt w x.mem (x.regs pg) G f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y f)
    (hfit : Fits w (f + ttimeG MC CLC L10 w G G' C X Y)) :
    ∃ y, ExecWithin w (tprogram MC CLC L10) x y (ttimeG MC CLC L10 w G G' C X Y) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res)
        ((guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)).run G G' C X Y)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ttimeG MC CLC L10 w G G' C X Y ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have htime : ttimeG MC CLC L10 w G G' C X Y =
      GuardW.time G C + GuardW.alloc G C +
        (if pfGuard G C then vtime MC CLC L10 w G G' C X Y else 0) + 30 := rfl
  unfold tprogram
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ uPg := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 180; omega)
    have n₂ : r ≠ uPc := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 181; omega)
    have n₃ : r ≠ uBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 182; omega)
    have n₄ : r ≠ uHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 183; omega)
    have n₅ : r ≠ uFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 184; omega)
    subst hx₁; wram_simp
  wram_call (GuardW.exec hw (x₁.comap (lowBank MC CLC L10 (k := 194) (by omega))) (G := G)
      (C := C) (f := f)
      (by show x₁.regs uBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs uHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs uFr = f; subst hx₁; wram_simp)
      (by show MatAt w x₁.mem (x₁.regs uPg) G f
          rw [em₁]; subst hx₁; wram_simp; exact hG)
      (by show CosetAt w x₁.mem (x₁.regs uPc) C f
          rw [em₁]; subst hx₁; wram_simp; exact hC)
      (hfit.of_le (by rw [htime]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hlo₂, hhi₂, hmem₂⟩, hout₂⟩
  have hfl₂' : y₂.regs uFlag = if pfGuard G C then 1 else 0 := hfl₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs uFr = v := ⟨_, rfl⟩
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + GuardW.alloc G C := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y2beta : y₂.regs beta = x.regs beta := k₂ beta (by simp)
  have y2half : y₂.regs half = x.regs half := k₂ half (by simp)
  have y2pg : y₂.regs pg = x.regs pg := k₂ pg (by simp)
  have y2pc : y₂.regs pc = x.regs pc := k₂ pc (by simp)
  have y2px : y₂.regs px = x.regs px := k₂ px (by simp)
  have y2py : y₂.regs py = x.regs py := k₂ py (by simp)
  by_cases hg : pfGuard G C
  · have htime' : ttimeG MC CLC L10 w G G' C X Y =
        GuardW.time G C + GuardW.alloc G C + vtime MC CLC L10 w G G' C X Y + 30 := by
      rw [htime, ite_eq_left hg]
    rw [ite_eq_left hg] at hfl₂'
    wram_exec [hfl₂', hF₂]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have m₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by rw [em₃, m₂ c hc]
    have hQpd := posDef_gram_of_pfGuard hGpd hg
    wram_call (vexec (MC := MC) (CLC := CLC) (L10 := L10) hHM hGK hRob hw y₃ (f := F₂) (G := G)
        (G' := G') (C := C) (X := X) (Y := Y)
        (by subst hy₃; wram_simp [y2beta, hbeta])
        (by subst hy₃; wram_simp [y2half, hhalf])
        (by subst hy₃; wram_simp)
        hQpd hg.2
        (by have e : y₃.regs pg = x.regs pg := by subst hy₃; wram_simp [y2pg]
            rw [e]; exact RatVec.matAt_mono (hG.mono_mem m₃) hlo₂')
        (by have e : y₃.regs pc = x.regs pc := by subst hy₃; wram_simp [y2pc]
            rw [e]; exact (hC.mono_mem m₃).mono hlo₂')
        (by have e : y₃.regs px = x.regs px := by subst hy₃; wram_simp [y2px]
            rw [e]; exact (hX.mono_mem m₃).mono hlo₂')
        (by have e : y₃.regs py = x.regs py := by subst hy₃; wram_simp [y2py]
            rw [e]; exact (hY.mono_mem m₃).mono hlo₂')
        (hfit.of_le (by rw [htime']; omega)))
      with y₄ ⟨hout₄, hlo₄, hhi₄, hmem₄, hb₄, hh₄⟩
    refine ⟨by rw [htime']; omega, ?_, by omega, by rw [htime']; omega,
      fun c hc => by rw [hmem₄ c (by omega), m₃ c hc], ?_, ?_⟩
    · rw [guardedPF_run_of_guard _ hg]; exact hout₄
    · rw [hb₄]; subst hy₃; wram_simp [y2beta]
    · rw [hh₄]; subst hy₃; wram_simp [y2half]
  · have htime' : ttimeG MC CLC L10 w G G' C X Y = GuardW.time G C + GuardW.alloc G C + 30 :=
      ttimeG_of_not_guard MC CLC L10 w G' X Y hg
    rw [ite_eq_right hg] at hfl₂'
    wram_exec [hfl₂', hF₂]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (noneRec_exec (MC := MC) (CLC := CLC) (L10 := L10) y₃ (F := F₂)
        (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
        (hfit.of_le (by rw [htime']; omega)))
      with y₄ ⟨hres₄, hm0₄, hfr₄, hmem₄, hk₄⟩
    refine ⟨by rw [htime']; omega, ?_, by rw [hfr₄]; omega, by rw [hfr₄, htime']; omega,
      fun c hc => by rw [hmem₄ c (by omega), em₃, m₂ c hc], ?_, ?_⟩
    · rw [guardedPF_run_of_not_guard _ hg, hres₄, hfr₄]
      exact ⟨le_rfl, hm0₄⟩
    · rw [hk₄ beta (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))]
      subst hy₃; wram_simp [y2beta]
    · rw [hk₄ half (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))]
      subst hy₃; wram_simp [y2half]

/-- **Corollary 1 on the word RAM with the guarded charge** (`pointFilterCodeOf` with the bound
`ttimeG`): the same program `tprogram MC CLC L10`, total contract for the guarded point filter. -/
def pointFilterCodeOfG (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    ShellCoW.PointFilterCode (guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)) where
  r := L10.r + JTransW.bk MC CLC + MC.r + 448
  code := tprogram MC CLC L10
  pg := pg
  pg' := pg'
  pc := pc
  px := px
  py := py
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup_pf
  time := ttimeG MC CLC L10
  exec := by
    intro w x n n' f G G' C X Y hw hbeta hhalf hf hGpd _ hpg _ hpc hpx hpy hfit
    obtain ⟨y, hy, hout, hlo, hhi, hmem, hb, hh⟩ :=
      texecG hHM hGK hRob hw x hbeta hhalf hf hGpd hpg hpc hpx hpy hfit
    refine ⟨y, hy, hout, hlo, hhi, hmem, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hb
    · exact hh

/-- The program of `pointFilterCodeOfG` is `tprogram` (`rfl`), as for `pointFilterCodeOf`. -/
theorem pointFilterCodeOfG_code (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    (pointFilterCodeOfG hHM hGK hRob MC CLC L10).code =
      (pointFilterCodeOf hHM hGK hRob MC CLC L10).code :=
  rfl

end GuardedTime

end PointFilterW

end SingleExponentialLIP.WordRAM

/-! ### The repaired point filter -/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm PointFilterW

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- **The repaired point filter** (both repairs): `pointFilterCodeOfG` with the Lemma 10 code
`lemma10CodeBits K`, for the guarded point filter of `pointFilterCodeOfCodes`. Its time is
`ttimeG MC CLC (lemma10CodeBits K)`. -/
def pointFilterCodeFixed (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    ShellCoW.PointFilterCode (guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)) :=
  pointFilterCodeOfG hHM hGK hRob MC CLC (lemma10CodeBits K)

set_option maxHeartbeats 2000000 in
/-- **Both repairs change only the time bound**: the program of `pointFilterCodeFixed` is that of
`pointFilterCodeOfCodes` (`rfl`). -/
theorem pointFilterCodeFixed_code (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    (pointFilterCodeFixed hHM hGK hRob MC CLC K).code =
      (pointFilterCodeOfCodes hHM hGK hRob MC CLC K).code :=
  rfl

/-- The time of the repaired point filter. -/
theorem pointFilterCodeFixed_time (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    (pointFilterCodeFixed hHM hGK hRob MC CLC K).time = ttimeG MC CLC (lemma10CodeBits K) :=
  rfl

end SingleExponentialLIP.WordRAM.PointFilterClosed
