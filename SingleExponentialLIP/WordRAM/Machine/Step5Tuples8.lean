import SingleExponentialLIP.WordRAM.Machine.Step5Tuples7

/-!
# Step 5 of `Shell_D`: the coset of the pivot line on the word RAM

The first piece of the coset `M_{z,z'}` of Step 5 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, Eq. (16)) is the coset of the pivot line
`z ↦ z'` (`pairCosetF`, `Algorithm/Step5F.lean`): the zero-space map for `z = z' = 0`, `none` for
`z = 0 ≠ z'`, and for `z ≠ 0` the rank-one coset `lineCosetF z z'` when the squared norms agree
(`none` otherwise). This file implements it exactly: `PairCosetW.program` and `PairCosetW.exec`,
from the zero tests of the two vectors (the loop `BaseCosetsW.CenterExtendW.zeroLoop`), the forms
`form G z z`, `form G' z' z'` (`Form`), their comparison (`RatEqW`), and the records of
`ZeroCosetW` and `LineCosetW`.

No numbered statement of the paper is proved here; the definitions of Level F are unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

namespace PairCosetW

/-- Bank register `BaseCosetsW.CenterExtendW.po`. -/
abbrev zPo : Fin 187 := 1
/-- Bank register `BaseCosetsW.CenterExtendW.z`. -/
abbrev zZ : Fin 187 := 5
/-- Bank register `BaseCosetsW.CenterExtendW.i`. -/
abbrev zI : Fin 187 := 6
/-- Bank register `BaseCosetsW.CenterExtendW.one`. -/
abbrev zOne : Fin 187 := 9
/-- Bank register `BaseCosetsW.CenterExtendW.zero`. -/
abbrev zZero : Fin 187 := 10
/-- Bank register `BaseCosetsW.CenterExtendW.nn`. -/
abbrev zNn : Fin 187 := 13
/-- Bank register `Form.pg`. -/
abbrev fPg : Fin 187 := 103
/-- Bank register `Form.px`. -/
abbrev fPx : Fin 187 := 104
/-- Bank register `Form.py`. -/
abbrev fPy : Fin 187 := 105
/-- Bank register `Form.beta`. -/
abbrev fBeta : Fin 187 := 106
/-- Bank register `Form.half`. -/
abbrev fHalf : Fin 187 := 107
/-- Bank register `Form.frontier`. -/
abbrev fFrontier : Fin 187 := 108
/-- Bank register `Form.res`. -/
abbrev fRes : Fin 187 := 109
/-- Bank register `RatEqW.pa`. -/
abbrev ePa : Fin 187 := 18
/-- Bank register `RatEqW.pb`. -/
abbrev ePb : Fin 187 := 19
/-- Bank register `RatEqW.flag`. -/
abbrev eFlag : Fin 187 := 20
/-- Bank register `ZeroCosetW.nn` (also `LineCosetW.po`). -/
abbrev cA : Fin 187 := 0
/-- Bank register `ZeroCosetW.nn2` (also `LineCosetW.po2`). -/
abbrev cB : Fin 187 := 1
/-- Bank register `ZeroCosetW.frontier` (also `LineCosetW.frontier`). -/
abbrev cFrontier : Fin 187 := 2
/-- Bank register `ZeroCosetW.res` (also `LineCosetW.res`). -/
abbrev cRes : Fin 187 := 3
/-- Input: the vector `z` (`VecAt`; preserved). -/
abbrev pz : Fin 187 := 113
/-- Input: the vector `z'` (`VecAt`; preserved). -/
abbrev pz2 : Fin 187 := 114
/-- Input: `G` (`MatAt`; preserved). -/
abbrev pg : Fin 187 := 115
/-- Input: `G'` (`MatAt`; preserved). -/
abbrev pg2 : Fin 187 := 116
/-- The radix (preserved). -/
abbrev beta : Fin 187 := 117
/-- `w / 2` (preserved). -/
abbrev half : Fin 187 := 118
/-- The frontier. -/
abbrev frontier : Fin 187 := 119
/-- Output: the optional coset (`OptCosetAt`). -/
abbrev res : Fin 187 := 120
/-- Constant one. -/
abbrev one : Fin 187 := 121
/-- Constant zero. -/
abbrev zero : Fin 187 := 122
/-- Constant two. -/
abbrev two : Fin 187 := 123
/-- `z = 0`. -/
abbrev fz : Fin 187 := 124
/-- `z' = 0`. -/
abbrev fz2 : Fin 187 := 125
/-- `form G z z`. -/
abbrev q1 : Fin 187 := 126
/-- `form G' z' z'`. -/
abbrev q2 : Fin 187 := 127
/-- The comparison of the forms. -/
abbrev fl : Fin 187 := 128
/-- The coset. -/
abbrev c : Fin 187 := 129
/-- Scratch. -/
abbrev t : Fin 187 := 130

/-! ### The zero test of a vector -/

/-- **The zero test loop** on the word RAM: from `i = 0` and `z = 1`, the flag `z` of `o = 0`. -/
theorem zeroLoop_exec {w : ℕ} (y₀ : Data 38) {P f : ℕ} {o : Vec n}
    (hpo : y₀.regs BaseCosetsW.CenterExtendW.po = P) (hone : y₀.regs BaseCosetsW.CenterExtendW.one = 1)
    (hzero : y₀.regs BaseCosetsW.CenterExtendW.zero = 0) (hi : y₀.regs BaseCosetsW.CenterExtendW.i = 0)
    (hz : y₀.regs BaseCosetsW.CenterExtendW.z = 1) (hnn : y₀.regs BaseCosetsW.CenterExtendW.nn = n)
    (ho : VecAt w y₀.mem P o f) (hfit : Fits w f) :
    ∃ y, ExecWithin w BaseCosetsW.CenterExtendW.zeroLoop y₀ y (n * 12 + 2) ∧
      y.regs BaseCosetsW.CenterExtendW.z = (if o = 0 then 1 else 0) ∧ y.mem = y₀.mem ∧
      ∀ q : Fin 38, q ≠ BaseCosetsW.CenterExtendW.t → q ≠ BaseCosetsW.CenterExtendW.z → q ≠ BaseCosetsW.CenterExtendW.i →
        y.regs q = y₀.regs q := by
  obtain ⟨y, hrun, ⟨k₁, hm₁, hz₁⟩, -⟩ := ExecWithin.loop_count (index := BaseCosetsW.CenterExtendW.i)
    (limit := BaseCosetsW.CenterExtendW.nn) (N := n) (T := 10) (body := BaseCosetsW.CenterExtendW.zeroBody) (x := y₀)
    (BaseCosetsW.CenterExtendW.ZInv y₀ o)
    (fun z hz' => by rw [hz'.1 BaseCosetsW.CenterExtendW.nn (by decide) (by decide) (by decide), hnn])
    (BaseCosetsW.CenterExtendW.zeroBody_exec y₀ hpo hone hzero ho hfit) (by rw [hi]; omega)
    (by
      rw [hi]
      exact ⟨fun _ _ _ _ => rfl, rfl, by
        rw [hz, ite_eq_left fun l hl => absurd hl (Nat.not_lt_zero _)]⟩)
  rw [hi, Nat.sub_zero] at hrun
  refine ⟨y, hrun.mono (by omega), ?_, hm₁, k₁⟩
  rw [hz₁]
  have hiff : (∀ l : Fin n, (l : ℕ) < n → o l = 0) ↔ o = 0 :=
    ⟨fun h => funext fun l => h l l.isLt, fun h l _ => by rw [h]; rfl⟩
  by_cases h0 : o = 0
  · rw [ite_eq_left (hiff.2 h0), ite_eq_left h0]
  · rw [ite_eq_right fun h => h0 (hiff.1 h), ite_eq_right h0]

/-- **The zero test** of the vector at `pin`, into `out`. -/
def ztest (pin out : Fin 187) : Code .standard 187 :=
  .seq (.op (.copy zPo pin)) <| .seq (.op (.copy zOne one)) <| .seq (.op (.copy zZero zero)) <|
  .seq (.op (.copy zZ one)) <| .seq (.op (.copy zI zero)) <| .seq (.op (.load zNn pin)) <|
  .seq (BaseCosetsW.CenterExtendW.zeroLoop.rename (natBank (by norm_num))) <|
  .op (.copy out zZ)

set_option maxHeartbeats 4000000 in
/-- **The zero test on the word RAM.** -/
theorem ztest_exec (pin out : Fin 187) (hin : 113 ≤ pin.val) (hout : 113 ≤ out.val)
    {w : ℕ} (x : Data 187) {o : Vec n} {f : ℕ}
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (ho : VecAt w x.mem (x.regs pin) o f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w (ztest pin out) x y (n * 12 + 10) ∧ y.regs out = (if o = 0 then 1 else 0) ∧
      y.mem = x.mem ∧ ∀ q : Fin 187, 113 ≤ q.val → q ≠ out → y.regs q = x.regs q := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hP] at ho
  have hn : x.mem P = n := ho.2.1
  have i₁ : pin ≠ zPo := Fin.ne_of_val_ne (by simp; omega)
  have i₂ : pin ≠ zOne := Fin.ne_of_val_ne (by simp; omega)
  have i₃ : pin ≠ zZero := Fin.ne_of_val_ne (by simp; omega)
  have i₄ : pin ≠ zZ := Fin.ne_of_val_ne (by simp; omega)
  have i₅ : pin ≠ zI := Fin.ne_of_val_ne (by simp; omega)
  have i₆ : out ≠ zZ := Fin.ne_of_val_ne (by simp; omega)
  unfold ztest
  wram_exec [hP, hone, hzero, hn]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs zPo = P := by subst hx₁; wram_simp
  have a₂ : x₁.regs zOne = 1 := by subst hx₁; wram_simp
  have a₃ : x₁.regs zZero = 0 := by subst hx₁; wram_simp
  have a₄ : x₁.regs zZ = 1 := by subst hx₁; wram_simp
  have a₅ : x₁.regs zI = 0 := by subst hx₁; wram_simp
  have a₆ : x₁.regs zNn = n := by subst hx₁; wram_simp [hn]
  have g₁ : ∀ q : Fin 187, 113 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ zPo := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ zOne := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ zZero := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ zZ := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ zI := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ zNn := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  clear hx₁
  wram_call (zeroLoop_exec (x₁.comap (natBank (k := 38) (n := 187) (by norm_num))) (P := P)
      (f := f) (o := o) a₁ a₂ a₃ a₅ a₄ a₆ (by show VecAt w x₁.mem P o f; rw [em₁]; exact ho)
      hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hz₁, hm₁, -⟩, hout₁⟩
  have hz₁' : y₁.regs zZ = if o = 0 then 1 else 0 := hz₁
  have hm₁' : y₁.mem = x.mem := hm₁.trans em₁
  have hfr₁ : ∀ q : Fin 187, 113 ≤ q.val → y₁.regs q = x.regs q := fun q hq =>
    (hout₁ q (natBank_ne _ (by omega))).trans (g₁ q hq)
  wram_exec [hz₁']
  refine ⟨by wram_simp, by wram_simp; exact hm₁', fun q hq h => by wram_simp; exact hfr₁ q hq⟩

/-! ### The forms and their comparison -/

/-- **The squared norms** `form G z z`, `form G' z' z'` (`Form`) and their comparison
(`RatEqW`), into `fl`. -/
def forms : Code .standard 187 :=
  .seq (.op (.copy fPg pg)) <| .seq (.op (.copy fPx pz)) <| .seq (.op (.copy fPy pz)) <|
  .seq (.op (.copy fBeta beta)) <| .seq (.op (.copy fHalf half)) <|
  .seq (.op (.copy fFrontier frontier)) <|
  .seq (Form.program.rename (natBank (by norm_num))) <| .seq (.op (.copy q1 fRes)) <|
  .seq (.op (.copy frontier fFrontier)) <|
  .seq (.op (.copy fPg pg2)) <| .seq (.op (.copy fPx pz2)) <| .seq (.op (.copy fPy pz2)) <|
  .seq (.op (.copy fBeta beta)) <| .seq (.op (.copy fHalf half)) <|
  .seq (.op (.copy fFrontier frontier)) <|
  .seq (Form.program.rename (natBank (by norm_num))) <| .seq (.op (.copy q2 fRes)) <|
  .seq (.op (.copy frontier fFrontier)) <|
  .seq (.op (.copy ePa q1)) <| .seq (.op (.copy ePb q2)) <|
  .seq (RatEqW.program.rename (natBank (by norm_num))) <| .op (.copy fl eFlag)

/-- The instruction bound of `forms`. -/
def formsTime (w β ℓ : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (z : Vec n) (z' : Vec n') : ℕ :=
  Form.time n β ℓ + Form.time n' β ℓ +
    RatEqW.time (ratDigits w (form G z z)) (ratDigits w (form G' z' z')) + 30

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The squared norms and their comparison on the word RAM** (`forms`). -/
theorem forms_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 187) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {z : Vec n} {z' : Vec n'} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hz : VecAt w x.mem (x.regs pz) z f) (hz2 : VecAt w x.mem (x.regs pz2) z' f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hzb : ∀ i, ratBits (z i) ≤ β) (hzd : ∀ i, ratDigits w (z i) ≤ ℓ)
    (hz'b : ∀ i, ratBits (z' i) ≤ β) (hz'd : ∀ i, ratDigits w (z' i) ≤ ℓ)
    (hfit : Fits w (f + Form.alloc n β ℓ + Form.alloc n' β ℓ)) :
    ∃ y, ExecWithin w forms x y (formsTime w β ℓ G G' z z') ∧
      y.regs fl = (if form G z z = form G' z' z' then 1 else 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Form.alloc n β ℓ + Form.alloc n' β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 187, 113 ≤ q.val → q ≠ q1 → q ≠ q2 → q ≠ fl → q ≠ frontier →
        y.regs q = x.regs q := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  obtain ⟨PZ2, hPZ2⟩ : ∃ p, x.regs pz2 = p := ⟨_, rfl⟩
  rw [hPG] at hpg
  rw [hPG2] at hpg2
  rw [hPZ] at hz
  rw [hPZ2] at hz2
  unfold forms
  wram_exec [hPG, hPZ, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 187, 113 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ fPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ fPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ fPy := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ fBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ fHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ fFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (Form.exec hw (x₁.comap (natBank (k := 113) (n := 187) (by norm_num)))
      (G := G) (u := z) (v := z) (f := f) (β := β) (ℓ := ℓ)
      (by show x₁.regs fBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs fHalf = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs fFrontier = f; subst hx₁; wram_simp)
      (by show MatAt w x₁.mem (x₁.regs fPg) G f; rw [em₁]; subst hx₁; wram_simp; exact hpg)
      (by show VecAt w x₁.mem (x₁.regs fPx) z f; rw [em₁]; subst hx₁; wram_simp; exact hz)
      (by show VecAt w x₁.mem (x₁.regs fPy) z f; rw [em₁]; subst hx₁; wram_simp; exact hz)
      hGb hGd hzb hzd hzb hzd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hQ₁, -, -, hfr₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  clear hx₁
  have hres₁' : y₁.regs fRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs fFrontier = v := ⟨_, rfl⟩
  have hfr₁' : F₁ ≤ f + Form.alloc n β ℓ := hF₁ ▸ hfr₁
  have hQ₁' : RatAt w y₁.mem f (form G z z) F₁ := hF₁ ▸ hQ₁
  have hfF₁ : f ≤ F₁ := by have := hQ₁'.1; omega
  have o₁ : ∀ q : Fin 187, 113 ≤ q.val → y₁.regs q = x.regs q := fun q hq =>
    (hout₁ q (natBank_ne _ (by omega))).trans (g₁ q hq)
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pg2 : y₁.regs pg2 = PG2 := by rw [o₁ pg2 (by decide), hPG2]
  have y₁pz2 : y₁.regs pz2 = PZ2 := by rw [o₁ pz2 (by decide), hPZ2]
  have y₁beta : y₁.regs beta = radix w := by rw [o₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [o₁ half (by decide), hhalf]
  wram_exec [hres₁', hF₁, y₁pg2, y₁pz2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂q1 : x₂.regs q1 = f := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 187, 113 ≤ q.val → q ≠ q1 → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ fPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ fPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ fPy := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ fBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ fHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ fFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  wram_call (Form.exec hw (x₂.comap (natBank (k := 113) (n := 187) (by norm_num)))
      (G := G') (u := z') (v := z') (f := F₁) (β := β) (ℓ := ℓ)
      (by show x₂.regs fBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs fHalf = w / 2; subst hx₂; wram_simp)
      (by show x₂.regs fFrontier = F₁; subst hx₂; wram_simp)
      (by show MatAt w x₂.mem (x₂.regs fPg) G' F₁; rw [em₂]; subst hx₂; wram_simp
          exact RatVec.matAt_mono (hpg2.mono_mem m₁) hfF₁)
      (by show VecAt w x₂.mem (x₂.regs fPx) z' F₁; rw [em₂]; subst hx₂; wram_simp
          exact VecAt.mono (hz2.mono_mem m₁) hfF₁)
      (by show VecAt w x₂.mem (x₂.regs fPy) z' F₁; rw [em₂]; subst hx₂; wram_simp
          exact VecAt.mono (hz2.mono_mem m₁) hfF₁)
      hG'b hG'd hz'b hz'd hz'b hz'd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hQ₂, -, -, hfr₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  clear hx₂
  have hres₂' : y₂.regs fRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs fFrontier = v := ⟨_, rfl⟩
  have hfr₂' : F₂ ≤ F₁ + Form.alloc n' β ℓ := hF₂ ▸ hfr₂
  have hQ₂' : RatAt w y₂.mem F₁ (form G' z' z') F₂ := hF₂ ▸ hQ₂
  have hfF₂ : F₁ ≤ F₂ := by have := hQ₂'.1; omega
  have o₂ : ∀ q : Fin 187, 113 ≤ q.val → q ≠ q1 → q ≠ frontier → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ => (hout₂ q (natBank_ne _ (by omega))).trans (g₂ q hq h₁ h₂)
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂q1 : y₂.regs q1 = f := by
    rw [hout₂ q1 (natBank_ne _ (by decide)), x₂q1]
  wram_exec [hres₂', hF₂, y₂q1]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃fr : x₃.regs frontier = F₂ := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin 187, 113 ≤ q.val → q ≠ q2 → q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ ePa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ ePb := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  wram_call (RatEqW.exec hw (x₃.comap (natBank (k := 24) (n := 187) (by norm_num)))
      (q₁ := form G z z) (q₂ := form G' z' z') (f := F₂)
      (by show RatAt w x₃.mem (x₃.regs ePa) (form G z z) F₂; rw [em₃]; subst hx₃; wram_simp
          exact (hQ₁'.mono_mem fun a ha => m₂ a (by omega)).mono (by omega))
      (by show RatAt w x₃.mem (x₃.regs ePb) (form G' z' z') F₂; rw [em₃]; subst hx₃; wram_simp
          exact hQ₂')
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hfl₃, hmem₃, -, -⟩, hout₃⟩
  clear hx₃
  have hfl₃' : y₃.regs eFlag = if form G z z = form G' z' z' then 1 else 0 := hfl₃
  have o₃ : ∀ q : Fin 187, 113 ≤ q.val → q ≠ q2 → q ≠ frontier → y₃.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => (hout₃ q (natBank_ne _ (by omega))).trans (g₃ q hq h₁ h₂)
  have hm₃ : y₃.mem = y₂.mem := hmem₃.trans em₃
  have y₃fr : y₃.regs frontier = F₂ := by
    rw [hout₃ frontier (natBank_ne _ (by decide)), x₃fr]
  have U : ∀ q : Fin 187, 113 ≤ q.val → q ≠ q1 → q ≠ q2 → q ≠ fl → q ≠ frontier →
      y₃.regs q = x.regs q := fun q hq a₁ a₂ a₃ a₄ => by
    rw [o₃ q hq a₂ a₄, o₂ q hq a₁ a₄, o₁ q hq]
  have mf : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃, m₂ a (by omega), m₁ a ha]
  wram_exec [hfl₃']
  and_intros
  all_goals (first
    | (unfold formsTime; omega)
    | omega
    | (intro a ha; wram_simp; exact mf a ha)
    | (wram_simp; rw [y₃fr]; omega)
    | (intro q hq a₁ a₂ a₃ a₄; wram_simp; exact U q hq a₁ a₂ a₃ a₄)
    | wram_simp)

/-! ### The records -/

/-- **The zero-space map** (`ZeroCosetW`) for the dimensions of the vectors at `pz`, `pz2`; the
coset in `c`. -/
def zcos : Code .standard 187 :=
  .seq (.op (.load cA pz)) <| .seq (.op (.load cB pz2)) <| .seq (.op (.copy cFrontier frontier)) <|
  .seq (BaseCosetsW.ZeroCosetW.program.rename (natBank (by norm_num))) <|
  .seq (.op (.copy c cRes)) <| .op (.copy frontier cFrontier)

set_option maxHeartbeats 4000000 in
/-- The zero-space map on the word RAM. -/
theorem zcos_exec {w : ℕ} (x : Data 187) {z : Vec n} {z' : Vec n'} {f : ℕ}
    (hf : x.regs frontier = f) (hz : VecAt w x.mem (x.regs pz) z f)
    (hz2 : VecAt w x.mem (x.regs pz2) z' f)
    (hfit : Fits w (f + BaseCosetsW.ZeroCosetW.alloc)) :
    ∃ y, ExecWithin w zcos x y (BaseCosetsW.ZeroCosetW.time + 5) ∧
      CosetAt w y.mem (y.regs c) (zeroCosetF n n') (y.regs frontier) ∧
      y.regs frontier = f + BaseCosetsW.ZeroCosetW.alloc ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 187, 113 ≤ q.val → q ≠ c → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  obtain ⟨PZ2, hPZ2⟩ : ∃ p, x.regs pz2 = p := ⟨_, rfl⟩
  rw [hPZ] at hz
  rw [hPZ2] at hz2
  have hn : x.mem PZ = n := hz.2.1
  have hn' : x.mem PZ2 = n' := hz2.2.1
  unfold zcos
  wram_exec [hPZ, hPZ2, hn, hn', hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 187, 113 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ cA := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cB := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (BaseCosetsW.ZeroCosetW.exec (x₁.comap (natBank (k := 8) (n := 187) (by norm_num)))
      (n := n) (n' := n') (f := f)
      (by show x₁.regs cA = n; subst hx₁; wram_simp) (by show x₁.regs cB = n'; subst hx₁; wram_simp)
      (by show x₁.regs cFrontier = f; subst hx₁; wram_simp) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  clear hx₁
  have hres₁' : y₁.regs cRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFrontier = v := ⟨_, rfl⟩
  have hC₁' : CosetAt w y₁.mem f (zeroCosetF n n') F₁ := hF₁ ▸ hC₁
  have hfr₁' : F₁ = f + BaseCosetsW.ZeroCosetW.alloc := hF₁ ▸ hfr₁
  have o₁ : ∀ q : Fin 187, 113 ≤ q.val → y₁.regs q = x.regs q := fun q hq =>
    (hout₁ q (natBank_ne _ (by omega))).trans (g₁ q hq)
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp; exact hC₁', by wram_simp; exact hfr₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq a₁ a₂ => by wram_simp; exact o₁ q hq⟩

/-- **The rank-one coset of the pivot line** (`LineCosetW`) of the vectors at `pz`, `pz2`; the
coset in `c`. -/
def lcos : Code .standard 187 :=
  .seq (.op (.copy cA pz)) <| .seq (.op (.copy cB pz2)) <| .seq (.op (.copy cFrontier frontier)) <|
  .seq (BaseCosetsW.LineCosetW.program.rename (natBank (by norm_num))) <|
  .seq (.op (.copy c cRes)) <| .op (.copy frontier cFrontier)

set_option maxHeartbeats 4000000 in
/-- The rank-one coset on the word RAM. -/
theorem lcos_exec {w : ℕ} (x : Data 187) {z : Vec n} {z' : Vec n'} {f : ℕ}
    (hf : x.regs frontier = f) (hz : VecAt w x.mem (x.regs pz) z f)
    (hz2 : VecAt w x.mem (x.regs pz2) z' f)
    (hfit : Fits w (f + BaseCosetsW.LineCosetW.alloc)) :
    ∃ y, ExecWithin w lcos x y (BaseCosetsW.LineCosetW.time + 5) ∧
      CosetAt w y.mem (y.regs c) (lineCosetF z z') (y.regs frontier) ∧
      y.regs frontier = f + BaseCosetsW.LineCosetW.alloc ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 187, 113 ≤ q.val → q ≠ c → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  obtain ⟨PZ2, hPZ2⟩ : ∃ p, x.regs pz2 = p := ⟨_, rfl⟩
  rw [hPZ] at hz
  rw [hPZ2] at hz2
  unfold lcos
  wram_exec [hPZ, hPZ2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 187, 113 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ cA := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cB := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (BaseCosetsW.LineCosetW.exec (x₁.comap (natBank (k := 9) (n := 187) (by norm_num)))
      (o := z) (o' := z') (f := f)
      (by show VecAt w x₁.mem (x₁.regs cA) z f; rw [em₁]; subst hx₁; wram_simp; exact hz)
      (by show VecAt w x₁.mem (x₁.regs cB) z' f; rw [em₁]; subst hx₁; wram_simp; exact hz2)
      (by show x₁.regs cFrontier = f; subst hx₁; wram_simp) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  clear hx₁
  have hres₁' : y₁.regs cRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFrontier = v := ⟨_, rfl⟩
  have hC₁' : CosetAt w y₁.mem f (lineCosetF z z') F₁ := hF₁ ▸ hC₁
  have hfr₁' : F₁ = f + BaseCosetsW.LineCosetW.alloc := hF₁ ▸ hfr₁
  have o₁ : ∀ q : Fin 187, 113 ≤ q.val → y₁.regs q = x.regs q := fun q hq =>
    (hout₁ q (natBank_ne _ (by omega))).trans (g₁ q hq)
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp; exact hC₁', by wram_simp; exact hfr₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq a₁ a₂ => by wram_simp; exact o₁ q hq⟩

/-! ### The coset of the pivot line -/

/-- **The coset of the pivot line** `pairCosetF G G' z z'`: the zero tests, then the zero-space
map, `none`, or the comparison of the squared norms and the rank-one coset; the record of the
optional coset is written last (`[1, →c]` or `[0, ·]`, address in `res`). -/
def program : Code .standard 187 := ram[
  one ← #1; zero ← #0; two ← #2;
  ⟪ztest pz fz⟫; ⟪ztest pz2 fz2⟫;
  if fz = one then [
    if fz2 = one then [ ⟪zcos⟫; res ← frontier; *res ← one; t ← res + one; *t ← c;
      frontier ← res + two ]
    else [ res ← frontier; *res ← zero; frontier ← res + two ] ]
  else [ ⟪forms⟫;
    if fl = one then [ ⟪lcos⟫; res ← frontier; *res ← one; t ← res + one; *t ← c;
      frontier ← res + two ]
    else [ res ← frontier; *res ← zero; frontier ← res + two ] ] ]

/-- **The instruction bound of `program`** (also a bound on the cells allocated). -/
def time (w β ℓ : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (z : Vec n) (z' : Vec n') : ℕ :=
  n * 12 + n' * 12 + formsTime w β ℓ G G' z z' + Form.alloc n β ℓ + Form.alloc n' β ℓ +
    BaseCosetsW.ZeroCosetW.time + BaseCosetsW.ZeroCosetW.alloc + BaseCosetsW.LineCosetW.time +
    BaseCosetsW.LineCosetW.alloc + 80

set_option maxRecDepth 8000 in
set_option maxHeartbeats 32000000 in
/-- **The coset of the pivot line on the word RAM**: `program` writes `pairCosetF G G' z z'`
(`OptCosetAt`, address in `res`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 187) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {z : Vec n} {z' : Vec n'} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hz : VecAt w x.mem (x.regs pz) z f) (hz2 : VecAt w x.mem (x.regs pz2) z' f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hzb : ∀ i, ratBits (z i) ≤ β) (hzd : ∀ i, ratDigits w (z i) ≤ ℓ)
    (hz'b : ∀ i, ratBits (z' i) ≤ β) (hz'd : ∀ i, ratDigits w (z' i) ≤ ℓ)
    (hfit : Fits w (f + time w β ℓ G G' z z')) :
    ∃ y, ExecWithin w program x y (time w β ℓ G G' z z') ∧
      OptCosetAt w y.mem (y.regs res) (pairCosetF G G' z z') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time w β ℓ G G' z z' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 187, 113 ≤ q.val → q.val < 121 → q ≠ res → q ≠ frontier →
        y.regs q = x.regs q := by
  have hT : time w β ℓ G G' z z' = n * 12 + n' * 12 + formsTime w β ℓ G G' z z' +
      Form.alloc n β ℓ + Form.alloc n' β ℓ + BaseCosetsW.ZeroCosetW.time +
      BaseCosetsW.ZeroCosetW.alloc + BaseCosetsW.LineCosetW.time +
      BaseCosetsW.LineCosetW.alloc + 80 := rfl
  have hf0 : Fits w f := hfit.of_le (by omega)
  have c2 : Fits w 2 := by
    show 2 < 2 ^ w
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e₀ : ∀ q : Fin 187, 113 ≤ q.val → q.val < 121 → x₀.regs q = x.regs q := by
    intro q h₁ h₂
    have n₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ two := Fin.ne_of_val_ne (by simp; omega)
    subst hx₀; wram_simp
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have x₀two : x₀.regs two = 2 := by subst hx₀; wram_simp
  obtain ⟨y₁, hy₁, hfz₁, hm₁, hr₁⟩ := ztest_exec pz fz (by decide) (by decide)
    x₀ (o := z) (f := f) x₀one x₀zero
    (by rw [e₀ pz (by decide) (by decide), em₀]; exact hz) hf0
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  have R₁ : ∀ q : Fin 187, 113 ≤ q.val → q ≠ fz → y₁.regs q = x₀.regs q := hr₁
  obtain ⟨y₂, hy₂, hfz₂, hm₂, hr₂⟩ := ztest_exec pz2 fz2 (by decide) (by decide)
    y₁ (o := z') (f := f)
    (by rw [R₁ one (by decide) (by decide), x₀one]) (by rw [R₁ zero (by decide) (by decide), x₀zero])
    (by rw [R₁ pz2 (by decide) (by decide), e₀ pz2 (by decide) (by decide), hm₁, em₀]; exact hz2)
    hf0
  refine WP.of_execWithin hy₂ ?_
  have R₂ : ∀ q : Fin 187, 113 ≤ q.val → q ≠ fz → q ≠ fz2 → y₂.regs q = x₀.regs q :=
    fun q hq a₁ a₂ => by rw [hr₂ q hq a₂, R₁ q hq a₁]
  have em₂ : y₂.mem = x.mem := by rw [hm₂, hm₁, em₀]
  have y₂fz : y₂.regs fz = (if z = 0 then 1 else 0) := by
    rw [hr₂ fz (by decide) (by decide), hfz₁]
  have y₂one : y₂.regs one = 1 := by rw [R₂ one (by decide) (by decide) (by decide), x₀one]
  have y₂zero : y₂.regs zero = 0 := by rw [R₂ zero (by decide) (by decide) (by decide), x₀zero]
  have y₂two : y₂.regs two = 2 := by rw [R₂ two (by decide) (by decide) (by decide), x₀two]
  have y₂fr : y₂.regs frontier = f := by
    rw [R₂ frontier (by decide) (by decide) (by decide), e₀ frontier (by decide) (by decide), hf]
  have U₂ : ∀ q : Fin 187, 113 ≤ q.val → q.val < 121 → y₂.regs q = x.regs q := fun q h₁ h₂ => by
    rw [R₂ q h₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      e₀ q h₁ h₂]
  by_cases h0 : z = 0
  · rw [ite_eq_left h0] at y₂fz
    have hpc : pairCosetF G G' z z' = if z' = 0 then some (zeroCosetF n n') else none := by
      unfold pairCosetF; rw [ite_eq_left h0]
    by_cases h0' : z' = 0
    · rw [ite_eq_left h0'] at hfz₂
      rw [ite_eq_left h0'] at hpc
      wram_exec [y₂fz, hfz₂, y₂one]
      refine WP.name fun x₃ hx₃ => ?_
      have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
      have e₃ : x₃ = y₂ := by subst hx₃; rfl
      subst e₃
      obtain ⟨y₃, hy₃, hC₃, hF₃, hm₃, hr₃⟩ := zcos_exec x₃ (z := z) (z' := z') (f := f) y₂fr
        (by rw [U₂ pz (by decide) (by decide), em₂]; exact hz)
        (by rw [U₂ pz2 (by decide) (by decide), em₂]; exact hz2) (hfit.of_le (by omega))
      refine WP.of_execWithin hy₃ ?_
      have y₃one : y₃.regs one = 1 := by rw [hr₃ one (by decide) (by decide) (by decide), y₂one]
      have y₃two : y₃.regs two = 2 := by rw [hr₃ two (by decide) (by decide) (by decide), y₂two]
      have c3 : Fits w (f + BaseCosetsW.ZeroCosetW.alloc + 2) := hfit.of_le (by omega)
      wram_exec [y₃one, y₃two, hF₃]
      and_intros
      all_goals try (first
        | omega
        | (intro a ha; wram_simp; rw [hm₃ a ha, em₂])
        | (intro q hq₁ hq₂ a₁ a₂
           have n₁ : q ≠ t := Fin.ne_of_val_ne (by simp; omega)
           have n₂ : q ≠ c := Fin.ne_of_val_ne (by simp; omega)
           wram_simp; rw [hr₃ q hq₁ n₂ a₂, U₂ q hq₁ hq₂])
        | (wram_simp; omega))
      wram_simp
      rw [hpc]
      refine ⟨by omega, by simp, ?_⟩
      rw [Function.update_self]
      exact (hC₃.mono_mem fun a ha => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono (by omega)
    · rw [ite_eq_right h0'] at hfz₂
      rw [ite_eq_right h0'] at hpc
      have h01 : (0 : ℕ) ≠ 1 := by omega
      have c3 : Fits w (f + 2) := hfit.of_le (by omega)
      wram_exec [y₂fz, hfz₂, y₂one, y₂zero, y₂two, y₂fr, h01]
      and_intros
      all_goals try (first
        | omega
        | (intro a ha; wram_simp; rw [em₂])
        | (intro q hq₁ hq₂ a₁ a₂; wram_simp; exact U₂ q hq₁ hq₂)
        | (wram_simp; omega))
      wram_simp
      rw [hpc]
      exact ⟨by omega, by simp⟩
  · rw [ite_eq_right h0] at y₂fz
    have hpc : pairCosetF G G' z z' =
        if form G z z = form G' z' z' then some (lineCosetF z z') else none := by
      unfold pairCosetF; rw [ite_eq_right h0]
      by_cases he : form G z z = form G' z' z'
      · rw [ite_eq_left he.symm, ite_eq_left he]
      · rw [ite_eq_right fun h => he h.symm, ite_eq_right he]
    have h01 : (0 : ℕ) ≠ 1 := by omega
    wram_exec [y₂fz, y₂one, h01]
    refine WP.name fun x₃ hx₃ => ?_
    have e₃ : x₃ = y₂ := by subst hx₃; rfl
    subst e₃
    obtain ⟨y₃, hy₃, hfl₃, hF0₃, hF1₃, hm₃, hr₃⟩ := forms_exec hw x₃ (G := G) (G' := G') (z := z)
      (z' := z') (f := f) (β := β) (ℓ := ℓ)
      (by rw [U₂ beta (by decide) (by decide), hbeta]) (by rw [U₂ half (by decide) (by decide), hhalf])
      y₂fr (by rw [U₂ pg (by decide) (by decide), em₂]; exact hpg)
      (by rw [U₂ pg2 (by decide) (by decide), em₂]; exact hpg2)
      (by rw [U₂ pz (by decide) (by decide), em₂]; exact hz)
      (by rw [U₂ pz2 (by decide) (by decide), em₂]; exact hz2)
      hGb hGd hG'b hG'd hzb hzd hz'b hz'd (hfit.of_le (by omega))
    refine WP.of_execWithin hy₃ ?_
    obtain ⟨F₃, hF₃r⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
    rw [hF₃r] at hF0₃ hF1₃
    have R₃ : ∀ q : Fin 187, 113 ≤ q.val → q.val < 121 → q ≠ frontier → y₃.regs q = x.regs q :=
      fun q h₁ h₂ h₃ => by
        rw [hr₃ q h₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)) h₃, U₂ q h₁ h₂]
    have y₃one : y₃.regs one = 1 := by
      rw [hr₃ one (by decide) (by decide) (by decide) (by decide) (by decide), y₂one]
    have y₃zero : y₃.regs zero = 0 := by
      rw [hr₃ zero (by decide) (by decide) (by decide) (by decide) (by decide), y₂zero]
    have y₃two : y₃.regs two = 2 := by
      rw [hr₃ two (by decide) (by decide) (by decide) (by decide) (by decide), y₂two]
    have mf₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [hm₃ a ha, em₂]
    by_cases he : form G z z = form G' z' z'
    · rw [ite_eq_left he] at hfl₃ hpc
      wram_exec [hfl₃, y₃one]
      refine WP.name fun x₄ hx₄ => ?_
      have e₄ : x₄ = y₃ := by subst hx₄; rfl
      subst e₄
      obtain ⟨y₄, hy₄, hC₄, hF₄, hm₄, hr₄⟩ := lcos_exec x₄ (z := z) (z' := z') (f := F₃) hF₃r
        (by rw [R₃ pz (by decide) (by decide) (by decide)]
            exact VecAt.mono (hz.mono_mem mf₃) hF0₃)
        (by rw [R₃ pz2 (by decide) (by decide) (by decide)]
            exact VecAt.mono (hz2.mono_mem mf₃) hF0₃) (hfit.of_le (by omega))
      refine WP.of_execWithin hy₄ ?_
      have y₄one : y₄.regs one = 1 := by rw [hr₄ one (by decide) (by decide) (by decide), y₃one]
      have y₄two : y₄.regs two = 2 := by rw [hr₄ two (by decide) (by decide) (by decide), y₃two]
      have c3 : Fits w (F₃ + BaseCosetsW.LineCosetW.alloc + 2) := hfit.of_le (by omega)
      wram_exec [y₄one, y₄two, hF₄]
      and_intros
      all_goals try (first
        | omega
        | (intro a ha; wram_simp; rw [hm₄ a (by omega), mf₃ a ha])
        | (intro q hq₁ hq₂ a₁ a₂
           have n₁ : q ≠ t := Fin.ne_of_val_ne (by simp; omega)
           have n₂ : q ≠ c := Fin.ne_of_val_ne (by simp; omega)
           wram_simp; rw [hr₄ q hq₁ n₂ a₂, R₃ q hq₁ hq₂ a₂])
        | (wram_simp; omega))
      wram_simp
      rw [hpc]
      refine ⟨by omega, by simp, ?_⟩
      rw [Function.update_self]
      exact (hC₄.mono_mem fun a ha => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono (by omega)
    · rw [ite_eq_right he] at hfl₃ hpc
      have c3 : Fits w (F₃ + 2) := hfit.of_le (by omega)
      wram_exec [hfl₃, y₃one, y₃zero, y₃two, hF₃r, h01]
      and_intros
      all_goals try (first
        | omega
        | (intro a ha; wram_simp; exact mf₃ a ha)
        | (intro q hq₁ hq₂ a₁ a₂; wram_simp; exact R₃ q hq₁ hq₂ a₂)
        | (wram_simp; omega))
      wram_simp
      rw [hpc]
      exact ⟨by omega, by simp⟩

end PairCosetW

end Step5TuplesW

end SingleExponentialLIP.WordRAM
