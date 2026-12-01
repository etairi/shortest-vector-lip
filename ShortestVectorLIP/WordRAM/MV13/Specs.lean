import ShortestVectorLIP.WordRAM.MV13.Basic
import ShortestVectorLIP.MV13.Bounds

/-!
# [MV13] on the word RAM, IV: the contracts of `CVPP` and `VFilter`

The word-RAM implementation of the Voronoi cell algorithm of Micciancio–Voulgaris
(`ShortestVectorLIP.MV13.mv13Run`) calls two routines built in their own modules: `CVPP`
(Algorithm 1, `WordRAM/MV13/CvppW.lean`) and `VFilter` (Algorithm 3,
`WordRAM/MV13/VFilterW.lean`). This module states their contracts as structures, so that the
programs calling them can be written and verified against the contracts; the final program
instantiates them with the concrete codes (`WordRAM/MV13/Code.lean`), so it is one fixed program.
It proves no numbered lemma of the paper.

* `CvppSpec`: a program of `200` registers computing `MV13.cvppZ r W t` from a list of records
  of `W` (`VNListAt`), the target `t` (`PVecAt`), the integer `0`, the zero vector, `m`, `2 ^ r`,
  the radix and `w / 2`, for the relevant vectors `W` of a lattice of rank `r`; its time bound
  `time m |W| 2^r b` for squared norms below `2 ^ b`, monotone, with a closed form.
* `VFilterSpec`: a program of `160` registers computing `MV13.vFilterZ U` (a list of records and
  its length) from a list of records of `U`; its time bound `time m |U| b`, monotone, with a closed
  form.

Each comes with its contract on renamed registers (`exec_rename`).
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

/-! ### `CVPP` -/

/-- `CVPP` input: the list `W` of records. -/
abbrev cvPw : Fin 200 := 180
/-- `CVPP` input: `|W|`. -/
abbrev cvNw : Fin 200 := 181
/-- `CVPP` input: the target `t`. -/
abbrev cvPt : Fin 200 := 182
/-- `CVPP` input: the integer `0`. -/
abbrev cvPz : Fin 200 := 183
/-- `CVPP` input: the zero vector. -/
abbrev cvPzv : Fin 200 := 184
/-- `CVPP` input: the length `m` of the vectors. -/
abbrev cvLen : Fin 200 := 185
/-- `CVPP` input: the fuel `2 ^ r` of `CVPP2`. -/
abbrev cvPow : Fin 200 := 186
/-- `CVPP`: the radix. -/
abbrev cvBeta : Fin 200 := 187
/-- `CVPP`: `w / 2`. -/
abbrev cvHalf : Fin 200 := 188
/-- `CVPP`: the frontier. -/
abbrev cvFrontier : Fin 200 := 189
/-- `CVPP` output: the vector `cvppZ r W t`. -/
abbrev cvRes : Fin 200 := 190

/-- **The contract of `CVPP`** ([MV13, Algorithm 1, Theorem 4.2]) on the word RAM: a program of
`200` registers that computes `MV13.cvppZ r W t` exactly for the list `W` of relevant vectors of a
lattice of rank `r`, within `time m |W| 2^r b` instructions (also the cell bound) when the squared
norms of `t` and of the vectors of `W` are below `2 ^ b`. -/
structure CvppSpec where
  /-- The program. -/
  program : Code .standard 200
  /-- The instruction bound. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {m N P b m' N' P' b' : ℕ}, m ≤ m' → N ≤ N' → P ≤ P' → b ≤ b' →
    time m N P b ≤ time m' N' P' b'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of the closed form. -/
  e : ℕ
  /-- The closed form. -/
  time_le : ∀ m N P b : ℕ, time m N P b ≤ C * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ e
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 200) {m r F b Pw Pt Pz Pzv : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t : Fin m → ℤ},
    LinearIndependent ℤ B →
    (∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B))) →
    x.regs cvBeta = radix w → x.regs cvHalf = w / 2 → x.regs cvFrontier = F →
    x.regs cvPw = Pw → x.regs cvNw = W.length → x.regs cvPt = Pt → x.regs cvPz = Pz →
    x.regs cvPzv = Pzv → x.regs cvLen = m → x.regs cvPow = 2 ^ r →
    VNListAt w x.mem Pw W F → PVecAt w x.mem Pt t F → IntAt w x.mem Pz 0 F →
    PVecAt w x.mem Pzv (0 : Fin m → ℤ) F → t ⬝ᵥ t < 2 ^ b → (∀ v ∈ W, v ⬝ᵥ v < 2 ^ b) →
    Fits w (F + time m W.length (2 ^ r) b) →
    ∃ y, ExecWithin w program x y (time m W.length (2 ^ r) b) ∧
      PVecAt w y.mem (y.regs cvRes) (MV13.cvppZ r W t) (y.regs cvFrontier) ∧
      F ≤ y.regs cvFrontier ∧ y.regs cvFrontier ≤ F + time m W.length (2 ^ r) b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs cvBeta = radix w ∧ y.regs cvHalf = w / 2 ∧
      y.regs cvPw = Pw ∧ y.regs cvNw = W.length ∧ y.regs cvPt = Pt ∧ y.regs cvPz = Pz ∧
      y.regs cvPzv = Pzv ∧ y.regs cvLen = m ∧ y.regs cvPow = 2 ^ r

/-- `CvppSpec.exec` on renamed registers. -/
theorem CvppSpec.exec_rename (S : CvppSpec) {r' w : ℕ} (g : Fin 200 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {m r F b Pw Pt Pz Pzv : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t : Fin m → ℤ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hbeta : x.regs (g cvBeta) = radix w) (hhalf : x.regs (g cvHalf) = w / 2)
    (hf : x.regs (g cvFrontier) = F) (hpw : x.regs (g cvPw) = Pw)
    (hnw : x.regs (g cvNw) = W.length) (hpt : x.regs (g cvPt) = Pt)
    (hpz : x.regs (g cvPz) = Pz) (hpzv : x.regs (g cvPzv) = Pzv) (hlen : x.regs (g cvLen) = m)
    (hpow : x.regs (g cvPow) = 2 ^ r)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hz : IntAt w x.mem Pz 0 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (htb : t ⬝ᵥ t < 2 ^ b)
    (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b) (hfit : Fits w (F + S.time m W.length (2 ^ r) b)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time m W.length (2 ^ r) b) ∧
      PVecAt w y.mem (y.regs (g cvRes)) (MV13.cvppZ r W t) (y.regs (g cvFrontier)) ∧
      F ≤ y.regs (g cvFrontier) ∧ y.regs (g cvFrontier) ≤ F + S.time m W.length (2 ^ r) b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g cvBeta) = radix w ∧
      y.regs (g cvHalf) = w / 2 ∧ y.regs (g cvPw) = Pw ∧ y.regs (g cvNw) = W.length ∧
      y.regs (g cvPt) = Pt ∧ y.regs (g cvPz) = Pz ∧ y.regs (g cvPzv) = Pzv ∧
      y.regs (g cvLen) = m ∧ y.regs (g cvPow) = 2 ^ r ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hB hW hbeta hhalf hf hpw hnw hpt hpz hpzv
      hlen hpow hWat htat hz hzv htb hWb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

/-! ### `VFilter` -/

/-- `VFilter` input: the list `U` of records. -/
abbrev vfPu : Fin 160 := 140
/-- `VFilter` input: `|U|`. -/
abbrev vfNu : Fin 160 := 141
/-- `VFilter` input: the integer `0`. -/
abbrev vfPz : Fin 160 := 142
/-- `VFilter` input: the length `m` of the vectors. -/
abbrev vfLen : Fin 160 := 143
/-- `VFilter`: the radix. -/
abbrev vfBeta : Fin 160 := 144
/-- `VFilter`: the frontier. -/
abbrev vfFrontier : Fin 160 := 145
/-- `VFilter` output: the list `vFilterZ U` of records. -/
abbrev vfRes : Fin 160 := 146
/-- `VFilter` output: its length. -/
abbrev vfNres : Fin 160 := 147

/-- **The contract of `VFilter`** ([MV13, Algorithm 3]) on the word RAM: a program of `160`
registers that computes `MV13.vFilterZ U` exactly (a list of records and its length) within
`time m |U| b` instructions (also the cell bound) when the squared norms of the vectors of `U` are
below `2 ^ b`. -/
structure VFilterSpec where
  /-- The program. -/
  program : Code .standard 160
  /-- The instruction bound. -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {m N b m' N' b' : ℕ}, m ≤ m' → N ≤ N' → b ≤ b' → time m N b ≤ time m' N' b'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of the closed form. -/
  e : ℕ
  /-- The closed form. -/
  time_le : ∀ m N b : ℕ, time m N b ≤ C * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ e
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 160) {m F b Pu Pz : ℕ} {U : List (Fin m → ℤ)},
    x.regs vfBeta = radix w → x.regs vfFrontier = F → x.regs vfPu = Pu →
    x.regs vfNu = U.length → x.regs vfPz = Pz → x.regs vfLen = m →
    VNListAt w x.mem Pu U F → IntAt w x.mem Pz 0 F → (∀ u ∈ U, u ⬝ᵥ u < 2 ^ b) →
    Fits w (F + time m U.length b) →
    ∃ y, ExecWithin w program x y (time m U.length b) ∧
      VNListAt w y.mem (y.regs vfRes) (MV13.vFilterZ U) (y.regs vfFrontier) ∧
      y.regs vfNres = (MV13.vFilterZ U).length ∧
      F ≤ y.regs vfFrontier ∧ y.regs vfFrontier ≤ F + time m U.length b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs vfBeta = radix w ∧ y.regs vfPu = Pu ∧
      y.regs vfNu = U.length ∧ y.regs vfPz = Pz ∧ y.regs vfLen = m

/-- `VFilterSpec.exec` on renamed registers. -/
theorem VFilterSpec.exec_rename (S : VFilterSpec) {r' w : ℕ} (g : Fin 160 → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {m F b Pu Pz : ℕ} {U : List (Fin m → ℤ)}
    (hbeta : x.regs (g vfBeta) = radix w) (hf : x.regs (g vfFrontier) = F)
    (hpu : x.regs (g vfPu) = Pu) (hnu : x.regs (g vfNu) = U.length)
    (hpz : x.regs (g vfPz) = Pz) (hlen : x.regs (g vfLen) = m)
    (hU : VNListAt w x.mem Pu U F) (hz : IntAt w x.mem Pz 0 F)
    (hUb : ∀ u ∈ U, u ⬝ᵥ u < 2 ^ b) (hfit : Fits w (F + S.time m U.length b)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time m U.length b) ∧
      VNListAt w y.mem (y.regs (g vfRes)) (MV13.vFilterZ U) (y.regs (g vfFrontier)) ∧
      y.regs (g vfNres) = (MV13.vFilterZ U).length ∧
      F ≤ y.regs (g vfFrontier) ∧ y.regs (g vfFrontier) ≤ F + S.time m U.length b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g vfBeta) = radix w ∧ y.regs (g vfPu) = Pu ∧
      y.regs (g vfNu) = U.length ∧ y.regs (g vfPz) = Pz ∧ y.regs (g vfLen) = m ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hf hpu hnu hpz hlen hU hz hUb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end ShortestVectorLIP.WordRAM.MV13W
