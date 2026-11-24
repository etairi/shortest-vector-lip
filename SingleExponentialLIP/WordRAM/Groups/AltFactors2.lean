import SingleExponentialLIP.WordRAM.Groups.AltFactors

/-!
# The β-search of Lemma 10 on the word RAM

The proof of Lemma 10 computes, for `h ∈ G` and an alternating factor `i`, the unique bijection
`β_{h,i} : Ω_i → Ω_{hi}` intertwining the representations ("Try all images of one point and
propagate these equations under generators, using transitivity"). The Level-F function is
`Algorithm.AltFactors.betaSearch a b` (`Algorithm/AltFactors.lean`): for the images `a` (in
`Sym(t)`) and `b` (in `Sym(t')`) of the generators, the first `c < t'` such that the candidate
`f_c = (ω ↦ σ_ω c)`, `σ_ω = SLP.eval b (transProg L ω)` with `L` the orbit list of `0` under
`⟨a⟩`, passes `betaTest` (`t = t'`, injective, intertwining). This file is its word-RAM (Level W)
counterpart, `BetaSearchW`, computing it exactly. `conjImgs`, `betaF` and `altActionF` are not yet
refined at Level W (they combine this program with `SimpleQuotientRepCode`, `MembershipCode`,
`SLPEvalPerm` and the routines of `WordRAM/Groups/AltFactors.lean`).

The allocation discipline of `docs/BIGNUM_BRIEF.md` is followed: nothing below the initial
frontier is written. The reserved-cell hazard is avoided by copying: the value of every
`SLPEvalPerm` call (whose address is not specified) is copied at once into a fresh block at a
known address (`PermMul` by the identity) before any reserved cell is written; the identity and
the orbit list lie below the table of the `σ_ω`, the copies above it, and only the table and the
seen array (allocated after everything) are written later.

## Level F

* `bsF_transProg_take_succ`: for an orbit list with distinct points, the transversal programs of
  the prefixes change only at the point of the new entry.
* `bsF_forall_lt_mul` (flattening `∀ r < m, ∀ ω < t` into `∀ q < m t`), `bsF_injective_iff`.

## The program `BetaSearchW` (88 registers: `pa 0, pb 1, tt 2, tt2 3, frontier 4, flag 5, cf 6,
sigB 7, …`; `PermOne`, `PermMul`, `OrbitTransversalW` and `SLPEvalPerm` in the bank `40, …`)

For `t = 0` the answer is `none`. Otherwise (`front_exec`): the identity of degree `t'`
(`PermOne`), the orbit list `L` of `0` under `⟨a⟩` (`OrbitTransversalW`), the table of the `σ_ω`
filled with the identity, then for each entry of `L` the value of its program over `b`
(`SLPEvalPerm`, programs of length at most `2 t`) copied into a fresh block whose address replaces
the identity at the point of the entry (`entry_step`, invariant `EInv`). Then (`back`) if `t = t'`,
for each candidate `c < t'` until one passes (`cand_step`): injectivity of `f_c` by a seen array
(`inj_step`) and the intertwining test on the flattened index `q < min |a| |b| · t` (`int_step`);
`test_iff` identifies the cell-level test with `Injective f_c ∧ Intertw a b f_c`.

* `time t t' na = frontTime t t' na + t' (testTime t t' na + 6) + 30`, with
  `frontTime t t' na = PermOne.time t' + OrbitTransversalW.time t na + t (entryTime t t' + 2) +
  5 t + 40`, `entryTime t t' = SLPEvalPerm.time t' (2 t) + PermMul.time t' + 24` and
  `testTime t t' na = 5 t' + 13 t + 32 na t + 13`;
* `alloc t t' na = frontAlloc t t' + t' + na t`, with `frontAlloc t t' = t' + 1 +
  OrbitTransversalW.alloc t + t + t · entryAlloc t t'` and
  `entryAlloc t t' = SLPEvalPerm.alloc t' (2 t) + t' + 1`.

## Main results

* `BetaSearchW.exec`: `flag = 1` iff `betaSearch a b = some g`, and then `g ω` is the entry `cf`
  of the permutation whose address is in the cell `sigB + ω` (all cells below the frontier);
  `BetaSearchW.exec_rename`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Level F: the β-search by transversal programs -/

section BetaSearchF

open Algorithm Algorithm.AltFactors

/-- **Transversal programs of a prefix**: for an orbit list with distinct points, one more entry
changes only the program of its own point. -/
theorem bsF_transProg_take_succ {N : ℕ} {L : List (Fin N × SLP)} (hnd : (L.map Prod.fst).Nodup)
    {k : ℕ} (hk : k < L.length) (ω : Fin N) :
    PermGroup.transProg (L.take (k + 1)) ω =
      if L[k].1 = ω then L[k].2 else PermGroup.transProg (L.take k) ω := by
  unfold PermGroup.transProg
  rw [List.take_succ_eq_append_getElem hk, List.find?_append]
  by_cases h : L[k].1 = ω
  · rw [ite_eq_left h]
    have hnone : (L.take k).find? (fun x => decide (x.1 = ω)) = none := by
      rw [List.find?_eq_none]
      intro x hx hxω
      simp only [decide_eq_true_eq] at hxω
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hj
      rw [List.getElem_take] at hxω
      have e : (L.map Prod.fst)[j]'(by simp; omega) = (L.map Prod.fst)[k]'(by simp; omega) := by
        simp [hxω, h]
      have := (hnd.getElem_inj_iff).1 e
      omega
    rw [hnone]
    simp [List.find?, h]
  · rw [ite_eq_right h]
    simp [List.find?, h]

/-- `∀ q < m t` on `(q / t, q % t)` is `∀ r < m, ∀ ω < t`. -/
theorem bsF_forall_lt_mul {m t : ℕ} (P : ℕ → ℕ → Prop) (ht : 0 < t) :
    (∀ q < m * t, P (q / t) (q % t)) ↔ ∀ r < m, ∀ ω < t, P r ω := by
  constructor
  · intro h r hr ω hω
    have hq : r * t + ω < m * t := by
      have := Nat.mul_le_mul_right t (show r + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this
      omega
    have := h (r * t + ω) hq
    rwa [Nat.mul_comm r t, Nat.mul_add_div ht, Nat.div_eq_of_lt hω, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hω] at this
  · intro h q hq
    exact h _ ((Nat.div_lt_iff_lt_mul ht).2 hq) _ (Nat.mod_lt _ ht)

/-- Injectivity of a function between `Fin` types, decided on its values on `ℕ`. -/
theorem bsF_injective_iff {n n' : ℕ} (F : Fin n → Fin n') (G : ℕ → ℕ)
    (hG : ∀ x : Fin n, G x = F x) :
    Function.Injective F ↔ ∀ a < n, ∀ b < n, G a = G b → a = b := by
  constructor
  · intro hf a ha b hb hab
    have := hf (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Fin.ext (by
      rw [← hG ⟨a, ha⟩, ← hG ⟨b, hb⟩]; exact hab))
    exact congrArg Fin.val this
  · intro h a b hab
    exact Fin.ext (h a a.2 b b.2 (by rw [hG a, hG b, hab]))

end BetaSearchF

/-! ### The β-search -/

namespace BetaSearchW

open Algorithm Algorithm.AltFactors

/-- Input: the address of `a` (`PermListAt`, degree `t`; preserved). -/
abbrev pa : Fin 88 := 0
/-- Input: the address of `b` (`PermListAt`, degree `t'`; preserved). -/
abbrev pb : Fin 88 := 1
/-- Input: the degree `t` (preserved). -/
abbrev tt : Fin 88 := 2
/-- Input: the degree `t'` (preserved). -/
abbrev tt2 : Fin 88 := 3
/-- The frontier. -/
abbrev frontier : Fin 88 := 4
/-- Output: `1` iff the search succeeds. -/
abbrev flag : Fin 88 := 5
/-- Output: the image `c` of the point `0` found by the search. -/
abbrev cf : Fin 88 := 6
/-- Output: the address of the table of the permutations `σ_ω`. -/
abbrev sigB : Fin 88 := 7
/-- Constant one. -/
abbrev one : Fin 88 := 8
/-- Constant zero. -/
abbrev zero : Fin 88 := 9
/-- The address of the identity of degree `t'`. -/
abbrev idp : Fin 88 := 10
/-- The address of the orbit list. -/
abbrev orb : Fin 88 := 11
/-- The length of the orbit list. -/
abbrev olen : Fin 88 := 12
/-- Entry index. -/
abbrev kk : Fin 88 := 13
/-- Candidate index. -/
abbrev cc : Fin 88 := 14
/-- Point index. -/
abbrev om : Fin 88 := 15
/-- Flattened index of the intertwining test. -/
abbrev qq : Fin 88 := 16
/-- `min |a| |b|`. -/
abbrev mm : Fin 88 := 17
/-- `min |a| |b| · t`. -/
abbrev qlim : Fin 88 := 18
/-- `1` while the candidate passes. -/
abbrev ok : Fin 88 := 19
/-- The address of the seen array. -/
abbrev seenB : Fin 88 := 20
/-- Generator index of the intertwining test. -/
abbrev rr : Fin 88 := 21
/-- Scratch. -/
abbrev t1 : Fin 88 := 22
/-- Scratch. -/
abbrev t2 : Fin 88 := 23
/-- Scratch. -/
abbrev t3 : Fin 88 := 24
/-- Scratch. -/
abbrev t4 : Fin 88 := 25
/-- Seen-array index. -/
abbrev vv : Fin 88 := 26
/-- Scratch. -/
abbrev uu : Fin 88 := 27
/-- `|a|`. -/
abbrev la : Fin 88 := 28
/-- `|b|`. -/
abbrev lb : Fin 88 := 29
/-- Constant two. -/
abbrev two : Fin 88 := 30
/-- Constant three. -/
abbrev three : Fin 88 := 31

/-- The bank of the sub-routines: register `j` is register `40 + j`. -/
def bnk {k : ℕ} (hk : k ≤ 48) (j : Fin k) : Fin 88 := ⟨40 + j.val, by have := j.2; omega⟩

/-- The bank for `PermOne` and `PermMul`. -/
abbrev b12 : Fin 12 → Fin 88 := bnk (by norm_num)
/-- The bank for `OrbitTransversalW`. -/
abbrev b47 : Fin 47 → Fin 88 := bnk (by norm_num)
/-- The bank for `SLPEvalPerm`. -/
abbrev b34 : Fin 34 → Fin 88 := bnk (by norm_num)

/-- The bank avoids the own registers. -/
theorem bnk_ne {k : ℕ} (hk : k ≤ 48) (j : Fin k) (i : Fin 88) (hi : i.val < 40) : bnk hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bnk] at this
  omega

/-- The bank is injective. -/
theorem bnk_injective {k : ℕ} (hk : k ≤ 48) : (bnk hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bnk] at this
  exact Fin.ext (by omega)

/-- `PermOne` in the bank. -/
def oneCode : Code .standard 88 := PermOne.program.rename b12
/-- `PermMul` in the bank. -/
def mulCode : Code .standard 88 := PermMul.program.rename b12
/-- `OrbitTransversalW` in the bank. -/
def orbCode : Code .standard 88 := OrbitTransversalW.program.rename b47
/-- `SLPEvalPerm` in the bank. -/
def evalCode : Code .standard 88 := SLPEvalPerm.program.rename b34

/-- Bank register `PermOne.n`. -/
abbrev oN : Fin 88 := b12 PermOne.n
/-- Bank register `PermOne.frontier` (and `PermMul.frontier`). -/
abbrev oFr : Fin 88 := b12 PermOne.frontier
/-- Bank register `PermOne.res` (and `PermMul.res`). -/
abbrev oRes : Fin 88 := b12 PermOne.res
/-- Bank register `PermMul.pa`. -/
abbrev mPa : Fin 88 := b12 PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb : Fin 88 := b12 PermMul.pb
/-- Bank register `OrbitTransversalW.pg`. -/
abbrev gPg : Fin 88 := b47 OrbitTransversalW.pg
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev gNn : Fin 88 := b47 OrbitTransversalW.nn
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev gBp : Fin 88 := b47 OrbitTransversalW.bp
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev gFr : Fin 88 := b47 OrbitTransversalW.frontier
/-- Bank register `OrbitTransversalW.res`. -/
abbrev gRes : Fin 88 := b47 OrbitTransversalW.res
/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg : Fin 88 := b34 SLPEvalPerm.pg
/-- Bank register `SLPEvalPerm.pp`. -/
abbrev ePp : Fin 88 := b34 SLPEvalPerm.pp
/-- Bank register `SLPEvalPerm.nn`. -/
abbrev eNn : Fin 88 := b34 SLPEvalPerm.nn
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr : Fin 88 := b34 SLPEvalPerm.frontier
/-- Bank register `SLPEvalPerm.res`. -/
abbrev eRes : Fin 88 := b34 SLPEvalPerm.res

/-- Fill the table of the `σ_ω` with the identity. -/
def fillBody : Code .standard 88 := ram[ t1 ← sigB + om; *t1 ← idp; om ← om + one ]

/-- All points. -/
def fillLoop : Code .standard 88 := .loop (.lt om tt) fillBody

/-- **One entry `k` of the orbit list**: the value over `b` of its program (`SLPEvalPerm`),
copied at once into a fresh block (`PermMul` by the identity), whose address goes into the table
at the point of the entry. -/
def entryBody : Code .standard 88 := ram[
  t1 ← kk * three; t1 ← t1 + orb; t2 ← t1 + one; t2 ← *t2; t3 ← t1 + two; t3 ← *t3;
  ePg ← pb; ePp ← t3; eNn ← tt2; eFr ← frontier; ⟪evalCode⟫; t4 ← eRes; frontier ← eFr;
  mPa ← t4; mPb ← idp; oFr ← frontier; ⟪mulCode⟫; t4 ← oRes; frontier ← oFr;
  t1 ← sigB + t2; *t1 ← t4; kk ← kk + one ]

/-- All entries. -/
def entryLoop : Code .standard 88 := .loop (.lt kk olen) entryBody

/-- The identity of degree `t'`, the orbit list of `0` under `⟨a⟩`, and the table of the `σ_ω`
filled with the identity and then with the values of the transversal programs over `b`. -/
def front : Code .standard 88 := ram[
  two ← #2; three ← #3; cf ← #0;
  oN ← tt2; oFr ← frontier; ⟪oneCode⟫; idp ← oRes; frontier ← oFr;
  gPg ← pa; gNn ← tt; gBp ← zero; gFr ← frontier; ⟪orbCode⟫; orb ← gRes; frontier ← gFr;
  olen ← *orb; sigB ← frontier; t1 ← sigB + tt; frontier ← t1; om ← #0; ⟪fillLoop⟫;
  kk ← #0; ⟪entryLoop⟫ ]

/-- The per-entry instruction bound, for degrees `t`, `t'`. -/
def entryTime (t t' : ℕ) : ℕ := SLPEvalPerm.time t' (2 * t) + PermMul.time t' + 24

/-- The per-entry allocation bound, for degrees `t`, `t'`. -/
def entryAlloc (t t' : ℕ) : ℕ := SLPEvalPerm.alloc t' (2 * t) + (t' + 1)

/-- One step of the loop filling the table with the identity. -/
theorem fill_step {w S T I : ℕ} {m : ℕ → ℕ} (hfit : Fits w (S + T)) (y : Data 88)
    (hy : y.regs sigB = S ∧ y.regs tt = T ∧ y.regs idp = I ∧ y.regs one = 1 ∧
      (∀ k < y.regs om, y.mem (S + k) = I) ∧
      ∀ a, ¬(S ≤ a ∧ a < S + y.regs om) → y.mem a = m a)
    (hlt : y.regs om < T) :
    ∃ z, ExecWithin w fillBody y z 3 ∧
      (z.regs sigB = S ∧ z.regs tt = T ∧ z.regs idp = I ∧ z.regs one = 1 ∧
        (∀ k < y.regs om + 1, z.mem (S + k) = I) ∧
        ∀ a, ¬(S ≤ a ∧ a < S + (y.regs om + 1)) → z.mem a = m a) ∧
      z.regs om = y.regs om + 1 := by
  obtain ⟨hs, ht, hi, ho, hdone, hrest⟩ := hy
  have h3 : Fits w (S + y.regs om) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs om + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => I) hdone hrest rfl
  unfold fillBody
  wram_exec [hs, hi, ho]
  exact ⟨⟨by wram_simp [hs], by wram_simp [ht], by wram_simp [hi], by wram_simp [ho], hc', hr'⟩,
    by wram_simp⟩


/-- The invariant of the entry loop after `k` entries, from the state `y₀` at its start: the
registers other than the scratch are unchanged; the frontier advanced by at most `k E` from the
end `S + t` of the table; memory below the table `S` is unchanged; the table holds, at every point
`ω`, the address of a block off the table with the value over `b` of the transversal program of
`ω` in the first `k` entries. -/
def EInv (w : ℕ) (y₀ : Data 88) {t t' : ℕ} (b : List (Equiv.Perm (Fin t')))
    (L : List (Fin t × SLP)) (S E : ℕ) (k : ℕ) (y : Data 88) : Prop :=
  (∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ frontier → r ≠ kk →
      y.regs r = y₀.regs r) ∧
    S + t ≤ y.regs frontier ∧ y.regs frontier ≤ S + t + k * E ∧ (∀ c < S, y.mem c = y₀.mem c) ∧
    ∀ ω : Fin t,
      PermAt w y.mem (y.mem (S + ω)) (SLP.eval b (PermGroup.transProg (L.take k) ω))
        (y.regs frontier) ∧ (y.mem (S + ω) + 1 + t' ≤ S ∨ S + t ≤ y.mem (S + ω))

/-- `SLPEvalPerm.alloc` is monotone in the program length. -/
theorem evalAlloc_mono (N : ℕ) {l l' : ℕ} (h : l ≤ l') :
    SLPEvalPerm.alloc N l ≤ SLPEvalPerm.alloc N l' := by
  unfold SLPEvalPerm.alloc
  have := Nat.mul_le_mul_right (N + 1) h
  omega

/-- `SLPEvalPerm.time` is monotone in the program length. -/
theorem evalTime_mono (N : ℕ) {l l' : ℕ} (h : l ≤ l') :
    SLPEvalPerm.time N l ≤ SLPEvalPerm.time N l' := by
  unfold SLPEvalPerm.time
  have := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime N + 2) h
  omega

/-- **One entry of the orbit list**: the invariant `EInv` advances by one entry. -/
theorem entry_step {w : ℕ} (hw : 2 ≤ w) {y₀ : Data 88} {t t' S E : ℕ}
    {a : List (Equiv.Perm (Fin t))} {b : List (Equiv.Perm (Fin t'))} {L : List (Fin t × SLP)}
    (hE : E = entryAlloc t t') (hS : y₀.regs sigB = S) (htt2 : y₀.regs tt2 = t')
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hthree : y₀.regs three = 3)
    (hb : PermListAt w y₀.mem (y₀.regs pb) b S)
    (hI : PermAt w y₀.mem (y₀.regs idp) (1 : Equiv.Perm (Fin t')) S)
    (horb : OrbitListAt w y₀.mem (y₀.regs orb) a L S) (hnd : (L.map Prod.fst).Nodup)
    (hLt : L.length ≤ t) (hprog : ∀ x ∈ L, x.2.length ≤ 2 * t)
    (hfit : Fits w (S + t + t * E)) (y : Data 88) (hy : EInv w y₀ b L S E (y.regs kk) y)
    (hlt : y.regs kk < L.length) :
    ∃ z, ExecWithin w entryBody y z (entryTime t t') ∧ EInv w y₀ b L S E (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ykeep, ylo, yhi, ymem, ytab⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at ylo yhi ytab
  obtain ⟨O, hO⟩ : ∃ O, y₀.regs orb = O := ⟨_, rfl⟩
  rw [hO] at horb
  have hOf := horb.1
  obtain ⟨hpt, hsl, -⟩ := horb.2.2 k hlt
  have hkE : (k + 1) * E ≤ t * E := Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * E = k * E + E := Nat.succ_mul _ _
  have hPl := hprog _ (List.getElem_mem hlt)
  have hEA := evalAlloc_mono t' hPl
  have hET := evalTime_mono t' hPl
  have hEe : E = SLPEvalPerm.alloc t' (2 * t) + (t' + 1) := hE
  have yorb : y.regs orb = O := (ykeep orb (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hO
  have yone : y.regs one = 1 := (ykeep one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hone
  have ytwo : y.regs two = 2 := (ykeep two (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans htwo
  have ythree : y.regs three = 3 := (ykeep three (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hthree
  have ypb : y.regs pb = y₀.regs pb := ykeep pb (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have ytt2 : y.regs tt2 = t' := (ykeep tt2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans htt2
  have yidp : y.regs idp = y₀.regs idp := ykeep idp (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have ysig : y.regs sigB = S := (ykeep sigB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hS
  have hp1 : y.mem (k * 3 + O + 1) = (L[k].1 : ℕ) := by
    rw [ymem _ (by omega), show k * 3 + O + 1 = O + 1 + 3 * k by ring]; exact hpt
  have hp2 : y.mem (k * 3 + O + 2) = y₀.mem (O + 2 + 3 * k) := by
    rw [ymem _ (by omega), show k * 3 + O + 2 = O + 2 + 3 * k by ring]
  have hslF : SLPAt y.mem (y₀.mem (O + 2 + 3 * k)) L[k].2 F := (hsl.mono_mem ymem).mono (by omega)
  have hbF : PermListAt w y.mem (y₀.regs pb) b F := (hb.mono_mem ymem).mono (by omega)
  have hIF : PermAt w y.mem (y₀.regs idp) (1 : Equiv.Perm (Fin t')) F :=
    (hI.mono_mem ymem).mono (by omega)
  have hIl := hI.1
  have hpk := (L[k].1).2
  have f1 : Fits w (k * 3 + O + 2) := hfit.of_le (by omega)
  have f2 : Fits w (F + SLPEvalPerm.alloc t' L[k].2.length) := hfit.of_le (by omega)
  unfold entryBody
  wram_exec [yone, ythree, hk, yorb, hp1, ytwo, hp2, ypb, ytt2, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (SLPEvalPerm.exec hw (y₁.comap b34) (N := t') (S := b) (P := L[k].2) (f := F)
      (by show y₁.regs eFr = F; subst hy₁; wram_simp)
      (by show y₁.regs eNn = t'; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs ePg) b F; rw [em₁]; subst hy₁; wram_simp; exact hbF)
      (by show SLPAt y₁.mem (y₁.regs ePp) L[k].2 F; rw [em₁]; subst hy₁; wram_simp; exact hslF)
      f2)
    renamed (bnk_injective _) with z₁ ⟨⟨hval₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  obtain ⟨V, hV⟩ : ∃ v, z₁.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, z₁.regs eFr = v := ⟨_, rfl⟩
  have hval₁' : PermAt w z₁.mem V (SLP.eval b L[k].2) F₁ := by rw [← hV, ← hF₁]; exact hval₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + SLPEvalPerm.alloc t' L[k].2.length := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin 88, r.val < 40 → z₁.regs r = y₁.regs r :=
    fun r hr => hframe₁ r fun j => bnk_ne _ j r hr
  have z₁idp : z₁.regs idp = y₀.regs idp := by
    rw [k₁ idp (by decide)]; subst hy₁; wram_simp [yidp]
  have m₁ : ∀ c < F, z₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hIF₁ : PermAt w z₁.mem (y₀.regs idp) (1 : Equiv.Perm (Fin t')) F₁ :=
    (hIF.mono_mem m₁).mono hlo₁'
  have f3 : Fits w (F₁ + PermMul.alloc t') := hfit.of_le (by unfold PermMul.alloc; omega)
  clear hframe₁ hmem₁ hval₁ hlo₁ hhi₁
  wram_exec [hV, hF₁, z₁idp]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (PermMul.exec (y₂.comap b12) (σ := SLP.eval b L[k].2) (τ := 1) (f := F₁)
      (by show y₂.regs oFr = F₁; subst hy₂; wram_simp)
      (by show PermAt w y₂.mem (y₂.regs mPa) (SLP.eval b L[k].2) F₁; rw [em₂]; subst hy₂
          wram_simp; exact hval₁')
      (by show PermAt w y₂.mem (y₂.regs mPb) 1 F₁; rw [em₂]; subst hy₂; wram_simp; exact hIF₁)
      f3)
    renamed (bnk_injective _) with z₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have hres₂' : z₂.regs oRes = F₁ := hres₂
  have hP₂r : PermAt w z₂.mem F₁ (SLP.eval b L[k].2 * 1) (z₂.regs oFr) := hP₂
  have hfr₂' : z₂.regs oFr ≤ F₁ + PermMul.alloc t' := hfr₂
  have hfr₂e : z₂.regs oFr = F₁ + t' + 1 := by
    have := hP₂r.1; unfold PermMul.alloc at hfr₂'; omega
  have hP₂' : PermAt w z₂.mem F₁ (SLP.eval b L[k].2) (F₁ + t' + 1) := by
    rw [← hfr₂e, ← mul_one (SLP.eval b L[k].2)]; exact hP₂r
  have k₂ : ∀ r : Fin 88, r.val < 40 → z₂.regs r = y₂.regs r :=
    fun r hr => hframe₂ r fun j => bnk_ne _ j r hr
  have keep₂ : ∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ frontier →
      z₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅
    rw [k₂ r hr]; subst hy₂; wram_simp; rw [k₁ r hr]; subst hy₁; wram_simp
  have z₂sig : z₂.regs sigB = S := (keep₂ sigB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans ysig
  have z₂t2 : z₂.regs t2 = (L[k].1 : ℕ) := by
    rw [k₂ t2 (by decide)]; subst hy₂; wram_simp; rw [k₁ t2 (by decide)]; subst hy₁; wram_simp
  have z₂one : z₂.regs one = 1 := (keep₂ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans yone
  have z₂kk : z₂.regs kk = k := (keep₂ kk (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hk
  have m₂ : ∀ c < F, z₂.mem c = y.mem c := fun c hc => by
    rw [hmem₂ c (by omega), em₂, m₁ c hc]
  have f4 : Fits w (S + (L[k].1 : ℕ)) := hfit.of_le (by omega)
  have f5 : Fits w (k + 1) := hfit.of_le (by omega)
  clear hframe₂ hmem₂ hP₂ hfr₂ hres₂ hP₂r k₁ k₂
  wram_exec [hres₂', hfr₂e, z₂sig, z₂t2, z₂one, z₂kk]
  refine ⟨by unfold entryTime; omega, ?_, by wram_simp⟩
  refine ⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun ω => ?_⟩
  · wram_simp
    rw [keep₂ r hr h₁ h₂ h₃ h₄ h₅]
    exact ykeep r hr h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp
    rw [m₂ c (by omega), ymem c hc]
  · rw [bsF_transProg_take_succ hnd hlt]
    by_cases hω : L[k].1 = ω
    · subst hω
      rw [ite_eq_left rfl]
      refine ⟨?_, ?_⟩
      · wram_simp
        exact hP₂'.frame fun c hc₁ hc₂ => by rw [Function.update_of_ne (by omega)]
      · wram_simp; omega
    · rw [ite_eq_right hω]
      have hne : (L[k].1 : ℕ) ≠ (ω : ℕ) := fun e => hω (Fin.ext e)
      obtain ⟨c1, c2⟩ := ytab ω
      have hω2 := ω.2
      have hpos : y.mem (S + ω) + 1 + t' ≤ F := by have := c1.1; omega
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [m₂ _ (by omega)]
        refine (c1.frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), m₂ c (by omega)]
      · wram_simp
        rw [m₂ _ (by omega)]
        exact c2


/-! #### The test of a candidate -/

/-- Clear the seen cell `vv`. -/
def zeroBody : Code .standard 88 := ram[ t1 ← seenB + vv; *t1 ← zero; vv ← vv + one ]
/-- Clear the seen array. -/
def zeroLoop : Code .standard 88 := .loop (.lt vv tt2) zeroBody
/-- Mark `f_c(ω) = σ_ω(c)` as seen, clearing `ok` if it was seen before. -/
def injBody : Code .standard 88 := ram[
  t1 ← sigB + om; t1 ← *t1; t1 ← t1 + one; t1 ← t1 + cc; t1 ← *t1;
  t2 ← seenB + t1; uu ← *t2; if uu = zero then [ *t2 ← one ] else [ ok ← zero ]; om ← om + one ]
/-- Injectivity of `f_c`. -/
def injLoop : Code .standard 88 := .loop (.lt om tt) injBody
/-- Compare `f_c(a_r ω)` with `b_r(f_c ω)` for `r = q / t`, `ω = q % t`. -/
def intBody : Code .standard 88 := ram[
  rr ← qq / tt; t1 ← qq % tt;
  t2 ← pa + one; t2 ← t2 + rr; t2 ← *t2; t2 ← t2 + one; t2 ← t2 + t1; t2 ← *t2;
  t3 ← sigB + t2; t3 ← *t3; t3 ← t3 + one; t3 ← t3 + cc; t3 ← *t3;
  t4 ← sigB + t1; t4 ← *t4; t4 ← t4 + one; t4 ← t4 + cc; t4 ← *t4;
  t2 ← pb + one; t2 ← t2 + rr; t2 ← *t2; t2 ← t2 + one; t2 ← t2 + t4; t2 ← *t2;
  if t3 = t2 then [ t3 ← t3 ] else [ ok ← zero ]; qq ← qq + one ]
/-- The intertwining test over `q < min |a| |b| · t`. -/
def intLoop : Code .standard 88 := .loop (.lt qq qlim) intBody
/-- **The test of the candidate `c`**: injectivity and intertwining of `f_c`; on success the
search stops with `cf = c`. -/
def testCode : Code .standard 88 := ram[
  ok ← one; vv ← #0; ⟪zeroLoop⟫; om ← #0; ⟪injLoop⟫; qq ← #0; ⟪intLoop⟫;
  if ok = one then [ flag ← one; cf ← cc ] else [ ok ← ok ] ]

/-- The value `f_c(ω) = σ_ω(c)` read through the table at `S`. -/
def fv (m : ℕ → ℕ) (S c ω : ℕ) : ℕ := m (m (S + ω) + 1 + c)

/-- The intertwining condition at the flattened index `q`. -/
def IP (m : ℕ → ℕ) (S PA PB T c q : ℕ) : Prop :=
  fv m S c (m (m (PA + 1 + q / T) + 1 + q % T)) = m (m (PB + 1 + q / T) + 1 + fv m S c (q % T))

private def ZInv (y₀ : Data 88) (Z : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 88) : Prop :=
  (∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ vv → y.regs r = y₀.regs r) ∧
    (∀ k < j, y.mem (Z + k) = 0) ∧ ∀ a, ¬(Z ≤ a ∧ a < Z + j) → y.mem a = m a

private theorem zero_step {w Z T' : ℕ} {y₀ : Data 88} {m : ℕ → ℕ} (hZ : y₀.regs seenB = Z)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hfit : Fits w (Z + T')) (y : Data 88)
    (hy : ZInv y₀ Z m (y.regs vv) y) (hlt : y.regs vv < T') :
    ∃ z, ExecWithin w zeroBody y z 3 ∧ ZInv y₀ Z m (y.regs vv + 1) z ∧
      z.regs vv = y.regs vv + 1 := by
  obtain ⟨ykeep, hdone, hrest⟩ := hy
  have yZ : y.regs seenB = Z := (ykeep seenB (by decide) (by decide) (by decide)).trans hZ
  have yone : y.regs one = 1 := (ykeep one (by decide) (by decide) (by decide)).trans hone
  have yzero : y.regs zero = 0 := (ykeep zero (by decide) (by decide) (by decide)).trans hzero
  have h3 : Fits w (Z + y.regs vv) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs vv + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => 0) hdone hrest rfl
  unfold zeroBody
  wram_exec [yZ, yone, yzero]
  exact ⟨⟨fun r hr h₁ h₂ => by wram_simp; exact ykeep r hr h₁ h₂, hc', hr'⟩, by wram_simp⟩

private def JInv (y₀ : Data 88) (S Z T' c : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 88) : Prop :=
  (∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ t2 → r ≠ uu → r ≠ ok → r ≠ om →
      y.regs r = y₀.regs r) ∧
    ((∀ a < j, ∀ b < j, fv m S c a = fv m S c b → a = b) → y.regs ok = 1) ∧
    (¬(∀ a < j, ∀ b < j, fv m S c a = fv m S c b → a = b) → y.regs ok = 0) ∧
    (∀ v < T', (y.mem (Z + v) = 0 ↔ ∀ a < j, fv m S c a ≠ v)) ∧
    ∀ a, (a < Z ∨ Z + T' ≤ a) → y.mem a = m a

private theorem inj_step {w S Z T T' c : ℕ} {y₀ : Data 88} {m : ℕ → ℕ} (hS : y₀.regs sigB = S)
    (hZ : y₀.regs seenB = Z) (hc : y₀.regs cc = c) (hone : y₀.regs one = 1)
    (hzero : y₀.regs zero = 0) (hval : ∀ k < T, fv m S c k < T')
    (hcell : ∀ k < T, S + k < Z ∧ m (S + k) + 1 + c < Z) (hfit : Fits w (Z + T'))
    (y : Data 88) (hy : JInv y₀ S Z T' c m (y.regs om) y) (hlt : y.regs om < T) :
    ∃ z, ExecWithin w injBody y z 11 ∧ JInv y₀ S Z T' c m (y.regs om + 1) z ∧
      z.regs om = y.regs om + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs om = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ykeep, hinj1, hinj0, hseen, hout⟩ := hy
  have yS : y.regs sigB = S := (ykeep sigB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hS
  have yZ : y.regs seenB = Z := (ykeep seenB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hZ
  have yc : y.regs cc = c := (ykeep cc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hc
  have yone : y.regs one = 1 := (ykeep one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hone
  have yzero : y.regs zero = 0 := (ykeep zero (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hzero
  obtain ⟨hc1, hc2⟩ := hcell j hlt
  have hv := hval j hlt
  have hr1 : y.mem (S + j) = m (S + j) := hout _ (Or.inl hc1)
  have hr2 : y.mem (m (S + j) + 1 + c) = fv m S c j := hout _ (Or.inl hc2)
  have f1 : Fits w (m (S + j) + 1 + c) := hfit.of_le (by omega)
  have f2 : Fits w (Z + fv m S c j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  have f4 : Fits w (S + j) := hfit.of_le (by omega)
  have hsucc : ∀ (Q : ℕ → Prop), (∀ a < j + 1, Q a) ↔ (∀ a < j, Q a) ∧ Q j :=
    fun Q => Nat.forall_lt_succ_right
  unfold injBody
  wram_exec [yS, hj, hr1, yone, yc, hr2, yZ, yzero]
  · have hnew : ∀ a < j, fv m S c a ≠ fv m S c j := (hseen _ hv).1 hc
    refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact ykeep r hr h₁ h₂ h₃ h₄ h₅,
      fun hI => ?_, fun hI => ?_, fun v hvN => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp
      exact hinj1 fun a ha b hb e => hI a (by omega) b (by omega) e
    · wram_simp
      refine hinj0 fun hI' => hI fun a ha b hb e => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · exact hI' a ha b hb e
        · exact absurd e (hnew a ha)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · exact absurd e.symm (hnew b hb)
        · rfl
    · by_cases hvv : v = fv m S c j
      · subst hvv
        wram_simp
        exact ⟨False.elim, fun h => h j (by omega) rfl⟩
      · have hne : Z + v ≠ Z + fv m S c j := by omega
        wram_simp
        rw [hseen v hvN, hsucc]
        exact ⟨fun h => ⟨h, fun e => hvv e.symm⟩, fun h => h.1⟩
    · have hne : a ≠ Z + fv m S c j := by omega
      wram_simp
      exact hout a ha
  · have hold : ¬∀ a < j, fv m S c a ≠ fv m S c j := fun h => hc ((hseen _ hv).2 h)
    refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact ykeep r hr h₁ h₂ h₃ h₄ h₅,
      fun hI => ?_, fun _ => by wram_simp, fun v hvN => ?_,
      fun a ha => by wram_simp; exact hout a ha⟩, by wram_simp⟩
    · exfalso
      apply hold
      intro a ha e
      have := hI a (by omega) j (by omega) e
      omega
    · wram_simp
      rw [hseen v hvN, hsucc]
      by_cases hvv : v = fv m S c j
      · subst hvv
        exact ⟨fun h => absurd h hold, fun h => absurd rfl h.2⟩
      · exact ⟨fun h => ⟨h, fun e => hvv e.symm⟩, fun h => h.1⟩

private def QInv (y₀ : Data 88) (S PA PB T c : ℕ) (m : ℕ → ℕ) (q : ℕ) (y : Data 88) : Prop :=
  (∀ r : Fin 88, r.val < 40 → r ≠ rr → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ ok → r ≠ qq →
      y.regs r = y₀.regs r) ∧
    ((y₀.regs ok = 1 ∧ ∀ q' < q, IP m S PA PB T c q') → y.regs ok = 1) ∧
    (¬(y₀.regs ok = 1 ∧ ∀ q' < q, IP m S PA PB T c q') → y.regs ok = 0) ∧ y.mem = m

private theorem int_step {w S PA PB T c Q Z : ℕ} {y₀ : Data 88} {m : ℕ → ℕ}
    (hS : y₀.regs sigB = S) (hpa : y₀.regs pa = PA) (hpb : y₀.regs pb = PB)
    (htt : y₀.regs tt = T) (hc : y₀.regs cc = c) (hone : y₀.regs one = 1)
    (hzero : y₀.regs zero = 0) (hT : 0 < T)
    (hcellA : ∀ q < Q, PA + 1 + q / T < Z ∧ m (PA + 1 + q / T) + 1 + q % T < Z ∧
      m (m (PA + 1 + q / T) + 1 + q % T) < T)
    (hcellS : ∀ k < T, S + k < Z ∧ m (S + k) + 1 + c < Z)
    (hcellB : ∀ q < Q, PB + 1 + q / T < Z ∧ m (PB + 1 + q / T) + 1 + fv m S c (q % T) < Z)
    (hfit : Fits w (Z + Q)) (y : Data 88) (hy : QInv y₀ S PA PB T c m (y.regs qq) y)
    (hlt : y.regs qq < Q) :
    ∃ z, ExecWithin w intBody y z 30 ∧ QInv y₀ S PA PB T c m (y.regs qq + 1) z ∧
      z.regs qq = y.regs qq + 1 := by
  obtain ⟨q, hq⟩ : ∃ q, y.regs qq = q := ⟨_, rfl⟩
  rw [hq] at hy hlt ⊢
  obtain ⟨ykeep, hok1, hok0, hym⟩ := hy
  have yS : y.regs sigB = S := (ykeep sigB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hS
  have ypa : y.regs pa = PA := (ykeep pa (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hpa
  have ypb : y.regs pb = PB := (ykeep pb (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hpb
  have ytt : y.regs tt = T := (ykeep tt (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans htt
  have yc : y.regs cc = c := (ykeep cc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hc
  have yone : y.regs one = 1 := (ykeep one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hone
  have yzero : y.regs zero = 0 := (ykeep zero (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hzero
  obtain ⟨a1, a2, a3⟩ := hcellA q hlt
  obtain ⟨b1, b2⟩ := hcellB q hlt
  have hW' := Nat.mod_lt q hT
  obtain ⟨R, hR⟩ : ∃ R, q / T = R := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, q % T = W := ⟨_, rfl⟩
  simp only [hR, hW] at a1 a2 a3 b1 b2 hW'
  obtain ⟨s1, s2⟩ := hcellS _ a3
  obtain ⟨s3, s4⟩ := hcellS _ hW'
  have fq : Fits w (q + 1) := hfit.of_le (by omega)
  have fa0 : Fits w (PA + 1) := hfit.of_le (by omega)
  have fb0 : Fits w (PB + 1) := hfit.of_le (by omega)
  have fa1 : Fits w (PA + 1 + R) := hfit.of_le (by omega)
  have fa2 : Fits w (m (PA + 1 + R) + 1 + W) := hfit.of_le (by omega)
  have fs1 : Fits w (S + m (m (PA + 1 + R) + 1 + W)) := hfit.of_le (by omega)
  have fs2 : Fits w (m (S + m (m (PA + 1 + R) + 1 + W)) + 1 + c) := hfit.of_le (by omega)
  have fs3 : Fits w (S + W) := hfit.of_le (by omega)
  have fs4 : Fits w (m (S + W) + 1 + c) := hfit.of_le (by omega)
  have fb1 : Fits w (PB + 1 + R) := hfit.of_le (by omega)
  have fb2 : Fits w (m (PB + 1 + R) + 1 + fv m S c W) := hfit.of_le (by omega)
  have fv1 : m (m (S + W) + 1 + c) = fv m S c W := rfl
  have hIP : IP m S PA PB T c q ↔
      m (m (S + m (m (PA + 1 + R) + 1 + W)) + 1 + c) = m (m (PB + 1 + R) + 1 + fv m S c W) := by
    unfold IP fv; rw [hR, hW]
  unfold intBody
  wram_exec [hq, ytt, ypa, yone, hym, yS, yc, fv1, ypb, yzero, hR, hW]
  · refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp; exact ykeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇,
      fun h => ?_, fun h => ?_, by wram_simp [hym]⟩, by wram_simp⟩
    · wram_simp
      exact hok1 ⟨h.1, fun q' hq' => h.2 q' (by omega)⟩
    · wram_simp
      refine hok0 fun h' => h ⟨h'.1, fun q' hq' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with hq' | rfl
      · exact h'.2 q' hq'
      · exact hIP.2 hc
  · refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp; exact ykeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇,
      fun h => absurd (hIP.1 (h.2 q (by omega))) hc, fun _ => by wram_simp, by wram_simp [hym]⟩,
      by wram_simp⟩


/-- **The cell-level test is the test of `betaSearch`**: injectivity of `f_c` and the
intertwining condition at all flattened indices. -/
theorem test_iff {w t t' S PA PB c Z : ℕ} {m : ℕ → ℕ} {a : List (Equiv.Perm (Fin t))}
    {b : List (Equiv.Perm (Fin t'))} (σ : Fin t → Equiv.Perm (Fin t')) (hT : 0 < t)
    (hc : c < t') (hsig : ∀ ω : Fin t, PermAt w m (m (S + ω)) (σ ω) Z)
    (ha : PermListAt w m PA a Z) (hb : PermListAt w m PB b Z) :
    ((∀ x < t, ∀ y < t, fv m S c x = fv m S c y → x = y) ∧
        ∀ q < min a.length b.length * t, IP m S PA PB t c q) ↔
      (Function.Injective (fun ω => σ ω ⟨c, hc⟩) ∧ Intertw a b (fun ω => σ ω ⟨c, hc⟩)) := by
  have hfv : ∀ ω : Fin t, fv m S c ω = (σ ω ⟨c, hc⟩ : ℕ) := fun ω => (hsig ω).2.2 ⟨c, hc⟩
  rw [← bsF_injective_iff (fun ω => σ ω ⟨c, hc⟩) (fv m S c) hfv, altF_intertw_iff]
  refine and_congr Iff.rfl ?_
  refine (bsF_forall_lt_mul (m := min a.length b.length) (fun r ω =>
    fv m S c (m (m (PA + 1 + r) + 1 + ω)) = m (m (PB + 1 + r) + 1 + fv m S c ω)) hT).trans ?_
  constructor
  · intro h r hra hrb ω
    have hr : r < min a.length b.length := lt_min hra hrb
    have h1 := h r hr ω ω.2
    have e1 : m (m (PA + 1 + r) + 1 + ω) = (a[r] ω : ℕ) := (ha.2.2 r hra).2.2 ω
    rw [e1, hfv, hfv ω] at h1
    have e2 : m (m (PB + 1 + r) + 1 + (σ ω ⟨c, hc⟩ : ℕ)) = (b[r] (σ ω ⟨c, hc⟩) : ℕ) :=
      (hb.2.2 r hrb).2.2 _
    rw [e2] at h1
    exact Fin.ext h1
  · intro h r hr ω hω
    have hra : r < a.length := lt_of_lt_of_le hr (min_le_left _ _)
    have hrb : r < b.length := lt_of_lt_of_le hr (min_le_right _ _)
    have h1 := congrArg Fin.val (h r hra hrb ⟨ω, hω⟩)
    have e1 : m (m (PA + 1 + r) + 1 + ω) = (a[r] ⟨ω, hω⟩ : ℕ) := (ha.2.2 r hra).2.2 ⟨ω, hω⟩
    have e2 : m (m (PB + 1 + r) + 1 + (σ ⟨ω, hω⟩ ⟨c, hc⟩ : ℕ)) =
        (b[r] (σ ⟨ω, hω⟩ ⟨c, hc⟩) : ℕ) := (hb.2.2 r hrb).2.2 _
    show fv m S c (m (m (PA + 1 + r) + 1 + ω)) = m (m (PB + 1 + r) + 1 + fv m S c ω)
    rw [e1, hfv, show fv m S c ω = (σ ⟨ω, hω⟩ ⟨c, hc⟩ : ℕ) from hfv ⟨ω, hω⟩, e2]
    exact h1

/-- The instruction bound of the test of one candidate (degrees `t`, `t'`, `|a| ≤ na`). -/
def testTime (t t' na : ℕ) : ℕ := 5 * t' + 13 * t + 32 * (na * t) + 13

/-- **The test of one candidate `c`**: it sets `flag = 1` and `cf = c` iff `f_c = (ω ↦ σ_ω c)`
is injective and intertwines `a` with `b`. -/
theorem test_exec {w : ℕ} {t t' S Z PA PB c : ℕ} {a : List (Equiv.Perm (Fin t))}
    {b : List (Equiv.Perm (Fin t'))} (σ : Fin t → Equiv.Perm (Fin t')) (y : Data 88)
    (hT : 0 < t) (hc : c < t') (hS : y.regs sigB = S) (hZ : y.regs seenB = Z)
    (hpa : y.regs pa = PA) (hpb : y.regs pb = PB) (htt : y.regs tt = t) (htt2 : y.regs tt2 = t')
    (hcc : y.regs cc = c) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hqlim : y.regs qlim = min a.length b.length * t)
    (hsig : ∀ ω : Fin t, PermAt w y.mem (y.mem (S + ω)) (σ ω) Z) (hSZ : S + t ≤ Z)
    (ha : PermListAt w y.mem PA a Z) (hb : PermListAt w y.mem PB b Z)
    (hfit : Fits w (Z + t' + min a.length b.length * t)) :
    ∃ z, ExecWithin w testCode y z (testTime t t' a.length) ∧
      (Function.Injective (fun ω => σ ω ⟨c, hc⟩) ∧ Intertw a b (fun ω => σ ω ⟨c, hc⟩) →
        z.regs flag = 1 ∧ z.regs cf = c) ∧
      (¬(Function.Injective (fun ω => σ ω ⟨c, hc⟩) ∧ Intertw a b (fun ω => σ ω ⟨c, hc⟩)) →
        z.regs flag = y.regs flag ∧ z.regs cf = y.regs cf) ∧
      (∀ c' < Z, z.mem c' = y.mem c') ∧
      ∀ r : Fin 88, r.val < 40 → r ≠ ok → r ≠ vv → r ≠ om → r ≠ qq → r ≠ rr → r ≠ t1 →
        r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ uu → r ≠ flag → r ≠ cf → z.regs r = y.regs r := by
  have hmin := min_le_left a.length b.length
  have hQ : min a.length b.length * t ≤ a.length * t := Nat.mul_le_mul_right _ hmin
  unfold testCode
  wram_exec [hone]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁v : y₁.regs vv = 0 := by subst hy₁; wram_simp
  have hZ₀ : ZInv y₁ Z y₁.mem (y₁.regs vv) y₁ := by
    rw [hy₁v]; exact ⟨fun _ _ _ _ => rfl, fun k hk => absurd hk (by simp), fun _ _ => rfl⟩
  obtain ⟨z₁, hz₁, ⟨zk₁, zz₁, zr₁⟩, -⟩ := ExecWithin.loop_count (index := vv) (limit := tt2)
    (N := t') (body := zeroBody) (ZInv y₁ Z y₁.mem)
    (fun u hu => (hu.1 tt2 (by decide) (by decide) (by decide)).trans (by subst hy₁; wram_simp [htt2]))
    (zero_step (by subst hy₁; wram_simp [hZ]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [hzero]) (hfit.of_le (by omega))) (by omega) hZ₀
  rw [hy₁v, Nat.sub_zero] at hz₁
  refine WP.of_execWithin hz₁ ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have m₁ : ∀ x < Z, z₁.mem x = y.mem x := fun x hx => by
    rw [zr₁ x (by omega), em₁]
  have k₁ : ∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ vv → r ≠ ok → z₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃; rw [zk₁ r hr h₁ h₂]; subst hy₁; wram_simp
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have k₂ : ∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ vv → r ≠ ok → r ≠ om →
      y₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄; subst hy₂; wram_simp; exact k₁ r hr h₁ h₂ h₃
  have hy₂o : y₂.regs om = 0 := by subst hy₂; wram_simp
  have hy₂ok : y₂.regs ok = 1 := by
    subst hy₂; wram_simp; rw [zk₁ ok (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have hsig₂ : ∀ ω : Fin t, PermAt w y₂.mem (y₂.mem (S + ω)) (σ ω) Z := by
    intro ω; rw [em₂]; have hω := ω.2
    rw [m₁ _ (by omega)]; exact (hsig ω).mono_mem m₁
  have hval : ∀ k < t, fv y₂.mem S c k < t' := by
    intro k hk; have := (hsig₂ ⟨k, hk⟩).apply_lt hc; exact this
  have hcell : ∀ k < t, S + k < Z ∧ y₂.mem (S + k) + 1 + c < Z := by
    intro k hk
    have : y₂.mem (S + k) + 1 + t' ≤ Z := (hsig₂ ⟨k, hk⟩).1
    exact ⟨by omega, by omega⟩
  have hJ₀ : JInv y₂ S Z t' c y₂.mem (y₂.regs om) y₂ := by
    rw [hy₂o]
    refine ⟨fun _ _ _ _ _ _ _ => rfl, fun _ => hy₂ok,
      fun h => (h fun x hx _ _ _ => absurd hx (by simp)).elim, fun v hv => ?_, fun _ _ => rfl⟩
    rw [em₂, zz₁ v hv]
    exact ⟨fun _ _ hx => absurd hx (by simp), fun _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨zk₂, zi1, zi0, -, zr₂⟩, -⟩ := ExecWithin.loop_count (index := om)
    (limit := tt) (N := t) (body := injBody) (JInv y₂ S Z t' c y₂.mem)
    (fun u hu => (hu.1 tt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
      ((k₂ tt (by decide) (by decide) (by decide) (by decide) (by decide)).trans htt))
    (inj_step ((k₂ sigB (by decide) (by decide) (by decide) (by decide) (by decide)).trans hS)
      ((k₂ seenB (by decide) (by decide) (by decide) (by decide) (by decide)).trans hZ)
      ((k₂ cc (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcc)
      ((k₂ one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
      ((k₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero)
      hval hcell (hfit.of_le (by omega))) (by omega) hJ₀
  rw [hy₂o, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  have m₂ : ∀ x < Z, z₂.mem x = y.mem x := fun x hx => by
    rw [zr₂ x (Or.inl hx), em₂, m₁ x hx]
  have k₃ : ∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ t2 → r ≠ uu → r ≠ vv → r ≠ ok → r ≠ om →
      z₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆; rw [zk₂ r hr h₁ h₂ h₃ h₅ h₆]; exact k₂ r hr h₁ h₄ h₅ h₆
  have hm2 : ∀ x < Z, z₂.mem x = y₂.mem x := fun x hx => by rw [m₂ x hx, em₂, m₁ x hx]
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  have hy₃q : y₃.regs qq = 0 := by subst hy₃; wram_simp
  have k₄ : ∀ r : Fin 88, r.val < 40 → r ≠ t1 → r ≠ t2 → r ≠ uu → r ≠ vv → r ≠ ok → r ≠ om →
      r ≠ qq → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇; subst hy₃; wram_simp; exact k₃ r hr h₁ h₂ h₃ h₄ h₅ h₆
  have hsig₃ : ∀ ω : Fin t, PermAt w y₃.mem (y₃.mem (S + ω)) (σ ω) Z := by
    intro ω; rw [em₃]; have hω := ω.2
    rw [m₂ _ (by omega)]; exact (hsig ω).mono_mem m₂
  have ha₃ : PermListAt w y₃.mem PA a Z := by rw [em₃]; exact ha.mono_mem m₂
  have hb₃ : PermListAt w y₃.mem PB b Z := by rw [em₃]; exact hb.mono_mem m₂
  have hfv₃ : ∀ k < t, fv y₃.mem S c k = fv y₂.mem S c k := by
    intro k hk
    have : y₂.mem (S + k) + 1 + t' ≤ Z := (hsig₂ ⟨k, hk⟩).1
    unfold fv; rw [em₃, hm2 (S + k) (by omega), hm2 _ (by omega)]
  have e₃ : y₃.regs ok = z₂.regs ok := by subst hy₃; wram_simp
  have hokv : y₃.regs ok = 0 ∨ y₃.regs ok = 1 := by
    by_cases hI : ∀ x < t, ∀ y < t, fv y₂.mem S c x = fv y₂.mem S c y → x = y
    · right; rw [e₃]; exact zi1 hI
    · left; rw [e₃]; exact zi0 hI
  have hQ₀ : QInv y₃ S PA PB t c y₃.mem (y₃.regs qq) y₃ := by
    rw [hy₃q]
    refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun h => h.1, fun h => ?_, rfl⟩
    rcases hokv with e | e
    · exact e
    · exact absurd ⟨e, fun q hq => absurd hq (by simp)⟩ h
  have hcellA : ∀ q < min a.length b.length * t, PA + 1 + q / t < Z ∧
      y₃.mem (PA + 1 + q / t) + 1 + q % t < Z ∧
      y₃.mem (y₃.mem (PA + 1 + q / t) + 1 + q % t) < t := by
    intro q hq
    have hr : q / t < a.length := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hT).2 hq) hmin
    have hω := Nat.mod_lt q hT
    have hP := ha₃.2.2 _ hr
    have hb1 := hP.1
    have ha1 := ha₃.1
    exact ⟨by omega, by omega, hP.apply_lt hω⟩
  have hcellS : ∀ k < t, S + k < Z ∧ y₃.mem (S + k) + 1 + c < Z := by
    intro k hk
    have : y₃.mem (S + k) + 1 + t' ≤ Z := (hsig₃ ⟨k, hk⟩).1
    exact ⟨by omega, by omega⟩
  have hcellB : ∀ q < min a.length b.length * t, PB + 1 + q / t < Z ∧
      y₃.mem (PB + 1 + q / t) + 1 + fv y₃.mem S c (q % t) < Z := by
    intro q hq
    have hr : q / t < b.length :=
      lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hT).2 hq) (min_le_right _ _)
    have hω := Nat.mod_lt q hT
    have hP := hb₃.2.2 _ hr
    have hb1 := hP.1
    have hb2 := hb₃.1
    have hv : fv y₃.mem S c (q % t) < t' := (hsig₃ ⟨q % t, hω⟩).apply_lt hc
    exact ⟨by omega, by omega⟩
  obtain ⟨z₃, hz₃, ⟨zk₃, zo1, zo0, zm₃⟩, -⟩ := ExecWithin.loop_count (index := qq)
    (limit := qlim) (N := min a.length b.length * t) (body := intBody)
    (QInv y₃ S PA PB t c y₃.mem)
    (fun u hu => (hu.1 qlim (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ((k₄ qlim (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hqlim))
    (int_step ((k₄ sigB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hS)
      ((k₄ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hpa)
      ((k₄ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hpb)
      ((k₄ tt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans htt)
      ((k₄ cc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hcc)
      ((k₄ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hone)
      ((k₄ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hzero) hT hcellA hcellS hcellB (hfit.of_le (by omega)))
    (by omega) hQ₀
  rw [hy₃q, Nat.sub_zero] at hz₃
  refine WP.of_execWithin hz₃ ?_
  have hinj : (∀ x < t, ∀ y < t, fv y₂.mem S c x = fv y₂.mem S c y → x = y) ↔
      (∀ x < t, ∀ y < t, fv y₃.mem S c x = fv y₃.mem S c y → x = y) := by
    constructor
    · intro h x hx y hy hxy
      exact h x hx y hy (by rw [← hfv₃ x hx, ← hfv₃ y hy]; exact hxy)
    · intro h x hx y hy hxy
      exact h x hx y hy (by rw [hfv₃ x hx, hfv₃ y hy]; exact hxy)
  have hcrit : z₃.regs ok = 1 ↔ (Function.Injective (fun ω => σ ω ⟨c, hc⟩) ∧
      Intertw a b (fun ω => σ ω ⟨c, hc⟩)) := by
    rw [← test_iff σ hT hc hsig₃ ha₃ hb₃]
    constructor
    · intro h1
      by_cases hh : y₃.regs ok = 1 ∧ ∀ q < min a.length b.length * t, IP y₃.mem S PA PB t c q
      · refine ⟨hinj.1 ?_, hh.2⟩
        by_contra hn
        have := zi0 hn
        rw [← e₃] at this
        omega
      · have := zo0 hh; omega
    · rintro ⟨h1, h2⟩
      exact zo1 ⟨by rw [e₃]; exact zi1 (hinj.2 h1), h2⟩
  have z₃one : z₃.regs one = 1 := (zk₃ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ((k₄ one (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
  have z₃cc : z₃.regs cc = c := (zk₃ cc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ((k₄ cc (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcc)
  have z₃keep : ∀ r : Fin 88, r.val < 40 → r ≠ ok → r ≠ vv → r ≠ om → r ≠ qq → r ≠ rr →
      r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ uu → z₃.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [zk₃ r hr h₅ h₆ h₇ h₈ h₉ h₁ h₄]; exact k₄ r hr h₆ h₇ h₁₀ h₂ h₁ h₃ h₄
  have m₃ : ∀ x < Z, z₃.mem x = y.mem x := fun x hx => by
    rw [zm₃, em₃, m₂ x hx]
  have z₃flag : z₃.regs flag = y.regs flag := z₃keep flag (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have z₃cf : z₃.regs cf = y.regs cf := z₃keep cf (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  wram_exec [z₃one, z₃cc]
  · refine ⟨by unfold testTime; omega, fun _ => ⟨by wram_simp, by wram_simp⟩,
      fun hn => absurd (hcrit.1 hc) hn, fun x hx => by wram_simp; exact m₃ x hx,
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_⟩
    wram_simp; exact z₃keep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  · refine ⟨by unfold testTime; omega, fun h => absurd (hcrit.2 h) hc,
      fun _ => ⟨by wram_simp [z₃flag], by wram_simp [z₃cf]⟩,
      fun x hx => by wram_simp; exact m₃ x hx, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_⟩
    wram_simp; exact z₃keep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀


/-! #### The search over the candidates -/

/-- One candidate: test it unless the search already succeeded. -/
def candBody : Code .standard 88 := ram[
  if flag = zero then [ ⟪testCode⟫ ] else [ ok ← ok ]; cc ← cc + one ]

/-- All candidates `c < t'`. -/
def candLoop : Code .standard 88 := .loop (.lt cc tt2) candBody

/-- The test of a candidate on natural numbers (`false` for `c ≥ t'`). -/
def candTest {t t' : ℕ} (a : List (Equiv.Perm (Fin t))) (b : List (Equiv.Perm (Fin t')))
    (ht : 0 < t) (c : ℕ) : Bool :=
  if hc : c < t' then betaTest a b (betaCand a b ⟨0, ht⟩ ⟨c, hc⟩) else false

private def KInv (y₀ : Data 88) {t t' : ℕ} (a : List (Equiv.Perm (Fin t)))
    (b : List (Equiv.Perm (Fin t'))) (ht : 0 < t) (Z : ℕ) (c : ℕ) (y : Data 88) : Prop :=
  (∀ r : Fin 88, r.val < 40 → r ≠ ok → r ≠ vv → r ≠ om → r ≠ qq → r ≠ rr → r ≠ t1 →
      r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ uu → r ≠ flag → r ≠ cf → r ≠ cc →
      y.regs r = y₀.regs r) ∧
    ((List.range c).find? (candTest a b ht) = none → y.regs flag = 0) ∧
    (∀ c₀, (List.range c).find? (candTest a b ht) = some c₀ →
      y.regs flag = 1 ∧ y.regs cf = c₀) ∧
    ∀ x < Z, y.mem x = y₀.mem x

private theorem cand_step {w : ℕ} {t t' S Z PA PB : ℕ} {a : List (Equiv.Perm (Fin t))}
    {b : List (Equiv.Perm (Fin t'))} (ht : 0 < t) (htt' : t = t') {y₀ : Data 88}
    (hS : y₀.regs sigB = S) (hZ : y₀.regs seenB = Z) (hpa : y₀.regs pa = PA)
    (hpb : y₀.regs pb = PB) (htt : y₀.regs tt = t) (htt2 : y₀.regs tt2 = t')
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hqlim : y₀.regs qlim = min a.length b.length * t)
    (hsig : ∀ ω : Fin t, PermAt w y₀.mem (y₀.mem (S + ω))
      (SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω)) Z)
    (hSZ : S + t ≤ Z) (ha : PermListAt w y₀.mem PA a Z) (hb : PermListAt w y₀.mem PB b Z)
    (hfit : Fits w (Z + t' + min a.length b.length * t)) (y : Data 88)
    (hy : KInv y₀ a b ht Z (y.regs cc) y) (hlt : y.regs cc < t') :
    ∃ z, ExecWithin w candBody y z (testTime t t' a.length + 4) ∧
      KInv y₀ a b ht Z (y.regs cc + 1) z ∧ z.regs cc = y.regs cc + 1 := by
  obtain ⟨c, hcc⟩ : ∃ c, y.regs cc = c := ⟨_, rfl⟩
  rw [hcc] at hy hlt ⊢
  obtain ⟨ykeep, ynone, ysome, ymem⟩ := hy
  have kp : ∀ r : Fin 88, r ∈ [sigB, seenB, pa, pb, tt, tt2, one, zero, qlim] →
      y.regs r = y₀.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ykeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
  have hstep := altF_find?_range_succ (candTest a b ht) c
  have hpc : candTest a b ht c = betaTest a b (betaCand a b ⟨0, ht⟩ ⟨c, hlt⟩) := by
    simp only [candTest, dite_eq_left hlt]
  have hcand : betaCand a b ⟨0, ht⟩ ⟨c, hlt⟩ = fun ω =>
      SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω) ⟨c, hlt⟩ := rfl
  have hbt : betaTest a b (betaCand a b ⟨0, ht⟩ ⟨c, hlt⟩) = true ↔
      (Function.Injective (fun ω =>
          SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω) ⟨c, hlt⟩) ∧
        Intertw a b (fun ω =>
          SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω) ⟨c, hlt⟩)) := by
    rw [altF_betaTest_iff, hcand]
    exact ⟨fun h => h.2, fun h => ⟨htt', h⟩⟩
  have f1 : Fits w (c + 1) := hfit.of_le (by omega)
  unfold candBody
  wram_exec [(kp zero (by simp)).trans hzero, hcc, (kp one (by simp)).trans hone]
  · -- not found yet: test
    have hnone : (List.range c).find? (candTest a b ht) = none := by
      cases e : (List.range c).find? (candTest a b ht) with
      | none => rfl
      | some c₀ => have := (ysome c₀ e).1; omega
    wram_call (test_exec (fun ω =>
        SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω)) y ht hlt
        ((kp sigB (by simp)).trans hS) ((kp seenB (by simp)).trans hZ)
        ((kp pa (by simp)).trans hpa) ((kp pb (by simp)).trans hpb)
        ((kp tt (by simp)).trans htt) ((kp tt2 (by simp)).trans htt2) hcc
        ((kp one (by simp)).trans hone) ((kp zero (by simp)).trans hzero)
        ((kp qlim (by simp)).trans hqlim)
        (fun ω => by have hω := ω.2; rw [ymem _ (by omega)]; exact (hsig ω).mono_mem ymem)
        hSZ (ha.mono_mem ymem) (hb.mono_mem ymem) hfit)
      with z ⟨htrue, hfalse, hzmem, hzkeep⟩
    have zone : z.regs one = 1 := (hzkeep one (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans ((kp one (by simp)).trans hone)
    have zcc : z.regs cc = c := (hzkeep cc (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hcc
    wram_exec [zone, zcc]
    refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_, fun hn => ?_,
      fun c₀ hc₀ => ?_, fun x hx => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [hzkeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂]
      exact ykeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    · rw [hstep, hnone, Option.none_or] at hn
      have hf : ¬(betaTest a b (betaCand a b ⟨0, ht⟩ ⟨c, hlt⟩) = true) := by
        intro h; rw [ite_eq_left (by rw [hpc]; exact h)] at hn; simp at hn
      wram_simp
      rw [(hfalse (fun h => hf (hbt.2 h))).1, ynone hnone]
    · rw [hstep, hnone, Option.none_or] at hc₀
      have hp : betaTest a b (betaCand a b ⟨0, ht⟩ ⟨c, hlt⟩) = true := by
        by_contra h; rw [ite_eq_right (by rw [hpc]; exact h)] at hc₀; simp at hc₀
      rw [ite_eq_left (by rw [hpc]; exact hp)] at hc₀
      obtain ⟨e1, e2⟩ := htrue (hbt.1 hp)
      have : c₀ = c := by simpa using hc₀.symm
      exact ⟨by wram_simp; exact e1, by wram_simp; rw [e2, this]⟩
    · wram_simp
      rw [hzmem x hx, ymem x hx]
  · -- found: skip
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, (List.range c).find? (candTest a b ht) = some c₀ := by
      cases e : (List.range c).find? (candTest a b ht) with
      | none => exact absurd (ynone e) hc
      | some c₀ => exact ⟨c₀, rfl⟩
    refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_, fun hn => ?_,
      fun c₁ hc₁ => ?_, fun x hx => by wram_simp; exact ymem x hx⟩,
      by wram_simp [(kp one (by simp)).trans hone]⟩
    · wram_simp; exact ykeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    · rw [hstep, hc₀] at hn; simp at hn
    · rw [hstep, hc₀] at hc₁
      simp only [Option.some_or, Option.some.injEq] at hc₁
      obtain ⟨e1, e2⟩ := ysome c₀ hc₀
      exact ⟨by wram_simp; exact e1, by wram_simp; rw [e2, hc₁]⟩


/-! #### The front part and the program -/

/-- The instruction bound of `front`. -/
def frontTime (t t' na : ℕ) : ℕ :=
  PermOne.time t' + OrbitTransversalW.time t na + t * (entryTime t t' + 2) + 5 * t + 40

/-- The cells used by `front`. -/
def frontAlloc (t t' : ℕ) : ℕ := t' + 1 + OrbitTransversalW.alloc t + t + t * entryAlloc t t'

/-- **The front part**: the identity, the orbit list of `0` under `⟨a⟩`, and the table of the
values `σ_ω = SLP.eval b (transProg L ω)` (each a fresh block or the identity). -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 88) {t t' f : ℕ}
    {a : List (Equiv.Perm (Fin t))} {b : List (Equiv.Perm (Fin t'))} (ht : 0 < t)
    (hf : x.regs frontier = f) (htt : x.regs tt = t) (htt2 : x.regs tt2 = t')
    (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (ha : PermListAt w x.mem (x.regs pa) a f) (hb : PermListAt w x.mem (x.regs pb) b f)
    (hfit : Fits w (f + frontAlloc t t')) :
    ∃ y, ExecWithin w front x y (frontTime t t' a.length) ∧
      (∀ ω : Fin t, PermAt w y.mem (y.mem (y.regs sigB + ω))
        (SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω))
        (y.regs frontier)) ∧
      f ≤ y.regs sigB ∧ y.regs sigB + t ≤ y.regs frontier ∧
      y.regs frontier ≤ f + frontAlloc t t' ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin 88, r ∈ [pa, pb, tt, tt2, one, zero, flag] → y.regs r = x.regs r := by
  have hfa : frontAlloc t t' = t' + 1 + OrbitTransversalW.alloc t + t + t * entryAlloc t t' := rfl
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have f1 : Fits w (f + PermOne.alloc t') := hfit.of_le (by unfold PermOne.alloc; omega)
  have haf := ha.1
  have hbf := hb.1
  unfold front
  wram_exec [htt2, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermOne.exec (y₁.comap b12) (N := t') (f := f)
      (by show y₁.regs oFr = f; subst hy₁; wram_simp) (by show y₁.regs oN = t'; subst hy₁; wram_simp)
      f1)
    renamed (bnk_injective _) with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have hres₁' : z₁.regs oRes = f := hres₁
  have hP₁r : PermAt w z₁.mem f (1 : Equiv.Perm (Fin t')) (z₁.regs oFr) := hP₁
  have hfr₁' : z₁.regs oFr ≤ f + PermOne.alloc t' := hfr₁
  have hfr₁e : z₁.regs oFr = f + t' + 1 := by
    have := hP₁r.1; unfold PermOne.alloc at hfr₁'; omega
  have hI : PermAt w z₁.mem f (1 : Equiv.Perm (Fin t')) (f + t' + 1) := by
    rw [← hfr₁e]; exact hP₁r
  have k₁ : ∀ r : Fin 88, r.val < 40 → z₁.regs r = y₁.regs r :=
    fun r hr => hframe₁ r fun j => bnk_ne _ j r hr
  have z₁keep : ∀ r : Fin 88, r.val < 40 → r ≠ two → r ≠ three → r ≠ cf →
      z₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃; rw [k₁ r hr]; subst hy₁; wram_simp
  have m₁ : ∀ c < f, z₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have f2 : Fits w (f + t' + 1 + OrbitTransversalW.alloc t) := hfit.of_le (by omega)
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r
  wram_exec [hres₁', hfr₁e, z₁keep pa (by decide) (by decide) (by decide) (by decide),
    z₁keep tt (by decide) (by decide) (by decide) (by decide), htt,
    z₁keep zero (by decide) (by decide) (by decide) (by decide), hzero]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (OrbitTransversalW.exec (y₂.comap b47) (N := t) (S := a) (β := ⟨0, ht⟩)
      (f := f + t' + 1)
      (by show y₂.regs gFr = f + t' + 1; subst hy₂; wram_simp)
      (by show y₂.regs gNn = t; subst hy₂; wram_simp)
      (by show y₂.regs gBp = 0; subst hy₂; wram_simp)
      (by show PermListAt w y₂.mem (y₂.regs gPg) a (f + t' + 1); rw [em₂]; subst hy₂; wram_simp
          exact (ha.mono_mem m₁).mono (by omega))
      f2)
    renamed (bnk_injective _) with z₂ ⟨⟨hres₂, horb₂, -, hlo₂, hhi₂, hmem₂, -, -, -⟩, hframe₂⟩
  obtain ⟨FL, hFL⟩ : ∃ v, z₂.regs gFr = v := ⟨_, rfl⟩
  have hres₂' : z₂.regs gRes = f + t' + 1 := hres₂
  have horb₂' : OrbitListAt w z₂.mem (f + t' + 1) a
      (PermGroup.orbitTransversal a ⟨0, ht⟩) FL := by rw [← hFL]; exact horb₂
  have hlo₂' : f + t' + 1 + 1 + 4 * t ≤ FL := by rw [← hFL]; exact hlo₂
  have hhi₂' : FL ≤ f + t' + 1 + OrbitTransversalW.alloc t := by rw [← hFL]; exact hhi₂
  have hlen₂ : z₂.mem (f + t' + 1) = (PermGroup.orbitTransversal a ⟨0, ht⟩).length := horb₂'.2.1
  have k₂ : ∀ r : Fin 88, r.val < 40 → z₂.regs r = y₂.regs r :=
    fun r hr => hframe₂ r fun j => bnk_ne _ j r hr
  have z₂keep : ∀ r : Fin 88, r.val < 40 → r ≠ two → r ≠ three → r ≠ cf → r ≠ idp →
      r ≠ frontier → z₂.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅; rw [k₂ r hr]; subst hy₂; wram_simp; exact z₁keep r hr h₁ h₂ h₃
  have z₂tt : z₂.regs tt = t := (z₂keep tt (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans htt
  have m₂ : ∀ c < f + t' + 1, z₂.mem c = z₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hfS : Fits w (FL + t) := hfit.of_le (by omega)
  have z₂idp : z₂.regs idp = f := by rw [k₂ idp (by decide)]; subst hy₂; wram_simp
  have z₂one : z₂.regs one = 1 := (z₂keep one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hone
  have z₂two : z₂.regs two = 2 := by
    rw [k₂ two (by decide)]; subst hy₂; wram_simp; rw [k₁ two (by decide)]; subst hy₁; wram_simp
  have z₂three : z₂.regs three = 3 := by
    rw [k₂ three (by decide)]; subst hy₂; wram_simp; rw [k₁ three (by decide)]; subst hy₁; wram_simp
  clear hframe₂ hmem₂ horb₂ hlo₂ hhi₂ hres₂ k₂
  wram_exec [hres₂', hFL, hlen₂, z₂tt]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃om : y₃.regs om = 0 := by subst hy₃; wram_simp
  have hF₀ : y₃.regs sigB = FL ∧ y₃.regs tt = t ∧ y₃.regs idp = f ∧ y₃.regs one = 1 ∧
      (∀ k < y₃.regs om, y₃.mem (FL + k) = f) ∧
      ∀ c, ¬(FL ≤ c ∧ c < FL + y₃.regs om) → y₃.mem c = y₃.mem c := by
    refine ⟨by subst hy₃; wram_simp, by subst hy₃; wram_simp [z₂tt], by subst hy₃; wram_simp [z₂idp],
      by subst hy₃; wram_simp [z₂one], fun k hk => by rw [hy₃om] at hk; omega, fun _ _ => rfl⟩
  obtain ⟨z₃, hz₃, ⟨-, -, -, -, hfill, hfout⟩, -⟩ := ExecWithin.loop_count (index := om)
    (limit := tt) (N := t) (body := fillBody)
    (fun j u => u.regs sigB = FL ∧ u.regs tt = t ∧ u.regs idp = f ∧ u.regs one = 1 ∧
      (∀ k < j, u.mem (FL + k) = f) ∧ ∀ c, ¬(FL ≤ c ∧ c < FL + j) → u.mem c = y₃.mem c)
    (fun u hu => hu.2.1) (fill_step hfS) (by omega) hF₀
  rw [hy₃om, Nat.sub_zero] at hz₃
  refine WP.of_execWithin hz₃ ?_
  have r₃ : ∀ r : Fin 88, r ≠ t1 → r ≠ om → z₃.regs r = y₃.regs r := by
    intro r h₁ h₂
    refine hz₃.regs_eq ?_
    simp only [fillBody, Code.Preserves, Op.dest_bin]
    refine ⟨fun e => h₁ (Option.some.inj e).symm, by simp [Op.dest], fun e => h₂ (Option.some.inj e).symm⟩
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  have y₃r : ∀ r : Fin 88, r ≠ orb → r ≠ frontier → r ≠ olen → r ≠ sigB → r ≠ t1 → r ≠ om →
      y₃.regs r = z₂.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆; subst hy₃; wram_simp
  wram_exec
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = z₃.mem := by subst hy₄; rfl
  have y₄r : ∀ r : Fin 88, r ≠ kk → r ≠ t1 → r ≠ om → y₄.regs r = y₃.regs r := by
    intro r h₁ h₂ h₃; subst hy₄; wram_simp; exact r₃ r h₂ h₃
  have y₄kk : y₄.regs kk = 0 := by subst hy₄; wram_simp
  have y₄sig : y₄.regs sigB = FL := by
    rw [y₄r sigB (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  have y₄fr : y₄.regs frontier = FL + t := by
    rw [y₄r frontier (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [z₂tt]
  have y₄orb : y₄.regs orb = f + t' + 1 := by
    rw [y₄r orb (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  have y₄olen : y₄.regs olen = (PermGroup.orbitTransversal a ⟨0, ht⟩).length := by
    rw [y₄r olen (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  have y₄z : ∀ r : Fin 88, r.val < 40 → r ≠ two → r ≠ three → r ≠ cf → r ≠ idp →
      r ≠ frontier → r ≠ orb → r ≠ olen → r ≠ sigB → r ≠ t1 → r ≠ om → r ≠ kk →
      y₄.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
    rw [y₄r r h₁₁ h₉ h₁₀, y₃r r h₆ h₅ h₇ h₈ h₉ h₁₀]; exact z₂keep r hr h₁ h₂ h₃ h₄ h₅
  have y₄id : ∀ r : Fin 88, r ∈ [tt2, one, two, three, idp, pb] → y₄.regs r = z₂.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [y₄r _ (by decide) (by decide) (by decide)]; exact y₃r _ (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
  -- memory below `FL` is that of `z₂`
  have m₄ : ∀ c < FL, y₄.mem c = z₂.mem c := fun c hc => by
    rw [em₄, hfout c (by omega), em₃]
  have m₄f : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [m₄ c (by omega), m₂ c (by omega), m₁ c hc]
  set L := PermGroup.orbitTransversal a ⟨0, ht⟩ with hL
  have hLt : L.length ≤ t := PermGroup.length_orbitTransversal_le a ⟨0, ht⟩
  have hE : Fits w (FL + t + t * entryAlloc t t') := hfit.of_le (by omega)
  have hI₄ : PermAt w y₄.mem (y₄.regs idp) (1 : Equiv.Perm (Fin t')) FL := by
    rw [y₄id idp (by simp), z₂idp]
    refine ((hI.mono_mem fun c hc => ?_).mono (by omega))
    rw [m₄ c (by omega), m₂ c hc]
  have hb₄ : PermListAt w y₄.mem (y₄.regs pb) b FL := by
    rw [y₄id pb (by simp), z₂keep pb (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact (hb.mono_mem m₄f).mono (by omega)
  have horb₄ : OrbitListAt w y₄.mem (y₄.regs orb) a L FL := by
    rw [y₄orb]; exact horb₂'.mono_mem m₄
  have hE₀ : EInv w y₄ b L FL (entryAlloc t t') (y₄.regs kk) y₄ := by
    rw [y₄kk]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, by omega, by omega, fun _ _ => rfl, fun ω => ?_⟩
    have hω := ω.2
    have hcell : y₄.mem (FL + ω) = f := by rw [em₄]; exact hfill ω hω
    have hnil : PermGroup.transProg (L.take 0) ω = [] := by simp [PermGroup.transProg]
    rw [hcell, hnil, SLP.eval_nil, y₄fr]
    refine ⟨(hI.mono_mem fun c hc => ?_).mono (by omega), Or.inl (by omega)⟩
    rw [m₄ c (by omega), m₂ c hc]
  obtain ⟨z₄, hz₄, ⟨zk₄, zlo₄, zhi₄, zm₄, ztab₄⟩, -⟩ := ExecWithin.loop_count (index := kk)
    (limit := olen) (N := L.length) (body := entryBody) (EInv w y₄ b L FL (entryAlloc t t'))
    (fun u hu => (hu.1 olen (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans y₄olen)
    (entry_step hw rfl y₄sig ((y₄id tt2 (by simp)).trans ((z₂keep tt2 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans htt2))
      ((y₄id one (by simp)).trans z₂one) ((y₄id two (by simp)).trans z₂two)
      ((y₄id three (by simp)).trans z₂three) hb₄ hI₄ horb₄
      (PermGroup.nodup_orbitTransversal a ⟨0, ht⟩) hLt
      (PermGroup.length_prog_orbitTransversal_le a ⟨0, ht⟩) hE)
    (by omega) hE₀
  rw [y₄kk, Nat.sub_zero] at hz₄
  refine WP.of_execWithin hz₄ ?_
  rw [List.take_length] at ztab₄
  have z₄sig : z₄.regs sigB = FL := (zk₄ sigB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans y₄sig
  have hLE : L.length * entryAlloc t t' ≤ t * entryAlloc t t' := Nat.mul_le_mul_right _ hLt
  have hLT : L.length * (entryTime t t' + 2) ≤ t * (entryTime t t' + 2) :=
    Nat.mul_le_mul_right _ hLt
  refine ⟨by unfold frontTime; omega, fun ω => by rw [z₄sig]; exact (ztab₄ ω).1, by omega,
    by omega, by omega, fun c hc => by rw [zm₄ c (by omega), m₄f c hc], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [zk₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
     exact y₄z _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))


/-- `min |a| |b|` (as `la - (la - lb)`), the bound of the flattened intertwining test, and the
search over the candidates, run only when `t = t'` (otherwise no candidate passes). -/
def back : Code .standard 88 := ram[
  la ← *pa; lb ← *pb; mm ← la - lb; mm ← la - mm; qlim ← mm * tt;
  seenB ← frontier; cc ← #0; if tt = tt2 then [ ⟪candLoop⟫ ] else [ ok ← ok ] ]

/-- **The β-search** (refines `betaSearch`). -/
def program : Code .standard 88 := ram[
  one ← #1; zero ← #0; flag ← #0; if tt = zero then [ ok ← ok ] else [ ⟪front⟫; ⟪back⟫ ] ]

/-- **The instruction bound of the β-search**, for degrees `t`, `t'` and `|a| = na`: the orbit
list (`OrbitTransversalW`), one `SLPEvalPerm` (programs of length at most `2 t`) and one copy per
orbit point, and per candidate the test (`testTime t t' na = 5 t' + 13 t + 32 na t + 13`). -/
def time (t t' na : ℕ) : ℕ := frontTime t t' na + t' * (testTime t t' na + 6) + 30

/-- **The cells used by the β-search**: the identity, the orbit list, the table, the blocks of the
entries, the seen array, and room for `min |a| |b| · t`. -/
def alloc (t t' na : ℕ) : ℕ := frontAlloc t t' + t' + na * t

/-- **The β-search on the word RAM** (refines `betaSearch`). With `a` at `pa` and `b` at `pb`
(`PermListAt`, degrees `t` in `tt` and `t'` in `tt2`) below the frontier `f`, and
`f + alloc t t' |a|` fitting a word, the program sets `flag = 1` iff `betaSearch a b` is some `g`,
and then `g ω` is the entry `cf` of the permutation at the address in cell `sigB + ω` (the value
`σ_ω = SLP.eval b (transProg L ω)`, a fresh copy or the identity); the cells read lie below the
frontier. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 88) {t t' f : ℕ} {a : List (Equiv.Perm (Fin t))}
    {b : List (Equiv.Perm (Fin t'))} (hf : x.regs frontier = f) (htt : x.regs tt = t)
    (htt2 : x.regs tt2 = t') (ha : PermListAt w x.mem (x.regs pa) a f)
    (hb : PermListAt w x.mem (x.regs pb) b f) (hfit : Fits w (f + alloc t t' a.length)) :
    ∃ y, ExecWithin w program x y (time t t' a.length) ∧
      (betaSearch a b = none → y.regs flag = 0) ∧
      (∀ g, betaSearch a b = some g → y.regs flag = 1 ∧ ∀ ω : Fin t,
        y.mem (y.mem (y.regs sigB + ω) + 1 + y.regs cf) = g ω ∧
        y.regs sigB + ω < y.regs frontier ∧
        y.mem (y.regs sigB + ω) + 1 + y.regs cf < y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc t t' a.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs tt = t ∧ y.regs tt2 = t' := by
  have hal : alloc t t' a.length = frontAlloc t t' + t' + a.length * t := rfl
  have h1 : Fits w 1 := hfit.of_le (by have := ha.1; omega)
  unfold program back
  wram_exec [htt]
  · -- `t = 0`: no search
    have hnone : betaSearch a b = none := by
      unfold betaSearch; rw [dite_eq_right (by omega)]
    refine ⟨by unfold time; omega, fun _ => by wram_simp, fun g hg => by rw [hnone] at hg; simp at hg,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun c _ => by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [htt], by wram_simp [htt2]⟩
  · have ht : 0 < t := by omega
    refine WP.name fun y₀ hy₀ => ?_
    have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
    have k₀ : ∀ r : Fin 88, r ≠ one → r ≠ zero → r ≠ flag → y₀.regs r = x.regs r := by
      intro r h₁ h₂ h₃; subst hy₀; wram_simp
    wram_call (front_exec hw y₀ (t := t) (t' := t') (f := f) (a := a) (b := b) ht
        ((k₀ frontier (by decide) (by decide) (by decide)).trans hf)
        ((k₀ tt (by decide) (by decide) (by decide)).trans htt)
        ((k₀ tt2 (by decide) (by decide) (by decide)).trans htt2)
        (by subst hy₀; wram_simp) (by subst hy₀; wram_simp)
        (by rw [em₀, k₀ pa (by decide) (by decide) (by decide)]; exact ha)
        (by rw [em₀, k₀ pb (by decide) (by decide) (by decide)]; exact hb)
        (hfit.of_le (by omega)))
      with y₁ ⟨htab₁, hS₁, hSZ₁, hZ₁, hm₁, hk₁⟩
    obtain ⟨S, hS⟩ : ∃ v, y₁.regs sigB = v := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
    rw [hS, hZ] at htab₁
    rw [hS] at hS₁ hSZ₁
    rw [hZ] at hSZ₁ hZ₁
    have y₁r : ∀ r : Fin 88, r ∈ [pa, pb, tt, tt2, one, zero, flag] → y₁.regs r = y₀.regs r := hk₁
    have y₁pa : y₁.regs pa = x.regs pa := (y₁r pa (by simp)).trans
      (k₀ pa (by decide) (by decide) (by decide))
    have y₁pb : y₁.regs pb = x.regs pb := (y₁r pb (by simp)).trans
      (k₀ pb (by decide) (by decide) (by decide))
    have y₁tt : y₁.regs tt = t := (y₁r tt (by simp)).trans
      ((k₀ tt (by decide) (by decide) (by decide)).trans htt)
    have y₁tt2 : y₁.regs tt2 = t' := (y₁r tt2 (by simp)).trans
      ((k₀ tt2 (by decide) (by decide) (by decide)).trans htt2)
    have y₁flag : y₁.regs flag = 0 := (y₁r flag (by simp)).trans (by subst hy₀; wram_simp)
    have y₁one : y₁.regs one = 1 := (y₁r one (by simp)).trans (by subst hy₀; wram_simp)
    have y₁zero : y₁.regs zero = 0 := (y₁r zero (by simp)).trans (by subst hy₀; wram_simp)
    have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₀]
    have hla : y₁.mem (x.regs pa) = a.length := by rw [m₁ _ (by have := ha.1; omega)]; exact ha.2.1
    have hlb : y₁.mem (x.regs pb) = b.length := by rw [m₁ _ (by have := hb.1; omega)]; exact hb.2.1
    have hmin : a.length - (a.length - b.length) = min a.length b.length := Nat.sub_sub_eq_min _ _
    have hmt : min a.length b.length * t ≤ a.length * t :=
      Nat.mul_le_mul_right _ (min_le_left _ _)
    have fq : Fits w (min a.length b.length * t) := hfit.of_le (by omega)
    have fa : Fits w a.length := hfit.of_le (by have := ha.1; omega)
    wram_exec [y₁pa, y₁pb, hla, hlb, hmin, y₁tt, hZ, y₁tt2]
    · -- `t = t'`: the search over the candidates
      have htt' : t = t' := hc
      refine WP.name fun y₂ hy₂ => ?_
      have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
      have k₂ : ∀ r : Fin 88, r ≠ la → r ≠ lb → r ≠ mm → r ≠ qlim → r ≠ seenB → r ≠ cc →
          y₂.regs r = y₁.regs r := by
        intro r h₁ h₂ h₃ h₄ h₅ h₆; subst hy₂; wram_simp
      have hK₀ : KInv y₂ a b ht Z (y₂.regs cc) y₂ := by
        rw [show y₂.regs cc = 0 by subst hy₂; wram_simp]
        refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ => ?_,
          fun c₀ h => by simp at h, fun _ _ => rfl⟩
        rw [k₂ flag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact y₁flag
      have hsig₂ : ∀ ω : Fin t, PermAt w y₂.mem (y₂.mem (S + ω))
          (SLP.eval b (PermGroup.transProg (PermGroup.orbitTransversal a ⟨0, ht⟩) ω)) Z := by
        intro ω; rw [em₂]; exact htab₁ ω
      have ha₂ : PermListAt w y₂.mem (x.regs pa) a Z := by
        rw [em₂]; exact (ha.mono_mem m₁).mono (by omega)
      have hb₂ : PermListAt w y₂.mem (x.regs pb) b Z := by
        rw [em₂]; exact (hb.mono_mem m₁).mono (by omega)
      obtain ⟨z, hz, ⟨zk, znone, zsome, zm⟩, -⟩ := ExecWithin.loop_count (index := cc)
        (limit := tt2) (N := t') (body := candBody) (KInv y₂ a b ht Z)
        (fun u hu => (hu.1 tt2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans ((k₂ tt2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans y₁tt2))
        (cand_step ht htt' ((k₂ sigB (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hS) (by subst hy₂; wram_simp)
          ((k₂ pa (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans y₁pa)
          ((k₂ pb (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans y₁pb)
          ((k₂ tt (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans y₁tt)
          ((k₂ tt2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans y₁tt2)
          ((k₂ one (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans y₁one)
          ((k₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans y₁zero)
          (by subst hy₂; wram_simp)
          hsig₂ (by omega) ha₂ hb₂ (hfit.of_le (by omega)))
        (by rw [show y₂.regs cc = 0 by subst hy₂; wram_simp]; omega) hK₀
      rw [show y₂.regs cc = 0 by subst hy₂; wram_simp, Nat.sub_zero] at hz
      refine WP.of_execWithin hz ?_
      have hfind := altF_find?_finRange (n := t')
        (fun c => betaTest a b (betaCand a b ⟨0, ht⟩ c))
      have hcand : (fun j => if hj : j < t' then betaTest a b (betaCand a b ⟨0, ht⟩ ⟨j, hj⟩)
          else false) = candTest a b ht := rfl
      rw [hcand] at hfind
      have zr : ∀ r : Fin 88, r ∈ [sigB, frontier, pa, pb, tt, tt2] → z.regs r = y₁.regs r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [zk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)]
           exact k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      have e6 : t' * (testTime t t' a.length + 4 + 2) = t' * (testTime t t' a.length + 6) := by
        ring
      refine ⟨by unfold time; omega, fun hn => ?_, fun g hg => ?_, ?_, ?_, fun c hc => ?_, ?_, ?_,
        ?_, ?_⟩
      rotate_left 2
      · rw [zr frontier (by simp), hZ]; omega
      · rw [zr frontier (by simp), hZ, hal]; omega
      · rw [zm c (by omega), em₂, m₁ c hc]
      · rw [zr pa (by simp), y₁pa]
      · rw [zr pb (by simp), y₁pb]
      · rw [zr tt (by simp), y₁tt]
      · rw [zr tt2 (by simp), y₁tt2]
      · unfold betaSearch at hn
        rw [dite_eq_left ht] at hn
        have : (List.finRange t').find? (fun c => betaTest a b (betaCand a b ⟨0, ht⟩ c)) = none := by
          cases e : (List.finRange t').find? (fun c => betaTest a b (betaCand a b ⟨0, ht⟩ c)) with
          | none => rfl
          | some c₀ => rw [e] at hn; simp at hn
        rw [this, Option.map_none] at hfind
        exact znone hfind.symm
      · unfold betaSearch at hg
        rw [dite_eq_left ht] at hg
        obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hg
        rw [hc₀, Option.map_some] at hfind
        obtain ⟨zf, zc⟩ := zsome c₀ hfind.symm
        refine ⟨zf, fun ω => ?_⟩
        have hω := ω.2
        have hP := htab₁ ω
        have hPl := hP.1
        rw [zr sigB (by simp), hS, zr frontier (by simp), hZ, zc, zm (S + ω) (by omega), em₂,
          zm (y₁.mem (S + ω) + 1 + c₀) (by have := c₀.2; omega), em₂]
        refine ⟨hP.2.2 c₀, by omega, by have := c₀.2; omega⟩
    · -- `t ≠ t'`: no candidate passes
      have hnone : betaSearch a b = none := by
        unfold betaSearch
        rw [dite_eq_left ht]
        have : (List.finRange t').find? (fun c => betaTest a b (betaCand a b ⟨0, ht⟩ c)) = none := by
          rw [List.find?_eq_none]
          intro c _
          simp [betaTest, show t ≠ t' from hc]
        rw [this, Option.map_none]
      refine ⟨by unfold time; omega, fun _ => by wram_simp [y₁flag],
        fun g hg => by rw [hnone] at hg; simp at hg, by wram_simp; omega,
        by wram_simp; rw [hal]; omega, fun c hc => by wram_simp; exact m₁ c hc,
        by wram_simp [y₁pa], by wram_simp [y₁pb], by wram_simp [y₁tt], by wram_simp [y₁tt2]⟩

/-- **The β-search on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 88 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {t t' f : ℕ} {a : List (Equiv.Perm (Fin t))} {b : List (Equiv.Perm (Fin t'))}
    (hf : x.regs (g frontier) = f) (htt : x.regs (g tt) = t) (htt2 : x.regs (g tt2) = t')
    (ha : PermListAt w x.mem (x.regs (g pa)) a f) (hb : PermListAt w x.mem (x.regs (g pb)) b f)
    (hfit : Fits w (f + alloc t t' a.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time t t' a.length) ∧
      (betaSearch a b = none → y.regs (g flag) = 0) ∧
      (∀ g', betaSearch a b = some g' → y.regs (g flag) = 1 ∧ ∀ ω : Fin t,
        y.mem (y.mem (y.regs (g sigB) + ω) + 1 + y.regs (g cf)) = g' ω ∧
        y.regs (g sigB) + ω < y.regs (g frontier) ∧
        y.mem (y.regs (g sigB) + ω) + 1 + y.regs (g cf) < y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc t t' a.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g tt) = t ∧
      y.regs (g tt2) = t' ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf htt htt2 ha hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end BetaSearchW

end SingleExponentialLIP.WordRAM
