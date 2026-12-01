import ShortestVectorLIP.WordRAM.FactorLLL82.TrialDiv

/-!
# Trial divisions of (3.5) of [LLL82] on the word RAM, II

`TrialDivW.program` (`141` registers; `TrialDivOneW` of `TrialDiv.lean`, `TrimZ`, and `AppendW`,
`NilW` of `ListOps.lean` in low banks) computes the trial divisions
`trialDiv F g = F.foldl tdStep ([], g)` of the factoring algorithm (3.5) of [LLL82]
(`Factoring/Algorithm.lean`) exactly: from the empty list (`NilW`) and the cofactor `g`, for every
`q ∈ F` the degree of the cofactor (`TrimZ`) is the fuel of the trial divisions by `q`
(`TrialDivOneW`), and the copies of `q` collected are appended to the list (`AppendW`, a fresh
copy). No numbered statement of the paper is proved here.

## Costs

Under the hypotheses of `sz_callsTrialOne_bound` (a ghost polynomial `fp ≠ 0` divided by every
`q ∈ F` and by `g`, all nonzero factors not longer than `fp`), with `L = |fp|` and
`c = coeffBits (deg fp) ⌊log₂ ‖fp‖₁⌋`: every cofactor divides `fp` (`sz_trialDivOne_snd`), the
list collected has at most `n L` entries after `n` factors
(`TrialDivOneW.length_trialDivOne_fst_le`), and

* `TrialDivW.time |F| L c = |F| (TrimZ.time L + TrialDivOneW.time L L c + AppendW.time (|F| L) +
  30) + 14 ≤ 18000 (P + 1)⁷`,
* `TrialDivW.alloc |F| L c = 1 + |F| (2 + TrialDivOneW.alloc L L c + AppendW.alloc (|F| L)) ≤
  700 (P + 1)⁷`,

for `|F|, L, c ≤ P` (`time_le_poly`, `alloc_le_poly`). The program has `exec`, `exec_rename`, a
calling convention `call`, `call_exec`, and monotone costs.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace TrialDivW

/-- One step of the fold of `trialDiv`: the trial divisions of the cofactor by `q`, with the fuel
`deg` of the cofactor. -/
def tdStep (acc : List (List ℤ) × List ℤ) (q : List ℤ) : List (List ℤ) × List ℤ :=
  (acc.1 ++ (trialDivOne q (deg acc.2) acc.2).1, (trialDivOne q (deg acc.2) acc.2).2)

/-- `trialDiv` as a fold of `tdStep`. -/
theorem trialDiv_eq_foldl (F : List (List ℤ)) (g : List ℤ) :
    trialDiv F g = F.foldl tdStep ([], g) := rfl

/-- The fold over a prefix, one factor further. -/
theorem foldl_take_succ (F : List (List ℤ)) (s : List (List ℤ) × List ℤ) {n : ℕ}
    (hn : n < F.length) :
    (F.take (n + 1)).foldl tdStep s = tdStep ((F.take n).foldl tdStep s) (F.getD n []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hn]

/-- Raising the bound keeps a list of integer lists valid. -/
theorem listListAt_mono {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {L : List (List ℤ)} {f f' : ℕ}
    (h : IntListListAt w m p L f) (hf : f ≤ f') : IntListListAt w m p L f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- The degree is below the length. -/
theorem deg_le_length (l : List ℤ) : deg l ≤ l.length := by
  have := length_trim_le l
  unfold deg
  omega

/-- Input: the list of factors `F` (`IntListListAt`; preserved). -/
abbrev pF : Fin 141 := 122
/-- Input: the integer list `g` (`IntListAt`; preserved). -/
abbrev pg : Fin 141 := 123
/-- The radix (preserved). -/
abbrev beta : Fin 141 := 124
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 141 := 125
/-- The frontier. -/
abbrev frontier : Fin 141 := 126
/-- Output: the address of the factors collected (`IntListListAt`). -/
abbrev res : Fin 141 := 127
/-- Output: the address of the cofactor (`IntListAt`). -/
abbrev cof : Fin 141 := 128
/-- Constant one. -/
abbrev one : Fin 141 := 129
/-- The number `|F|` of factors. -/
abbrev nF : Fin 141 := 130
/-- The loop index. -/
abbrev ii : Fin 141 := 131
/-- Address scratch. -/
abbrev addr : Fin 141 := 132
/-- The pointer to `F[i]`. -/
abbrev pq : Fin 141 := 133
/-- The length of the cofactor. -/
abbrev lc : Fin 141 := 134
/-- The trimmed length of the cofactor (`TrimZ`; unused). -/
abbrev tl : Fin 141 := 135
/-- A pointer to the leading coefficient of the cofactor (`TrimZ`; unused). -/
abbrev ld : Fin 141 := 136
/-- The degree of the cofactor (`TrimZ`): the fuel. -/
abbrev dg : Fin 141 := 137
/-- The copies of `F[i]` (`TrialDivOneW`). -/
abbrev r1 : Fin 141 := 138
/-- The new cofactor (`TrialDivOneW`). -/
abbrev r2 : Fin 141 := 139
/-- The new list of factors (`AppendW`). -/
abbrev acc2 : Fin 141 := 140

/-- The bank of `TrialDivOneW`. -/
theorem h122 : 122 ≤ 141 := by norm_num
/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 141 := by norm_num
/-- The bank of `AppendW`. -/
theorem h15 : 15 ≤ 141 := by norm_num
/-- The bank of `NilW`. -/
theorem h4 : 4 ≤ 141 := by norm_num

/-- A register outside the bank of `TrialDivOneW`. -/
theorem nb122 (j : Fin 141) (hj : 122 ≤ j.val := by decide) : ∀ i, natBank h122 i ≠ j :=
  fun i => natBank_ne h122 hj i
/-- A register outside the bank of `TrimZ`. -/
theorem nb13 (j : Fin 141) (hj : 122 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register outside the bank of `AppendW`. -/
theorem nb15 (j : Fin 141) (hj : 122 ≤ j.val := by decide) : ∀ i, natBank h15 i ≠ j :=
  fun i => natBank_ne h15 (by omega) i
/-- A register outside the bank of `NilW`. -/
theorem nb4 (j : Fin 141) (hj : 122 ≤ j.val := by decide) : ∀ i, natBank h4 i ≠ j :=
  fun i => natBank_ne h4 (by omega) i

/-- One factor `q = F[i]`: the degree of the cofactor (`TrimZ`), the trial divisions by `q` with
that fuel (`TrialDivOneW`), and the concatenation of the factors collected (`AppendW`). -/
def body : Code .standard 141 := ram[
  addr ← pF + ii; addr ← addr + one; pq ← *addr;
  lc ← *cof;
  ⟪TrimZ.call h13 cof lc frontier tl ld dg⟫;
  ⟪TrialDivOneW.call h122 pq dg cof beta half frontier r1 r2⟫;
  ⟪AppendW.call h15 res r1 frontier acc2⟫;
  res ← acc2; cof ← r2;
  ii ← ii + one ]

/-- **The trial divisions** `trialDiv F g`: the empty list of factors (`NilW`), the cofactor `g`,
and one step per factor. -/
def program : Code .standard 141 := ram[
  one ← #1; nF ← *pF;
  ⟪NilW.call h4 frontier res⟫;
  cof ← pg; ii ← #0;
  while ii < nF do [ ⟪body⟫ ] ]

/-- The instruction bound of one factor, for `N` factors, divisors of length at most `L` whose
entries have at most `c` bits. -/
def stepTime (N L c : ℕ) : ℕ :=
  TrimZ.time L + TrialDivOneW.time L L c + AppendW.time (N * L) + 28

/-- The instruction bound. -/
def time (N L c : ℕ) : ℕ := N * (stepTime N L c + 2) + 14

/-- The cells allocated by one factor. -/
def stepAlloc (N L c : ℕ) : ℕ := 2 + TrialDivOneW.alloc L L c + AppendW.alloc (N * L)

/-- The cells allocated. -/
def alloc (N L c : ℕ) : ℕ := 1 + N * stepAlloc N L c

/-- The invariant after `n` factors: the state `(F.take n).foldl tdStep ([], g)` of the fold, the
cofactor dividing `f`. -/
def Inv (w AF Ag f E L : ℕ) (M₀ : ℕ → ℕ) (Fs : List (List ℤ)) (g fp : List ℤ) (n : ℕ)
    (y : Data 141) : Prop :=
  y.regs pF = AF ∧ y.regs pg = Ag ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs one = 1 ∧ y.regs nF = Fs.length ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + n * E ∧ (∀ a < f, y.mem a = M₀ a) ∧
    IntListListAt w y.mem (y.regs res) ((Fs.take n).foldl tdStep ([], g)).1 (y.regs frontier) ∧
    IntListAt w y.mem (y.regs cof) ((Fs.take n).foldl tdStep ([], g)).2 (y.regs frontier) ∧
    toPoly ((Fs.take n).foldl tdStep ([], g)).2 ∣ toPoly fp ∧
    ((Fs.take n).foldl tdStep ([], g)).2.length ≤ fp.length ∧
    ((Fs.take n).foldl tdStep ([], g)).1.length ≤ n * L

set_option maxHeartbeats 1000000 in
/-- **One factor** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {Fs : List (List ℤ)} {g fp : List ℤ} {AF Ag f L c : ℕ}
    {M₀ : ℕ → ℕ} (hFs : IntListListAt w M₀ AF Fs f) (hfp0 : toPoly fp ≠ 0)
    (hF : ∀ q ∈ Fs, toPoly q ∣ toPoly fp ∧ q.length ≤ fp.length ∧ toPoly q ≠ 0)
    (hL : fp.length = L) (hc : coeffBits (deg fp) (Nat.log 2 (normOne fp)) = c)
    (hfit : Fits w (f + alloc Fs.length L c)) (y : Data 141)
    (hy : Inv w AF Ag f (stepAlloc Fs.length L c) L M₀ Fs g fp (y.regs ii) y)
    (hn : y.regs ii < Fs.length) :
    ∃ z, ExecWithin w body y z (stepTime Fs.length L c) ∧
      Inv w AF Ag f (stepAlloc Fs.length L c) L M₀ Fs g fp (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpF, hpg, hbeta, hhalf, hone, hnF, hF₀, hFn, hM, hacc, hcof, hGd, hGl, hAl⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hacc hcof hGd hGl hAl ⊢
  have hfold := foldl_take_succ Fs ([], g) hn
  obtain ⟨S, hSe⟩ : ∃ S, (Fs.take n).foldl tdStep ([], g) = S := ⟨_, rfl⟩
  rw [hSe] at hacc hcof hGd hGl hAl hfold
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hacc hcof
  obtain ⟨N, hN⟩ : ∃ N, Fs.length = N := ⟨_, rfl⟩
  rw [hN] at hn hnF hfit hFn ⊢
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc N L c = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  have hfit' : Fits w (f + (1 + N * E)) := by
    have : alloc N L c = 1 + N * E := by rw [alloc, hE]
    rw [← this]
    exact hfit
  have hEv : E = 2 + TrialDivOneW.alloc L L c + AppendW.alloc (N * L) := by rw [← hE]; rfl
  have hnext : (n + 1) * E ≤ N * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  have hnL : (n + 1) * L ≤ N * L := Nat.mul_le_mul_right L hn
  have hnL' : (n + 1) * L = n * L + L := by ring
  have h1 : Fits w 1 := fits_one (by omega)
  have hAFf : AF + N < f := by have := hFs.1; omega
  have hfa : Fits w (AF + n + 1) := hfit'.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit'.of_le (by omega)
  -- the factor `q = F[n]`
  have hnF' : n < Fs.length := by omega
  have hqmem : Fs.getD n [] ∈ Fs := by
    rw [List.getD_eq_getElem _ _ hnF']; exact List.getElem_mem _
  obtain ⟨hqd, hql, hq0⟩ := hF _ hqmem
  obtain ⟨Pq, hPq⟩ : ∃ P, M₀ (AF + 1 + n) = P := ⟨_, rfl⟩
  have hqP : IntListAt w M₀ Pq (Fs.getD n []) f := by
    rw [← hPq, List.getD_eq_getElem _ _ hnF']
    exact hFs.2.2 n hnF'
  have hread : y.mem (AF + n + 1) = Pq := by
    rw [hM _ (by omega), show AF + n + 1 = AF + 1 + n by omega, hPq]
  obtain ⟨Pc, hPc⟩ : ∃ P, y.regs cof = P := ⟨_, rfl⟩
  rw [hPc] at hcof
  have hmc : y.mem Pc = S.2.length := hcof.2.1
  have hPcF : Pc + S.2.length < F := hcof.1
  unfold body stepTime
  wram_exec [hpF, hnv, hone, hread, hPc, hmc]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y.mem := by subst hy₀; rfl
  have g₀ : ∀ r : Fin 141, r ≠ addr → r ≠ pq → r ≠ lc → y₀.regs r = y.regs r := by
    intro r b₁ b₂ b₃; subst hy₀; wram_simp
  have k₀ : y₀.regs pq = Pq ∧ y₀.regs lc = S.2.length := by
    subst hy₀; exact ⟨by wram_simp, by wram_simp⟩
  -- the degree of the cofactor
  wram_call (TrimZ.call_exec h13 (nb13 lc) (nb13 frontier) (nb13 tl) (nb13 ld) (nb13 dg)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw y₀ (l := S.2)
    (f := F) (by rw [g₀ frontier (by decide) (by decide) (by decide), hFe])
    (by rw [g₀ cof (by decide) (by decide) (by decide), hPc, em₀]; exact hcof.toView) k₀.2
    (hfit'.of_le (by omega)))
    with y₁ ⟨-, h₁dg, -, h₁F, h₁m, h₁o⟩
  have hreg₁ (r : Fin 141) (hr : 122 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dg := by decide) (b₄ : r ≠ frontier := by decide)
      (b₅ : r ≠ addr := by decide) (b₆ : r ≠ pq := by decide) (b₇ : r ≠ lc := by decide) :
      y₁.regs r = y.regs r := by
    rw [h₁o r (nb13 r hr) b₁ b₂ b₃ b₄, g₀ r b₅ b₆ b₇]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [h₁m a ha, em₀]
  -- the trial divisions by `q`
  have hGdeg : deg S.2 ≤ L := (deg_le_length S.2).trans (hGl.trans hL.le)
  have hTt := TrialDivOneW.time_mono hGdeg (le_refl L) (le_refl c)
  have hTa := TrialDivOneW.alloc_mono hGdeg (le_refl L) (le_refl c)
  have hqF : IntListAt w y₁.mem Pq (Fs.getD n []) (F + 2) :=
    ((hqP.mono_mem fun a ha => by rw [hm₁ a (by omega), hM a ha]).mono (by omega))
  have hGF : IntListAt w y₁.mem Pc S.2 (F + 2) := (hcof.mono_mem hm₁).mono (by omega)
  refine WP.seq ?_
  wram_call (TrialDivOneW.call_exec h122 (nb122 dg) (nb122 cof) (nb122 beta) (nb122 half)
    (nb122 frontier) (nb122 r1) (nb122 r2) (by decide) (by decide) (by decide) hw y₁
    (q := Fs.getD n []) (g := S.2) (fp := fp) (f := F + 2) (T := deg S.2)
    (by rw [hreg₁ beta, hbeta]) (by rw [hreg₁ half, hhalf]) h₁F h₁dg
    (by rw [h₁o pq (nb13 pq) (by decide) (by decide) (by decide) (by decide), k₀.1]; exact hqF)
    (by rw [hreg₁ cof, hPc]; exact hGF) hfp0 hqd hql hq0 hGd hGl
    (by rw [hL, hc]; exact hfit'.of_le (by omega)))
    with y₂ ⟨h₂r1, h₂r2, h₂lo, h₂hi, h₂m, h₂o⟩
  rw [hL, hc] at h₂hi
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂e] at h₂r1 h₂r2 h₂lo h₂hi
  obtain ⟨r, hr⟩ : ∃ r, trialDivOne (Fs.getD n []) (deg S.2) S.2 = r := ⟨_, rfl⟩
  have hr1len : r.1.length ≤ L := by
    rw [← hr]
    exact (TrialDivOneW.length_trialDivOne_fst_le _ _ _).trans hGdeg
  have hsnd := sz_trialDivOne_snd hq0 (deg S.2) S.2
  rw [hr] at h₂r1 h₂r2 hsnd
  have hreg₂ (r' : Fin 141) (hr' : 122 ≤ r'.val := by decide) (b₁ : r' ≠ r1 := by decide)
      (b₂ : r' ≠ r2 := by decide) (b₃ : r' ≠ frontier := by decide) : y₂.regs r' = y₁.regs r' :=
    h₂o r' (nb122 r' hr') b₁ b₂ b₃
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [h₂m a (by omega), hm₁ a ha]
  have hlenA : S.1.length + r.1.length ≤ N * L := by omega
  have hApA := AppendW.alloc_mono hlenA
  have hApT := AppendW.time_mono hlenA
  have hacc₂ : IntListListAt w y₂.mem (y₂.regs res) S.1 F₂ := by
    rw [hreg₂ res, hreg₁ res]
    exact listListAt_mono (hacc.mono_mem hm₂) (by omega)
  -- the concatenation
  refine WP.seq ?_
  wram_call (AppendW.call_exec h15 (nb15 r1) (nb15 frontier) (nb15 acc2) (by decide) hw y₂
    (A := S.1) (B := r.1) (f := F₂) hF₂e hacc₂ h₂r1 (hfit'.of_le (by omega)))
    with y₃ ⟨h₃res, h₃list, h₃F, h₃m, h₃o⟩
  have hreg₃ (r' : Fin 141) (hr' : 122 ≤ r'.val := by decide) (b₁ : r' ≠ acc2 := by decide)
      (b₂ : r' ≠ frontier := by decide) : y₃.regs r' = y₂.regs r' := h₃o r' (nb15 r' hr') b₁ b₂
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := h₃m
  have k₃ : y₃.regs ii = n ∧ y₃.regs one = 1 := by
    rw [hreg₃ ii, hreg₂ ii, hreg₁ ii, hreg₃ one, hreg₂ one, hreg₁ one]
    exact ⟨hnv, hone⟩
  have hTz := DivExactZW.trimZ_time_mono (hGl.trans hL.le)
  wram_exec [h₃res, k₃.1, k₃.2]
  refine ⟨by rw [hL, hc]; omega, ?_, by wram_simp⟩
  unfold Inv
  rw [hfold, tdStep, hr]
  wram_simp [hreg₃ pF, hreg₂ pF, hreg₁ pF, hpF, hreg₃ pg, hreg₂ pg, hreg₁ pg, hpg, hreg₃ beta,
    hreg₂ beta, hreg₁ beta, hbeta, hreg₃ half, hreg₂ half, hreg₁ half, hhalf, hreg₃ one,
    hreg₂ one, hreg₁ one, hone, hreg₃ nF, hreg₂ nF, hreg₁ nF, hnF, h₃F]
  have hmy : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [hm₃ a (by omega), hm₂ a ha]
  refine ⟨hN.symm, by omega, by omega, fun a ha => by rw [hmy a (by omega), hM a ha], h₃list,
    ?_, hsnd.1.trans hGd, hsnd.2.trans hGl, by simp; omega⟩
  rw [hreg₃ r2]
  exact (h₂r2.mono_mem hm₃).mono (by omega)

/-- **The trial divisions on the word RAM.** For a list `F` of integer lists (`IntListListAt`) at
`pF` and an integer list `g` (`IntListAt`) at `pg`, both below the frontier `f`, the radix in
`beta` and `w / 2` in `half`, and a ghost polynomial `fp ≠ 0` such that every `q ∈ F` divides `fp`,
is nonzero and not longer than `fp`, and `g ∣ fp` with `|g| ≤ |fp|` (the hypotheses of
`sz_callsTrialOne_bound`), the program leaves in `res` the address of `(trialDiv F g).1`
(`IntListListAt`; the lists shared with `F`) and in `cof` that of `(trialDiv F g).2`
(`IntListAt`), advancing the frontier to at most `f + alloc |F| |fp| c`, within `time |F| |fp| c`
instructions, for `c = coeffBits (deg fp) ⌊log₂ ‖fp‖₁⌋`. Memory below `f` and the input registers
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 141) {Fs : List (List ℤ)} {g fp : List ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hFs : IntListListAt w x.mem (x.regs pF) Fs f) (hg : IntListAt w x.mem (x.regs pg) g f)
    (hfp0 : toPoly fp ≠ 0)
    (hF : ∀ q ∈ Fs, toPoly q ∣ toPoly fp ∧ q.length ≤ fp.length ∧ toPoly q ≠ 0)
    (hgd : toPoly g ∣ toPoly fp) (hgl : g.length ≤ fp.length)
    (hfit : Fits w (f + alloc Fs.length fp.length
      (coeffBits (deg fp) (Nat.log 2 (normOne fp))))) :
    ∃ y, ExecWithin w program x y
        (time Fs.length fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp)))) ∧
      IntListListAt w y.mem (y.regs res) (trialDiv Fs g).1 (y.regs frontier) ∧
      IntListAt w y.mem (y.regs cof) (trialDiv Fs g).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc Fs.length fp.length
        (coeffBits (deg fp) (Nat.log 2 (normOne fp))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pF = x.regs pF ∧ y.regs pg = x.regs pg ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨AF, hAF⟩ : ∃ A, x.regs pF = A := ⟨_, rfl⟩
  obtain ⟨Ag, hAg⟩ : ∃ A, x.regs pg = A := ⟨_, rfl⟩
  rw [hAF] at hFs ⊢
  rw [hAg] at hg ⊢
  obtain ⟨L, hL⟩ : ∃ L, fp.length = L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, coeffBits (deg fp) (Nat.log 2 (normOne fp)) = c := ⟨_, rfl⟩
  rw [hL, hc] at hfit ⊢
  have hfit' : Fits w (f + (1 + Fs.length * stepAlloc Fs.length L c)) := hfit
  have hmF : x.mem AF = Fs.length := hFs.2.1
  have hAFf : AF + Fs.length < f := hFs.1
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hAF, hmF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 141, r ≠ one → r ≠ nF → x₁.regs r = x.regs r := by
    intro r b₁ b₂; subst hx₁; wram_simp
  have k₁ : x₁.regs one = 1 ∧ x₁.regs nF = Fs.length := by
    subst hx₁; exact ⟨by wram_simp, by wram_simp [hmF]⟩
  wram_call (NilW.call_exec h4 (nb4 res) (by decide) hw x₁ (f := f)
    (by rw [g₁ frontier (by decide) (by decide), hf]) (hfit'.of_le (by omega)))
    with x₂ ⟨h₂res, h₂list, h₂F, h₂m, h₂o⟩
  have hreg₂ (r : Fin 141) (hr : 122 ≤ r.val := by decide) (b₁ : r ≠ res := by decide)
      (b₂ : r ≠ frontier := by decide) : x₂.regs r = x₁.regs r := h₂o r (nb4 r hr) b₁ b₂
  wram_exec [hreg₂ pg, g₁ pg (by decide) (by decide), hAg]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w AF Ag f (stepAlloc Fs.length L c) L x.mem Fs g fp (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hreg₂ pF, g₁ pF (by decide) (by decide), hAF, hreg₂ beta,
      g₁ beta (by decide) (by decide), hbeta, hreg₂ half, g₁ half (by decide) (by decide), hhalf,
      hreg₂ one, hreg₂ nF, h₂F, h₂res, hreg₂ pg, g₁ pg (by decide) (by decide), hAg, k₁.1, k₁.2]
    simp only [List.take_zero, List.foldl_nil]
    have hm₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [h₂m a ha, em₁]
    exact ⟨by omega, by omega, hm₂, h₂list, (hg.mono_mem hm₂).mono (by omega), hgd, hgl,
      by simp⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nF) (N := Fs.length)
    (T := stepTime Fs.length L c) (body := body)
    (fun n z => Inv w AF Ag f (stepAlloc Fs.length L c) L x.mem Fs g fp n z)
    (fun z hz => hz.2.2.2.2.2.1)
    (fun z hz hn => body_step hw hFs hfp0 hF hL hc hfit z hz hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpF', hpg', hbeta', hhalf', -, -, hF₀', hFn', hM', hacc', hcof', -, -, -⟩ := hyI
  rw [List.take_of_length_le (le_refl _), ← trialDiv_eq_foldl] at hacc' hcof'
  refine ⟨by unfold time NilW.time; omega, hacc', hcof', hF₀', by unfold alloc; omega, hM', hpF',
    hpg', hbeta', hhalf'⟩

/-- `TrialDivW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 141 → Fin r) (hg' : g'.Injective) (hw : 2 ≤ w)
    (x : Data r) {Fs : List (List ℤ)} {g fp : List ℤ} {f : ℕ}
    (hbeta : x.regs (g' beta) = radix w) (hhalf : x.regs (g' half) = w / 2)
    (hf : x.regs (g' frontier) = f) (hFs : IntListListAt w x.mem (x.regs (g' pF)) Fs f)
    (hg : IntListAt w x.mem (x.regs (g' pg)) g f) (hfp0 : toPoly fp ≠ 0)
    (hF : ∀ q ∈ Fs, toPoly q ∣ toPoly fp ∧ q.length ≤ fp.length ∧ toPoly q ≠ 0)
    (hgd : toPoly g ∣ toPoly fp) (hgl : g.length ≤ fp.length)
    (hfit : Fits w (f + alloc Fs.length fp.length
      (coeffBits (deg fp) (Nat.log 2 (normOne fp))))) :
    ∃ y, ExecWithin w (program.rename g') x y
        (time Fs.length fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp)))) ∧
      IntListListAt w y.mem (y.regs (g' res)) (trialDiv Fs g).1 (y.regs (g' frontier)) ∧
      IntListAt w y.mem (y.regs (g' cof)) (trialDiv Fs g).2 (y.regs (g' frontier)) ∧
      f ≤ y.regs (g' frontier) ∧
      y.regs (g' frontier) ≤ f + alloc Fs.length fp.length
        (coeffBits (deg fp) (Nat.log 2 (normOne fp))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g' pF) = x.regs (g' pF) ∧
      y.regs (g' pg) = x.regs (g' pg) ∧ y.regs (g' beta) = radix w ∧
      y.regs (g' half) = w / 2 ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg' (exec hw (x.comap g') hbeta hhalf hf hFs hg hfp0 hF hgd hgl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `TrialDivW.program` in the bank `0, …, 140` of a file of `n ≥ 141` registers: copy the
arguments from `rpF, rpg, rbeta, rhalf, rfr`, run, copy the address of the factors collected to
`rres`, the address of the cofactor to `rcof` and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 141 ≤ n) (rpF rpg rbeta rhalf rfr rres rcof : Fin n) : Code .standard n :=
  let g := natBank h
  let bpF := g pF; let bpg := g pg; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res; let bcof := g cof
  ram[ bpF ← rpF; bpg ← rpg; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫;
    rres ← bres; rcof ← bcof; rfr ← bfr ]

/-- **Calling the trial divisions.** `TrialDivW.exec` through `call`, for caller registers outside
the bank: `(trialDiv F g).1` (`IntListListAt`) at the address in `rres`, `(trialDiv F g).2`
(`IntListAt`) at the address in `rcof`, the new frontier in `rfr`; every register outside the bank
other than `rres`, `rcof`, `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 141 ≤ n) {rpF rpg rbeta rhalf rfr rres rcof : Fin n}
    (hrpg : ∀ i, natBank h i ≠ rpg) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrcof : ∀ i, natBank h i ≠ rcof) (h₁ : rres ≠ rcof)
    (h₂ : rres ≠ rfr) (h₃ : rcof ≠ rfr) (hw : 2 ≤ w) (x : Data n) {Fs : List (List ℤ)}
    {g fp : List ℤ} {f : ℕ} (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2)
    (hf : x.regs rfr = f) (hFs : IntListListAt w x.mem (x.regs rpF) Fs f)
    (hg : IntListAt w x.mem (x.regs rpg) g f) (hfp0 : toPoly fp ≠ 0)
    (hF : ∀ q ∈ Fs, toPoly q ∣ toPoly fp ∧ q.length ≤ fp.length ∧ toPoly q ≠ 0)
    (hgd : toPoly g ∣ toPoly fp) (hgl : g.length ≤ fp.length)
    (hfit : Fits w (f + alloc Fs.length fp.length
      (coeffBits (deg fp) (Nat.log 2 (normOne fp))))) :
    ∃ y, ExecWithin w (call h rpF rpg rbeta rhalf rfr rres rcof) x y
        (time Fs.length fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))) + 8) ∧
      IntListListAt w y.mem (y.regs rres) (trialDiv Fs g).1 (y.regs rfr) ∧
      IntListAt w y.mem (y.regs rcof) (trialDiv Fs g).2 (y.regs rfr) ∧ f ≤ y.regs rfr ∧
      y.regs rfr ≤ f + alloc Fs.length fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rcof → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₄ : x₁.regs (natBank h pF) = x.regs rpF := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h pg) = x.regs rpg := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (TrialDivW.exec hw (x₁.comap (natBank h)) (Fs := Fs) (g := g) (fp := fp) (f := f)
    e₁ e₂ e₃
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pF)) Fs f; rw [em₁, e₄]; exact hFs)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pg)) g f; rw [em₁, e₅]; exact hg)
    hfp0 hF hgd hgl hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hcof, hlo, hhi, hmem, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hcof, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun a ha => ?_, fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `TrialDivW.time` is monotone. -/
theorem time_mono {N N' L L' c c' : ℕ} (hN : N ≤ N') (hL : L ≤ L') (hc : c ≤ c') :
    time N L c ≤ time N' L' c' := by
  unfold time stepTime
  have h₁ := DivExactZW.trimZ_time_mono hL
  have h₂ := TrialDivOneW.time_mono hL hL hc
  have h₃ := AppendW.time_mono (Nat.mul_le_mul hN hL)
  have := Nat.mul_le_mul hN (show TrimZ.time L + TrialDivOneW.time L L c + AppendW.time (N * L) +
    28 + 2 ≤ TrimZ.time L' + TrialDivOneW.time L' L' c' + AppendW.time (N' * L') + 28 + 2 by omega)
  omega

/-- `TrialDivW.alloc` is monotone. -/
theorem alloc_mono {N N' L L' c c' : ℕ} (hN : N ≤ N') (hL : L ≤ L') (hc : c ≤ c') :
    alloc N L c ≤ alloc N' L' c' := by
  unfold alloc stepAlloc
  have h₂ := TrialDivOneW.alloc_mono hL hL hc
  have h₃ := AppendW.alloc_mono (Nat.mul_le_mul hN hL)
  have := Nat.mul_le_mul hN (show 2 + TrialDivOneW.alloc L L c + AppendW.alloc (N * L) ≤
    2 + TrialDivOneW.alloc L' L' c' + AppendW.alloc (N' * L') by omega)
  omega

/-- `P² ≤ (P + 1)⁶`. -/
theorem sq_le_pow_six (P : ℕ) : P * P ≤ (P + 1) ^ 6 :=
  calc P * P ≤ (P + 1) * (P + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = (P + 1) ^ 2 := by ring
    _ ≤ (P + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- **The instruction bound is polynomial**: `time N L c ≤ 18000 (P + 1)⁷` for `N, L, c ≤ P`. -/
theorem time_le_poly {N L c P : ℕ} (hN : N ≤ P) (hL : L ≤ P) (hc : c ≤ P) :
    time N L c ≤ 18000 * (P + 1) ^ 7 := by
  have h₁ := TrialDivOneW.time_le_poly hL hL hc
  have hNL : N * L ≤ P * P := Nat.mul_le_mul hN hL
  have hP2 := sq_le_pow_six P
  have hP1 : P + 1 ≤ (P + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h₂ : stepTime N L c + 2 ≤ 17100 * (P + 1) ^ 6 := by
    unfold stepTime TrimZ.time AppendW.time
    omega
  have h₃ : N * (stepTime N L c + 2) ≤ (P + 1) * (17100 * (P + 1) ^ 6) :=
    Nat.mul_le_mul (by omega) h₂
  have h₄ : (P + 1) * (17100 * (P + 1) ^ 6) = 17100 * (P + 1) ^ 7 := by ring
  have h₅ : 1 ≤ (P + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
  unfold time
  omega

/-- **The memory bound is polynomial**: `alloc N L c ≤ 700 (P + 1)⁷` for `N, L, c ≤ P`. -/
theorem alloc_le_poly {N L c P : ℕ} (hN : N ≤ P) (hL : L ≤ P) (hc : c ≤ P) :
    alloc N L c ≤ 700 * (P + 1) ^ 7 := by
  have h₁ := TrialDivOneW.alloc_le_poly hL hL hc
  have hNL : N * L ≤ P * P := Nat.mul_le_mul hN hL
  have hP2 := sq_le_pow_six P
  have h₂ : stepAlloc N L c ≤ 660 * (P + 1) ^ 6 := by
    unfold stepAlloc AppendW.alloc
    have : 1 ≤ (P + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  have h₃ : N * stepAlloc N L c ≤ (P + 1) * (660 * (P + 1) ^ 6) := Nat.mul_le_mul (by omega) h₂
  have h₄ : (P + 1) * (660 * (P + 1) ^ 6) = 660 * (P + 1) ^ 7 := by ring
  have h₅ : 1 ≤ (P + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
  unfold alloc
  omega

end TrialDivW

end ShortestVectorLIP.WordRAM
