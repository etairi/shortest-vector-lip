import ShortestVectorLIP.WordRAM.IQS.DataReduce

/-!
# [IQS18] on the word RAM, X: the instances of data reduction

The generic core of data reduction (`DataReduce.lean`) specialized to its uses. It proves no numbered lemma of the
paper.

* **The two rank tests of `RoundUpRank`** (lines 5 and 8 of [IQS17] Algorithm 1): the vector is a code vector
  (`CodeVecAt`: `0` for `inl j`, `k + 1` for `inr k`), the candidates are the codes `inr 0, …, inr r` of
  `iqsRatCodes`, written in a table as the words `1, …, r + 1`, and the test is a code of `TestSpec mode`
  (`codeCore_exec`; `mode = false` for line 5, `mode = true` for line 8). The environment of the test (`codeEnv`) is its
  role registers and the families `B`, `Y` below the vector.
* **Rational vectors with natural candidates** (the coefficient reduction `reduceCoeffs` of the main loop): every cell
  of the vector points to a rational below the vector (`ratRep`), the candidates are the naturals `0, …, N − 1` given by
  a table of pointers to rationals, and the test is abstract (`ratCore_exec`). Its test, the rank of the blow-up matrix
  of the coefficients, needs the blow-up matrix of a coefficient vector, which this module does not provide.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace DataReduceW

/-! ### The role registers of the test in the bank of the core -/

/-- The family `B` of the test (bank register `tsPb`). -/
abbrev tPb : Fin 352 := 304
/-- `d` of the test (bank register `tsD`). -/
abbrev tD : Fin 352 := 305
/-- The threshold `r` of the test (bank register `tsR`). -/
abbrev tR : Fin 352 := 306
/-- The coefficients `Y` of the test (bank register `tsPy`). -/
abbrev tPy : Fin 352 := 307
/-- The code vector of the test (bank register `tsPc`). -/
abbrev tPc : Fin 352 := 308
/-- The radix of the test (bank register `tsBeta`). -/
abbrev tBeta : Fin 352 := 309
/-- Half the word size of the test (bank register `tsHalf`). -/
abbrev tHalf : Fin 352 := 310

/-! ### Code vectors -/

section Codes

/-- The word of a code at the position `j`: `0` for `inl j`, `k + 1` for `inr k` (the cells of `CodeVecAt`). -/
def codeRep {q : ℕ} (_ : ℕ → ℕ) (j : Fin q) (z : IqsCode q) (wd : ℕ) : Prop :=
  (z = .inl j ∧ wd = 0) ∨ ∃ k : ℕ, z = .inr (k : ℚ) ∧ wd = k + 1

/-- **The environment of a rank test of `RoundUpRank`**: the role registers of the test (the code vector at `V`) and the
families `B` and `Y` below `V`. -/
def codeEnv (w : ℕ) {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (PB PY r V : ℕ) (y : Data 352) : Prop :=
  y.regs tBeta = radix w ∧ y.regs tHalf = w / 2 ∧ y.regs tPb = PB ∧ y.regs tD = d ∧ y.regs tR = r ∧
    y.regs tPy = PY ∧ y.regs tPc = V ∧ RatFamAt w y.mem PB B V ∧ RatFamAt w y.mem PY Y V

/-- The environment of a rank test is stable under the writes of the core. -/
theorem codeEnv_stable (w : ℕ) {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (PB PY r V q : ℕ) : EnvStable (codeEnv w B Y PB PY r V) V q := by
  intro y y' hy hreg hmem
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hB, hY⟩ := hy
  have hm : ∀ a < V, y'.mem a = y.mem a := fun a ha => hmem a (by omega)
  exact ⟨by rw [hreg tBeta (by decide) (by decide), e₁], by rw [hreg tHalf (by decide) (by decide), e₂],
    by rw [hreg tPb (by decide) (by decide), e₃], by rw [hreg tD (by decide) (by decide), e₄],
    by rw [hreg tR (by decide) (by decide), e₅], by rw [hreg tPy (by decide) (by decide), e₆],
    by rw [hreg tPc (by decide) (by decide), e₇], hB.mono_mem hm, hY.mono_mem hm⟩

/-- **A code of `TestSpec mode` is a test of the core**: on code vectors with entries below `r + 1`, it decides
`iqsTestAt mode B d r Y` within `S.time p m n d r h l` instructions, from the frontier `Fr ≥ V + p d²`, on a word
size that holds `2 ^ (l + size (2 d r + 1 + r)) + 1` (the word-size hypothesis of `TestSpec`). -/
theorem codeTest {mode : Bool} (S : TestSpec mode) {w : ℕ} (hw : 2 ≤ w) {p m n d r h l PB PY V Fr : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hVF : V + p * (d * d) ≤ Fr)
    (hL : Fits w (2 ^ (l + Nat.size (r * (2 * d) + 1 + r)) + 1)) (hfit : Fits w (Fr + S.time p m n d r h l)) :
    TestContract S.program w (iqsTestAt mode B d r Y) codeRep (IqsCodesOK (r + 1)) (codeEnv w B Y PB PY r V) V Fr
      (S.time p m n d r h l) := by
  intro y c hEnv hfr hOk hrep
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hB, hY⟩ := hEnv
  have hVle : V ≤ Fr := by omega
  have hc : CodeVecAt y.mem V c Fr := ⟨hVF, fun j => hrep j⟩
  obtain ⟨z, hrun, hflag, -, -, hmem, z₁, z₂, z₃, z₄, z₅, z₆, z₇, hout⟩ :=
    S.exec_rename (natBank (k := 320) (n := 352) (by norm_num)) (natBank_injective _) hw y
      (p := p) (m := m) (n := n) (d := d) (r := r) (h := h) (l := l) (F := Fr) (PB := PB) (PY := PY) (PC := V)
      (B := B) (Y := Y) (c := c) hd e₁ e₂ hfr e₃ e₄ e₅ e₆ e₇ (hB.mono hVle) (hY.mono hVle) hc hBs hYs hOk hL
      hfit
  refine ⟨z, hrun, hflag, hmem, ⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇, hB.mono_mem fun a ha => hmem a (by omega),
    hY.mono_mem fun a ha => hmem a (by omega)⟩, fun j hj => hout j fun i => natBank_ne _ hj i⟩

/-- **Data reduction with a rank test of `RoundUpRank`** (line 5 for `mode = false`, line 8 for `mode = true`): from
the zero vector (`Sum.inl`) at `V` and the table `T` of the words `1, …, r + 1` of the candidates `inr 0, …, inr r`, with
the role registers of the test set and the families `B`, `Y` below `V`, on a word size that holds
`2 ^ (l + size (2 d r + 1 + r)) + 1`, the core leaves at `V` the code vector
`dataReduce (iqsTestAt mode B d r Y) (iqsRatCodes (p d²) (r + 1)) Sum.inl`. -/
theorem codeCore_exec {mode : Bool} (S : TestSpec mode) {w : ℕ} (hw : 2 ≤ w) (x : Data 352)
    {p m n d r h l PB PY V T Fr : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hd : 0 < d) (hV : x.regs dV = V) (hQ : x.regs dQ = p * (d * d)) (hT : x.regs dT = T) (hN : x.regs dN = r + 1)
    (hFr : x.regs dFr = Fr) (hTV : T + (r + 1) ≤ V) (hVF : V + p * (d * d) ≤ Fr)
    (hL : Fits w (2 ^ (l + Nat.size (r * (2 * d) + 1 + r)) + 1)) (hfit : Fits w (Fr + S.time p m n d r h l))
    (hzero : ∀ j < p * (d * d), x.mem (V + j) = 0) (htab : ∀ k < r + 1, x.mem (T + k) = k + 1)
    (hbeta : x.regs tBeta = radix w) (hhalf : x.regs tHalf = w / 2) (hpb : x.regs tPb = PB) (hdr : x.regs tD = d)
    (hrr : x.regs tR = r) (hpy : x.regs tPy = PY) (hpc : x.regs tPc = V)
    (hB : RatFamAt w x.mem PB B V) (hY : RatFamAt w x.mem PY Y V) (hBs : IqsFracBound B h)
    (hYs : IqsCoeffBound mode Y h l) :
    ∃ y, ExecWithin w (core S.program) x y (time (p * (d * d)) (r + 1) (S.time p m n d r h l)) ∧
      CodeVecAt y.mem V (dataReduce (iqsTestAt mode B d r Y) (iqsRatCodes (p * (d * d)) (r + 1)) Sum.inl) Fr ∧
      (∀ b, b < Fr → ¬(V ≤ b ∧ b < V + p * (d * d)) → y.mem b = x.mem b) ∧
      codeEnv w B Y PB PY r V y ∧ ∀ j : Fin 352, 320 ≤ j.val → j ∉ coreRegs → y.regs j = x.regs j := by
  have hfr : Fits w Fr := hfit.of_le (by omega)
  obtain ⟨y, hrun, hrep, hmem, hEnv, hregs⟩ :=
    core_exec S.program hw x (q := p * (d * d)) (N := r + 1) (V := V) (T := T) (Fr := Fr)
      (Tt := S.time p m n d r h l) (iqsTestAt mode B d r Y) (fun k : ℕ => (.inr (k : ℚ) : IqsCode (p * (d * d))))
      Sum.inl codeRep (IqsCodesOK (r + 1)) (codeEnv w B Y PB PY r V) hV hQ hT hN hFr hTV hVF hfr
      (fun _ _ _ _ _ h _ => h) (fun j => Or.inl ⟨rfl, hzero j j.2⟩)
      (fun k hk _ => Or.inr ⟨k, rfl, htab k hk⟩) (iqsCodesOK_inl _)
      (fun _ j _ hc hk => hc.update hk j) ⟨hbeta, hhalf, hpb, hdr, hrr, hpy, hpc, hB, hY⟩
      (codeEnv_stable w B Y PB PY r V _) (codeTest S hw B Y hd hBs hYs hVF hL hfit)
  exact ⟨y, hrun, ⟨hVF, fun j => by rw [iqsRatCodes_eq_map]; exact hrep j⟩, hmem, hEnv, hregs⟩

end Codes

/-! ### Rational vectors with natural candidates -/

section Rationals

/-- The word of a rational at the position `j`: a pointer to the rational (`RatAt`), below `f`. -/
def ratRep (w f : ℕ) {q : ℕ} (mem : ℕ → ℕ) (_ : Fin q) (z : ℚ) (wd : ℕ) : Prop := RatAt w mem wd z f

/-- **Data reduction on a vector of rationals with the natural candidates `0, …, N − 1`**, for an abstract test: from
the vector `a` at `V` (pointers to rationals below `f ≤ V`) and the table `T` of pointers to the rationals
`0, …, N − 1` (also below `f`), the core leaves at `V` pointers to the entries of
`dataReduce tf ((List.range N).map Nat.cast) a`. -/
theorem ratCore_exec (test : Code .standard 320) {w : ℕ} (hw : 2 ≤ w) (x : Data 352) {q N V T Fr Tt f : ℕ}
    (tf : (Fin q → ℚ) → Bool) (a : Fin q → ℚ) (Ok : (Fin q → ℚ) → Prop) (Env : Data 352 → Prop)
    (hV : x.regs dV = V) (hQ : x.regs dQ = q) (hT : x.regs dT = T) (hN : x.regs dN = N) (hFr : x.regs dFr = Fr)
    (hTV : T + N ≤ V) (hVF : V + q ≤ Fr) (hfr : Fits w Fr) (hfV : f ≤ V)
    (ha : ∀ j : Fin q, RatAt w x.mem (x.mem (V + j)) (a j) f)
    (htab : ∀ k < N, RatAt w x.mem (x.mem (T + k)) (k : ℚ) f)
    (hOka : Ok a) (hOk : ∀ (c' : Fin q → ℚ) (j : Fin q) (k : ℕ), Ok c' → k < N → Ok (Function.update c' j (k : ℚ)))
    (hEnv0 : Env x) (hEnv : EnvStable Env V q) (htest : TestContract test w tf (ratRep w f) Ok Env V Fr Tt) :
    ∃ y, ExecWithin w (core test) x y (time q N Tt) ∧
      (∀ j : Fin q, RatAt w y.mem (y.mem (V + j)) (dataReduce tf ((List.range N).map (Nat.cast : ℕ → ℚ)) a j) f) ∧
      (∀ b, b < Fr → ¬(V ≤ b ∧ b < V + q) → y.mem b = x.mem b) ∧ Env y ∧
      ∀ j : Fin 352, 320 ≤ j.val → j ∉ coreRegs → y.regs j = x.regs j :=
  core_exec test hw x tf (Nat.cast : ℕ → ℚ) a (ratRep w f) Ok Env hV hQ hT hN hFr hTV hVF hfr
    (fun _ _ _ _ _ h hm => RatAt.mono_mem h fun b hb => hm b (by omega)) ha (fun k hk _ => htab k hk) hOka hOk
    hEnv0 hEnv htest

end Rationals

end DataReduceW

end ShortestVectorLIP.WordRAM.IqsW
