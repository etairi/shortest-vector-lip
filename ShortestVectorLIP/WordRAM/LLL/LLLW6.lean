import ShortestVectorLIP.WordRAM.LLL.LLLW5

/-!
# The integral reduction algorithm on the word RAM, VI: one pass

One pass `ShortestVectorLIP.LLL.iStep` of the integral version of the basis reduction algorithm of
[LLL82, §1] (the step (1.22) after the arrival at (1.16), (1.17)), on the tables of `LLLW1.lean`,
for `k ≤ n`. It proves no numbered lemma of the paper.

## The program

`LLLStepW.program` (`130` registers; `LLLRedW`, `LLLLovaszW` and `LLLSwapStepW` in the bank
`0, …, 104`): if `k < 2` nothing happens; otherwise, with `p = k − 2` and `κ = k − 1`,

* `(*)` at `(κ, p)` (`LLLRedW`);
* the test (1.19) on the new `d_{κ+1}, d_p, d_{p+1}, λ_κp` (`LLLLovaszW`);
* if it fails, the exchange (`LLLSwapStepW`) and `k := k − 1` unless `k = 2`; otherwise `(*)` at
  `(κ, l)` for `l = p − 1, …, 0` (`LLLRedW` in a loop, `iRedLoop`) and `k := k + 1`.

## Costs

`time n m K = (n + 2) (LLLRedW.time n m K + 15) + LLLLovaszW.time K + LLLSwapStepW.time n m K + 100`
instructions and `alloc n m K = (n + 1) LLLRedW.alloc n m K + LLLLovaszW.alloc K +
LLLSwapStepW.alloc n K` cells, when all integers of the states of the pass are below `2 ^ K`
(`PassBnd`).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.LLL

/-- **The bounds of a pass**: every integer of the pass start, of every intermediate state, and of
the exchanged state (if the exchange happens) is below `2 ^ K`. -/
structure PassBnd {n m : ℕ} (K : ℕ) (s : IState n m) : Prop where
  start : LLLBnd K s
  mid : ∀ (h : 2 ≤ s.k ∧ s.k ≤ n) (t : ℕ), t ≤ s.k - 2 →
    LLLBnd K (iRedLoop (iRed s ⟨s.k - 1, by omega⟩ ⟨s.k - 2, by omega⟩) ⟨s.k - 1, by omega⟩ t)
  swap : ∀ (h : 2 ≤ s.k ∧ s.k ≤ n),
    iLovaszFails (iRed s ⟨s.k - 1, by omega⟩ ⟨s.k - 2, by omega⟩) ⟨s.k - 2, by omega⟩
      ⟨s.k - 1, by omega⟩ →
    LLLBnd K (iSwap (iRed s ⟨s.k - 1, by omega⟩ ⟨s.k - 2, by omega⟩) ⟨s.k - 2, by omega⟩
      ⟨s.k - 1, by omega⟩)

/-- **The bounds of every pass** of the run of `lllInt` ([LLL82, (1.26)]). -/
theorem passBnd_run {n m : ℕ} (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) (hn : 1 ≤ n)
    (F : ℕ) : PassBnd (lllBits z) (iRun F (iInit z)) where
  start := lllBnd_run z hz hn F
  mid := fun h t ht => lllBnd_mid z hz F h t ht
  swap := fun h hl => by
    have h' := lllBnd_next z hz F h.2 hn
    rw [iStep_of h] at h'
    unfold iStepAt at h'
    rw [ite_eq_left hl] at h'
    exact h'.of_setK

namespace LLLStepW

/-- `LLLRedW` / `LLLSwapStepW`: `Pb + 2` (bank register `LLLRedW.pbt`). -/
abbrev rPbt : Fin 130 := 80
/-- `LLLRedW` / `LLLSwapStepW`: `Pl + 2` (bank register `LLLRedW.plt`). -/
abbrev rPlt : Fin 130 := 81
/-- `LLLRedW` / `LLLSwapStepW`: `Pd + 1` (bank register `LLLRedW.pdc`). -/
abbrev rPdc : Fin 130 := 82
/-- `LLLRedW` / `LLLSwapStepW`: `m` (bank register `LLLRedW.mm`). -/
abbrev rMm : Fin 130 := 83
/-- `LLLRedW` / `LLLSwapStepW`: `n` (bank register `LLLRedW.nn`). -/
abbrev rNn : Fin 130 := 84
/-- `LLLRedW` / `LLLSwapStepW`: `κ` (bank register `LLLRedW.kap`). -/
abbrev rKap : Fin 130 := 85
/-- `LLLRedW`: `l`; `LLLSwapStepW`: `p` (bank registers `LLLRedW.ll`, `LLLSwapStepW.pp`). -/
abbrev rLl : Fin 130 := 86
/-- The radix of `LLLRedW` / `LLLSwapStepW` (bank register `LLLRedW.beta`). -/
abbrev rBeta : Fin 130 := 87
/-- The half width of `LLLRedW` / `LLLSwapStepW` (bank register `LLLRedW.half`). -/
abbrev rHalf : Fin 130 := 88
/-- The frontier of `LLLRedW` / `LLLSwapStepW` (bank register `LLLRedW.frontier`). -/
abbrev rFrontier : Fin 130 := 89
/-- The radix of `LLLLovaszW` (bank register `LLLLovaszW.beta`). -/
abbrev lBeta : Fin 130 := 57
/-- The frontier of `LLLLovaszW` (bank register `LLLLovaszW.frontier`). -/
abbrev lFrontier : Fin 130 := 59
/-- The result of `LLLLovaszW` (bank register `LLLLovaszW.res`). -/
abbrev lRes : Fin 130 := 60
/-- `d_{κ+1}` for `LLLLovaszW` (bank register `LLLLovaszW.pdk1`). -/
abbrev lPdk1 : Fin 130 := 64
/-- `d_p` for `LLLLovaszW` (bank register `LLLLovaszW.pdp`). -/
abbrev lPdp : Fin 130 := 65
/-- `d_{p+1}` for `LLLLovaszW` (bank register `LLLLovaszW.pdp1`). -/
abbrev lPdp1 : Fin 130 := 66
/-- `λ_κp` for `LLLLovaszW` (bank register `LLLLovaszW.plam`). -/
abbrev lPlam : Fin 130 := 67
/-- Input: `Pb + 2` (preserved). -/
abbrev pbt : Fin 130 := 105
/-- Input: `Pl + 2` (preserved). -/
abbrev plt : Fin 130 := 106
/-- Input: `Pd + 1` (preserved). -/
abbrev pdc : Fin 130 := 107
/-- Input: `m` (preserved). -/
abbrev mm : Fin 130 := 108
/-- Input: `n` (preserved). -/
abbrev nn : Fin 130 := 109
/-- The subscript `k`. -/
abbrev kk : Fin 130 := 110
/-- The radix (preserved). -/
abbrev beta : Fin 130 := 111
/-- The half width (preserved). -/
abbrev half : Fin 130 := 112
/-- The frontier. -/
abbrev frontier : Fin 130 := 113
/-- Constant one. -/
abbrev one : Fin 130 := 114
/-- Constant two. -/
abbrev two : Fin 130 := 115
/-- Constant zero. -/
abbrev zero : Fin 130 := 116
/-- `p = k − 2`. -/
abbrev pp : Fin 130 := 117
/-- `κ = k − 1`. -/
abbrev kap : Fin 130 := 118
/-- The column `l` of `(*)`. -/
abbrev ll : Fin 130 := 119
/-- Address scratch. -/
abbrev addr : Fin 130 := 120
/-- Scratch. -/
abbrev tmp : Fin 130 := 121
/-- The result of the test. -/
abbrev fl : Fin 130 := 122

/-- `(*)` at `(κ, l)`. -/
def redCall : Code .standard 130 := ram[
  rPbt ← pbt; rPlt ← plt; rPdc ← pdc; rMm ← mm; rNn ← nn; rKap ← kap; rLl ← ll; rBeta ← beta;
  rHalf ← half; rFrontier ← frontier;
  ⟪LLLRedW.program.rename (natBank (by norm_num))⟫; frontier ← rFrontier ]

/-- The test (1.19). -/
def lovasz : Code .standard 130 := ram[
  addr ← pdc + kap; addr ← addr + one; lPdk1 ← *addr;
  addr ← pdc + pp; lPdp ← *addr; addr ← addr + one; lPdp1 ← *addr;
  tmp ← kap * nn; tmp ← plt + tmp; addr ← tmp + pp; lPlam ← *addr;
  lBeta ← beta; lFrontier ← frontier;
  ⟪LLLLovaszW.program.rename (natBank (by norm_num))⟫; fl ← lRes; frontier ← lFrontier ]

/-- The exchange of `p` and `κ`. -/
def swapCall : Code .standard 130 := ram[
  rPbt ← pbt; rPlt ← plt; rPdc ← pdc; rMm ← mm; rNn ← nn; rKap ← kap; rLl ← pp; rBeta ← beta;
  rHalf ← half; rFrontier ← frontier;
  ⟪LLLSwapStepW.program.rename (natBank (by norm_num))⟫; frontier ← rFrontier ]

/-- One step of the loop of `(*)`: `l ← l − 1`, then `(*)` at `(κ, l)`. -/
def redLoopBody : Code .standard 130 := ram[ ll ← ll - one; ⟪redCall⟫ ]

/-- The loop of `(*)` for `l = p − 1, …, 0`. -/
def redLoop : Code .standard 130 := .loop (.lt zero ll) redLoopBody

/-- After the test: the exchange, or the loop of `(*)`. -/
def branchPart : Code .standard 130 := ram[
  if fl = zero then [ ⟪swapCall⟫; if two < kk then [ kk ← kk - one ] else [ tmp ← tmp ] ]
  else [ ll ← pp; ⟪redLoop⟫; kk ← kk + one ] ]

/-- The pass at `2 ≤ k`. -/
def stepAt : Code .standard 130 := ram[
  pp ← kk - two; kap ← kk - one; ll ← pp;
  ⟪redCall⟫;
  ⟪lovasz⟫;
  ⟪branchPart⟫ ]

/-- **One pass** (`iStep`, for `k ≤ n`). -/
def program : Code .standard 130 := ram[
  one ← #1; two ← #2; zero ← #0;
  if kk < two then [ tmp ← tmp ] else [ ⟪stepAt⟫ ] ]

/-- The instruction bound of a pass. -/
def time (n m K : ℕ) : ℕ :=
  (n + 2) * (LLLRedW.time n m K + 15) + LLLLovaszW.time K + LLLSwapStepW.time n m K + 100

/-- The cells allocated by a pass. -/
def alloc (n m K : ℕ) : ℕ :=
  (n + 1) * LLLRedW.alloc n m K + LLLLovaszW.alloc K + LLLSwapStepW.alloc n K

/-- **`(*)` in the bank.** -/
private theorem redCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {n m : ℕ} {s : IState n m}
    {κ l : Fin n} {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hkap : x.regs kap = κ.val)
    (hll : x.regs ll = l.val) (hlk : l < κ) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F) (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hfit : Fits w (F + LLLRedW.alloc n m K)) :
    ∃ y, ExecWithin w redCall x y (LLLRedW.time n m K + 11) ∧
      StAt w y.mem Pb Pl Pd (iRed s κ l) lo hi (y.regs frontier) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LLLRedW.alloc n m K ∧
      ∀ q : Fin 130, 105 ≤ q.val → q ≠ frontier → y.regs q = x.regs q := by
  unfold redCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (LLLRedW.exec hw (x₁.comap (natBank (k := 105) (n := 130) (by norm_num)))
    (s := s) (κ := κ) (l := l) (K := K)
    (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs rHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs rFrontier = F; subst hx₁; wram_simp [hf])
    (by show x₁.regs rPbt = Pb + 2; subst hx₁; wram_simp [hpbt])
    (by show x₁.regs rPlt = Pl + 2; subst hx₁; wram_simp [hplt])
    (by show x₁.regs rPdc = Pd + 1; subst hx₁; wram_simp [hpdc])
    (by show x₁.regs rMm = m; subst hx₁; wram_simp [hmm])
    (by show x₁.regs rNn = n; subst hx₁; wram_simp [hnn])
    (by show x₁.regs rKap = κ.val; subst hx₁; wram_simp [hkap])
    (by show x₁.regs rLl = l.val; subst hx₁; wram_simp [hll])
    hlk hlay hhiF (by have : x₁.mem = x.mem := by subst hx₁; rfl
                      rw [Data.comap_mem, this]; exact hst) hB hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hm₁, hF₁, hF₁'⟩, o₁⟩
  have q₁ : ∀ q : Fin 130, 105 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  obtain ⟨G, hG⟩ : ∃ g, y₁.regs rFrontier = g := ⟨_, rfl⟩
  wram_exec [hG]
  refine ⟨by wram_simp; exact hG ▸ hst₁, fun a ha h => by
      wram_simp; rw [hm₁ a ha h]; subst hx₁; rfl,
    by wram_simp; exact hG ▸ hF₁, by wram_simp; exact hG ▸ hF₁',
    fun q hq hqf => ?_⟩
  wram_simp
  rw [q₁ q hq]
  subst hx₁
  have b : q ≠ rPbt ∧ q ≠ rPlt ∧ q ≠ rPdc ∧ q ≠ rMm ∧ q ≠ rNn ∧ q ≠ rKap ∧ q ≠ rLl ∧
      q ≠ rBeta ∧ q ≠ rHalf ∧ q ≠ rFrontier := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; rw [h] at hq; exact absurd hq (by decide))
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := b
  wram_simp


/-- The bank registers of the calls. -/
theorem bank_ne {q : Fin 130} (hq : 105 ≤ q.val) :
    q ≠ rPbt ∧ q ≠ rPlt ∧ q ≠ rPdc ∧ q ≠ rMm ∧ q ≠ rNn ∧ q ≠ rKap ∧ q ≠ rLl ∧ q ≠ rBeta ∧
      q ≠ rHalf ∧ q ≠ rFrontier ∧ q ≠ lBeta ∧ q ≠ lFrontier ∧ q ≠ lPdk1 ∧ q ≠ lPdp ∧
      q ≠ lPdp1 ∧ q ≠ lPlam := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **The exchange in the bank.** -/
private theorem swapCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {n m : ℕ} {s : IState n m}
    {p κ : Fin n} {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hkap : x.regs kap = κ.val)
    (hpp : x.regs pp = p.val) (hpk : p.val + 1 = κ.val) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F) (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hB' : LLLBnd K (iSwap s p κ)) (hfit : Fits w (F + LLLSwapStepW.alloc n K)) :
    ∃ y, ExecWithin w swapCall x y (LLLSwapStepW.time n m K + 11) ∧
      StAt w y.mem Pb Pl Pd (iSwap s p κ) lo hi (y.regs frontier) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LLLSwapStepW.alloc n K ∧
      ∀ q : Fin 130, 105 ≤ q.val → q ≠ frontier → y.regs q = x.regs q := by
  unfold swapCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (LLLSwapStepW.exec hw (x₁.comap (natBank (k := 105) (n := 130) (by norm_num)))
    (s := s) (p := p) (κ := κ) (K := K)
    (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs rHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs rFrontier = F; subst hx₁; wram_simp [hf])
    (by show x₁.regs rPbt = Pb + 2; subst hx₁; wram_simp [hpbt])
    (by show x₁.regs rPlt = Pl + 2; subst hx₁; wram_simp [hplt])
    (by show x₁.regs rPdc = Pd + 1; subst hx₁; wram_simp [hpdc])
    (by show x₁.regs rMm = m; subst hx₁; wram_simp [hmm])
    (by show x₁.regs rNn = n; subst hx₁; wram_simp [hnn])
    (by show x₁.regs rKap = κ.val; subst hx₁; wram_simp [hkap])
    (by show x₁.regs rLl = p.val; subst hx₁; wram_simp [hpp])
    hpk hlay hhiF (by have : x₁.mem = x.mem := by subst hx₁; rfl
                      rw [Data.comap_mem, this]; exact hst) hB hB' hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hm₁, hF₁, hF₁'⟩, o₁⟩
  have q₁ : ∀ q : Fin 130, 105 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  obtain ⟨G, hG⟩ : ∃ g, y₁.regs rFrontier = g := ⟨_, rfl⟩
  wram_exec [hG]
  refine ⟨by wram_simp; exact hG ▸ hst₁, fun a ha h => by
      wram_simp; rw [hm₁ a ha h]; subst hx₁; rfl,
    by wram_simp; exact hG ▸ hF₁, by wram_simp; exact hG ▸ hF₁',
    fun q hq hqf => ?_⟩
  wram_simp
  rw [q₁ q hq]
  subst hx₁
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, -, -, -, -, -, -⟩ := bank_ne hq
  wram_simp

/-- **The test (1.19) in the bank.** -/
private theorem lovasz_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {n m : ℕ} {s : IState n m}
    {p κ : Fin n} {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F)
    (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1) (hnn : x.regs nn = n)
    (hkap : x.regs kap = κ.val) (hpp : x.regs pp = p.val) (hone : x.regs one = 1)
    (hpk : p.val + 1 = κ.val) (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : LLLBnd K s)
    (hfit : Fits w (F + LLLLovaszW.alloc K)) :
    ∃ y, ExecWithin w lovasz x y (LLLLovaszW.time K + 20) ∧
      (y.regs fl = 0 ↔ iLovaszFails s p κ) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LLLLovaszW.alloc K ∧
      ∀ q : Fin 130, 105 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ fl → q ≠ frontier →
        y.regs q = x.regs q := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hκn := κ.2
  have hpn := p.2
  have hpk' : p.val < κ.val := by omega
  have hrow := lll_row_lt hκn hpn
  have hi1 : IntAt w x.mem (x.mem (Pd + 1 + κ.val + 1)) (s.d (κ.val + 1)) F := by
    have := (hst.d (κ.val + 1) (by omega)).intAt (by omega)
    rwa [← Nat.add_assoc] at this
  have hi2 : IntAt w x.mem (x.mem (Pd + 1 + p.val)) (s.d p.val) F :=
    (hst.d p.val hpn.le).intAt (by omega)
  have hi3 : IntAt w x.mem (x.mem (Pd + 1 + p.val + 1)) (s.d (p.val + 1)) F := by
    have := (hst.d (p.val + 1) (by omega)).intAt (by omega)
    rwa [← Nat.add_assoc] at this
  have hi4 : IntAt w x.mem (x.mem (Pl + 2 + κ.val * n + p.val)) (s.lam κ p) F := by
    have := (hst.lam κ.val hκn p.val hpn).intAt (by omega)
    rwa [tabAt_fin] at this
  have hK4 : (s.lam κ p).natAbs < 2 ^ K := by
    have := hB.lam_lt κ.val p.val hpk'
    rwa [tabAt_fin] at this
  have hf₁ : Fits w (Pd + 1 + κ.val) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pd + 1 + κ.val + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (Pd + 1 + p.val) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pd + 1 + p.val + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (κ.val * n) := hfit.of_le (by omega)
  have hf₆ : Fits w (Pl + 2 + κ.val * n) := hfit.of_le (by omega)
  have hf₇ : Fits w (Pl + 2 + κ.val * n + p.val) := hfit.of_le (by omega)
  unfold lovasz
  wram_exec [hpdc, hkap, hone, hpp, hnn, hplt, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (LLLLovaszW.exec hw (x₁.comap (natBank (k := 80) (n := 130) (by norm_num)))
    (D1 := s.d (κ.val + 1)) (Dp := s.d p.val) (Dp1 := s.d (p.val + 1)) (Lm := s.lam κ p)
    (K := K) (F := F)
    (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs lFrontier = F; subst hx₁; wram_simp [hf])
    (by show IntAt w x₁.mem (x₁.regs lPdk1) _ F; rw [em₁]; subst hx₁; wram_simp; exact hi1)
    (by show IntAt w x₁.mem (x₁.regs lPdp) _ F; rw [em₁]; subst hx₁; wram_simp; exact hi2)
    (by show IntAt w x₁.mem (x₁.regs lPdp1) _ F; rw [em₁]; subst hx₁; wram_simp; exact hi3)
    (by show IntAt w x₁.mem (x₁.regs lPlam) _ F; rw [em₁]; subst hx₁; wram_simp; exact hi4)
    (hB.d_lt _ (by omega)) (hB.d_lt _ hpn.le) (hB.d_lt _ (by omega)) hK4 hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres, hm₁, hF₁, hF₁'⟩, o₁⟩
  have q₁ : ∀ q : Fin 130, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  obtain ⟨G, hG⟩ : ∃ g, y₁.regs lFrontier = g := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ r, y₁.regs lRes = r := ⟨_, rfl⟩
  wram_exec [hG, hR]
  refine ⟨by wram_simp; rw [← hR]; exact hres, fun a ha => by wram_simp; rw [hm₁ a ha, em₁],
    by wram_simp; exact hG ▸ hF₁, by wram_simp; exact hG ▸ hF₁', fun q hq b₁ b₂ b₃ b₄ => ?_⟩
  wram_simp
  rw [q₁ q (by omega)]
  subst hx₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c₁, c₂, c₃, c₄, c₅, c₆⟩ := bank_ne hq
  wram_simp

/-- The invariant of the loop of `(*)`: after `p − l` steps the tables hold
`iRedLoop s₁ κ (p − l)`. -/
def LoopInv (w : ℕ) {n m : ℕ} (s₁ : IState n m) (κ : Fin n) (p Pb Pl Pd lo hi F₀ E : ℕ)
    (M₀ : ℕ → ℕ) (x₀ : Data 130) (y : Data 130) : Prop :=
  y.regs ll ≤ p ∧ (∀ q : Fin 130, 105 ≤ q.val → q ≠ ll → q ≠ frontier → y.regs q = x₀.regs q) ∧
    StAt w y.mem Pb Pl Pd (iRedLoop s₁ κ (p - y.regs ll)) lo hi (y.regs frontier) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + (p - y.regs ll) * E ∧
    ∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a

/-- **The loop of `(*)`** for `l = p − 1, …, 0`. -/
private theorem redLoop_exec {w : ℕ} (hw : 2 ≤ w) {n m : ℕ} {s₁ : IState n m} {κ : Fin n}
    {p Pb Pl Pd lo hi F₀ K : ℕ} (hpk : p + 1 = κ.val) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F₀) (x₀ : Data 130)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hpbt : x₀.regs pbt = Pb + 2) (hplt : x₀.regs plt = Pl + 2) (hpdc : x₀.regs pdc = Pd + 1)
    (hmm : x₀.regs mm = m) (hnn : x₀.regs nn = n) (hkap : x₀.regs kap = κ.val)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hll : x₀.regs ll = p)
    (hf : x₀.regs frontier = F₀) (hst : StAt w x₀.mem Pb Pl Pd s₁ lo hi F₀)
    (hB : ∀ t ≤ p, LLLBnd K (iRedLoop s₁ κ t))
    (hfit : Fits w (F₀ + p * LLLRedW.alloc n m K)) :
    ∃ y, ExecWithin w redLoop x₀ y (p * (LLLRedW.time n m K + 14) + 2) ∧
      StAt w y.mem Pb Pl Pd (iRedLoop s₁ κ p) lo hi (y.regs frontier) ∧
      (∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = x₀.mem a) ∧
      F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + p * LLLRedW.alloc n m K ∧
      ∀ q : Fin 130, 105 ≤ q.val → q ≠ ll → q ≠ frontier → y.regs q = x₀.regs q := by
  have hE1 : 1 ≤ LLLRedW.alloc n m K := by unfold LLLRedW.alloc; omega
  obtain ⟨E, hE⟩ : ∃ e, LLLRedW.alloc n m K = e := ⟨_, rfl⟩
  rw [hE] at hfit hE1 ⊢
  have hI : LoopInv w s₁ κ p Pb Pl Pd lo hi F₀ E x₀.mem x₀ x₀ := by
    refine ⟨by omega, fun _ _ _ _ => rfl, ?_, by omega, by rw [hll, hf]; omega, fun _ _ _ => rfl⟩
    rw [hll, Nat.sub_self, hf]
    exact hst
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt zero ll) (body := redLoopBody)
    (T := LLLRedW.time n m K + 12) (LoopInv w s₁ κ p Pb Pl Pd lo hi F₀ E x₀.mem x₀)
    (fun y => y.regs ll)
    (fun y hy hc => by
      obtain ⟨hyl, hyr, hyst, hyF₁, hyF₂, hyM⟩ := hy
      obtain ⟨L, hL⟩ : ∃ v, y.regs ll = v := ⟨_, rfl⟩
      obtain ⟨Fy, hFy⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
      have hz : y.regs zero = 0 := by rw [hyr zero (by decide) (by decide) (by decide), hzero]
      have hL0 : 0 < L := by simp only [Cond.holds_lt, hz, hL] at hc; exact hc
      rw [hL] at hyl hyst hyF₂ ⊢
      rw [hFy] at hyst hyF₁ hyF₂
      have hj : p - L + 2 ≤ κ.val := by omega
      have hstep : iRedLoop s₁ κ (p - L + 1) =
          iRed (iRedLoop s₁ κ (p - L)) κ ⟨L - 1, by omega⟩ := by
        rw [iRedLoop_succ s₁ κ hj]
        congr 1
        apply Fin.ext
        show κ.val - 2 - (p - L) = L - 1
        omega
      have hone' : y.regs one = 1 := by rw [hyr one (by decide) (by decide) (by decide), hone]
      have hpE : p ≤ p * E := Nat.le_mul_of_pos_right p hE1
      have hfL : Fits w (L - 1) := hfit.of_le (by omega)
      have hnext : (p - L + 1) * E ≤ p * E := Nat.mul_le_mul_right E (by omega)
      have hsucc : (p - L + 1) * E = (p - L) * E + E := Nat.succ_mul _ _
      unfold redLoopBody
      wram_exec [hL, hone']
      refine WP.name fun y₁ hy₁ => ?_
      have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
      wram_call (redCall_exec hw y₁ (s := iRedLoop s₁ κ (p - L)) (κ := κ)
        (l := ⟨L - 1, by omega⟩) (K := K) (F := Fy) (Pb := Pb) (Pl := Pl) (Pd := Pd) (lo := lo)
        (hi := hi)
        (by subst hy₁; wram_simp; rw [hyr beta (by decide) (by decide) (by decide), hbeta])
        (by subst hy₁; wram_simp; rw [hyr half (by decide) (by decide) (by decide), hhalf])
        (by subst hy₁; wram_simp [hFy])
        (by subst hy₁; wram_simp; rw [hyr pbt (by decide) (by decide) (by decide), hpbt])
        (by subst hy₁; wram_simp; rw [hyr plt (by decide) (by decide) (by decide), hplt])
        (by subst hy₁; wram_simp; rw [hyr pdc (by decide) (by decide) (by decide), hpdc])
        (by subst hy₁; wram_simp; rw [hyr mm (by decide) (by decide) (by decide), hmm])
        (by subst hy₁; wram_simp; rw [hyr nn (by decide) (by decide) (by decide), hnn])
        (by subst hy₁; wram_simp; rw [hyr kap (by decide) (by decide) (by decide), hkap])
        (by subst hy₁; wram_simp)
        (by rw [Fin.lt_def]; simp only; omega) hlay (by omega)
        (by rw [em₁]; exact hyst) (hB _ (by omega)) (hfit.of_le (by omega)))
        with y₂ ⟨hst₂, hm₂, hF₂, hF₂', hr₂⟩
      have hy₂l : y₂.regs ll = L - 1 := by
        rw [hr₂ ll (by decide) (by decide)]; subst hy₁; wram_simp
      refine ⟨by omega, ⟨by omega, fun q hq h₁ h₂ => ?_, ?_, by omega, ?_, fun a ha h => ?_⟩,
        by omega⟩
      · rw [hr₂ q hq h₂]; subst hy₁; wram_simp; exact hyr q hq h₁ h₂
      · rw [hy₂l, show p - (L - 1) = p - L + 1 by omega, hstep]
        exact hst₂
      · rw [hy₂l, show p - (L - 1) = p - L + 1 by omega, hsucc]
        omega
      · rw [hm₂ a (by omega) h, em₁, hyM a ha h])
    hI
  obtain ⟨hyl, hyr, hyst, hyF₁, hyF₂, hyM⟩ := hyI
  have hz : y.regs zero = 0 := by rw [hyr zero (by decide) (by decide) (by decide), hzero]
  have hy0 : y.regs ll = 0 := by
    simp only [Cond.holds_lt, hz] at hyc
    omega
  rw [hy0, Nat.sub_zero] at hyst hyF₂
  exact ⟨y, hy.mono (le_of_eq (by rw [hll])), hyst, hyM, hyF₁, hyF₂, hyr⟩


/-- **After the test**: the exchange if the test fails, and the loop of `(*)` otherwise; the
result is `iStepAt s p κ`. -/
private theorem branch_exec {w : ℕ} (hw : 2 ≤ w) (y₂ : Data 130) {n m : ℕ} {s : IState n m}
    {p κ : Fin n} {Pb Pl Pd lo hi F F₂ K : ℕ}
    (hpv : p.val = s.k - 2) (hpk : p.val + 1 = κ.val) (hk : 2 ≤ s.k ∧ s.k ≤ n)
    (k₂β : y₂.regs beta = radix w) (k₂h : y₂.regs half = w / 2) (hF₂e : y₂.regs frontier = F₂)
    (k₂b : y₂.regs pbt = Pb + 2) (k₂lt : y₂.regs plt = Pl + 2) (k₂d : y₂.regs pdc = Pd + 1)
    (k₂m : y₂.regs mm = m) (k₂n : y₂.regs nn = n) (k₂k : y₂.regs kap = κ.val)
    (k₂p : y₂.regs pp = p.val) (k₂one : y₂.regs one = 1) (k₂z : y₂.regs zero = 0)
    (k₂two : y₂.regs two = 2) (k₂kk : y₂.regs kk = s.k)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F) (hFF₂ : F ≤ F₂)
    (hst₂ : StAt w y₂.mem Pb Pl Pd (iRed s κ p) lo hi F₂)
    (hfl : y₂.regs fl = 0 ↔ iLovaszFails (iRed s κ p) p κ) (hB₁ : LLLBnd K (iRed s κ p))
    (hBmid : ∀ t ≤ p.val, LLLBnd K (iRedLoop (iRed s κ p) κ t))
    (hBsw : iLovaszFails (iRed s κ p) p κ → LLLBnd K (iSwap (iRed s κ p) p κ))
    (hfit : Fits w (F₂ + (p.val * LLLRedW.alloc n m K + LLLSwapStepW.alloc n K))) :
    ∃ z, ExecWithin w branchPart y₂ z
        (p.val * (LLLRedW.time n m K + 14) + LLLSwapStepW.time n m K + 20) ∧
      StAt w z.mem Pb Pl Pd (iStepAt s p κ) lo hi (z.regs frontier) ∧
      z.regs kk = (iStepAt s p κ).k ∧
      (∀ a < F₂, (a < lo ∨ hi ≤ a) → z.mem a = y₂.mem a) ∧
      F₂ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₂ + (p.val * LLLRedW.alloc n m K + LLLSwapStepW.alloc n K) := by
  have hfk1 : Fits w (s.k + 1) := hfit.of_le (by obtain ⟨-, -, -, hhi⟩ := hlay; omega)
  have hfk2 : Fits w (s.k - 1) := hfit.of_le (by obtain ⟨-, -, -, hhi⟩ := hlay; omega)
  unfold branchPart
  by_cases hfails : iLovaszFails (iRed s κ p) p κ
  · have hfl0 : y₂.regs fl = 0 := hfl.2 hfails
    wram_exec [hfl0, k₂z]
    wram_call (swapCall_exec hw y₂ (s := iRed s κ p) (p := p) (κ := κ) (K := K) k₂β k₂h hF₂e
      k₂b k₂lt k₂d k₂m k₂n k₂k k₂p hpk hlay (by omega) hst₂ hB₁ (hBsw hfails)
      (hfit.of_le (by omega)))
      with y₃ ⟨hst₃, hm₃, hF₃, hF₃', hr₃⟩
    have k₃two : y₃.regs two = 2 := by rwa [hr₃ _ (by decide) (by decide)]
    have k₃kk : y₃.regs kk = s.k := by rwa [hr₃ _ (by decide) (by decide)]
    have k₃one : y₃.regs one = 1 := by rwa [hr₃ _ (by decide) (by decide)]
    obtain ⟨F₃, hF₃e⟩ : ∃ g, y₃.regs frontier = g := ⟨_, rfl⟩
    rw [hF₃e] at hst₃ hF₃ hF₃'
    have hres : iStepAt s p κ = { iSwap (iRed s κ p) p κ with
        k := if 2 < s.k then s.k - 1 else s.k } := by
      unfold iStepAt; rw [ite_eq_left hfails]
    rw [hres]
    by_cases h2k : 2 < s.k
    · wram_exec [k₃two, k₃kk, h2k, k₃one]
      refine ⟨by wram_simp [hF₃e]; exact hst₃, by wram_simp [ite_eq_left h2k],
        fun a ha h => by wram_simp; rw [hm₃ a ha h],
        by wram_simp [hF₃e]; omega, by wram_simp [hF₃e]; omega⟩
    · wram_exec [k₃two, k₃kk, h2k]
      refine ⟨by wram_simp [hF₃e]; exact hst₃, by wram_simp [ite_eq_right h2k, k₃kk],
        fun a ha h => by wram_simp; rw [hm₃ a ha h],
        by wram_simp [hF₃e]; omega, by wram_simp [hF₃e]; omega⟩
  · have hfl1 : y₂.regs fl ≠ 0 := fun h => hfails (hfl.1 h)
    wram_exec [hfl1, k₂z, k₂p]
    refine WP.name fun x₃ hx₃ => ?_
    wram_call (redLoop_exec hw (s₁ := iRed s κ p) (κ := κ) (p := p.val) (K := K) (F₀ := F₂)
      hpk hlay (by omega) x₃
      (by subst hx₃; wram_simp [k₂β]) (by subst hx₃; wram_simp [k₂h])
      (by subst hx₃; wram_simp [k₂b]) (by subst hx₃; wram_simp [k₂lt])
      (by subst hx₃; wram_simp [k₂d]) (by subst hx₃; wram_simp [k₂m])
      (by subst hx₃; wram_simp [k₂n]) (by subst hx₃; wram_simp [k₂k])
      (by subst hx₃; wram_simp [k₂one]) (by subst hx₃; wram_simp [k₂z])
      (by subst hx₃; wram_simp [k₂p]) (by subst hx₃; wram_simp [hF₂e])
      (by subst hx₃; exact hst₂) hBmid (hfit.of_le (by omega)))
      with y₃ ⟨hst₃, hm₃, hF₃, hF₃', hr₃⟩
    have k₃kk : y₃.regs kk = s.k := by
      rw [hr₃ _ (by decide) (by decide) (by decide)]; subst hx₃; wram_simp [k₂kk]
    have k₃one : y₃.regs one = 1 := by
      rw [hr₃ _ (by decide) (by decide) (by decide)]; subst hx₃; wram_simp [k₂one]
    obtain ⟨F₃, hF₃e⟩ : ∃ g, y₃.regs frontier = g := ⟨_, rfl⟩
    rw [hF₃e] at hst₃ hF₃ hF₃'
    have hres : iStepAt s p κ = { iRedLoop (iRed s κ p) κ p.val with k := s.k + 1 } := by
      unfold iStepAt; rw [ite_eq_right hfails, hpv]
    rw [hres]
    have hx₃m : x₃.mem = y₂.mem := by subst hx₃; rfl
    wram_exec [k₃kk, k₃one]
    refine ⟨by wram_simp [hF₃e]; exact hst₃, by wram_simp,
      fun a ha h => by wram_simp; rw [hm₃ a ha h, hx₃m],
      by wram_simp [hF₃e]; omega, by wram_simp [hF₃e]; omega⟩

/-- **One pass on the word RAM** (`iStep`, for `k ≤ n`). For the tables of a state `s`
(`StAt`) in the table region `[lo, hi)` below the frontier `F`, the subscript `k` of `s` in `kk`,
and all integers of the pass below `2 ^ K` (`PassBnd K s`), the program updates the tables to
those of `iStep s` and `kk` to its subscript, within `time n m K` instructions and
`alloc n m K` cells. Memory below `F` outside the table region is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {n m : ℕ} {s : IState n m}
    {Pb Pl Pd lo hi F K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hkk : x.regs kk = s.k) (hkn : s.k ≤ n)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : PassBnd K s)
    (hfit : Fits w (F + alloc n m K)) :
    ∃ y, ExecWithin w program x y (time n m K) ∧
      StAt w y.mem Pb Pl Pd (iStep s) lo hi (y.regs frontier) ∧ y.regs kk = (iStep s).k ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc n m K := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold alloc at hfit ⊢
  unfold time
  unfold program stepAt
  by_cases hk2 : s.k < 2
  · have hstep : iStep s = s := iStep_of_not (by omega)
    wram_exec [hkk, hk2]
    rw [hstep]
    refine ⟨by wram_simp [hf]; exact hst, by wram_simp [hkk], fun a _ _ => by wram_simp,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega⟩
  · have hk : 2 ≤ s.k ∧ s.k ≤ n := ⟨by omega, hkn⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin n, p = ⟨s.k - 2, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : Fin n, κ = ⟨s.k - 1, by omega⟩ := ⟨_, rfl⟩
    have hpv : p.val = s.k - 2 := by rw [hp]
    have hκv : κ.val = s.k - 1 := by rw [hκ]
    have hpk : p.val + 1 = κ.val := by omega
    have hstep : iStep s = iStepAt s p κ := by rw [iStep_of hk, hp, hκ]
    have hB₁ : LLLBnd K (iRed s κ p) := by
      have := hB.mid hk 0 (by omega)
      rw [← hp, ← hκ] at this
      exact this
    have hBmid : ∀ t ≤ p.val, LLLBnd K (iRedLoop (iRed s κ p) κ t) := fun t ht => by
      have := hB.mid hk t (by omega)
      rw [← hp, ← hκ] at this
      exact this
    have hBsw : iLovaszFails (iRed s κ p) p κ → LLLBnd K (iSwap (iRed s κ p) p κ) := fun h => by
      have := hB.swap hk (by rw [← hp, ← hκ]; exact h)
      rw [← hp, ← hκ] at this
      exact this
    have hAm : (p.val + 1) * LLLRedW.alloc n m K ≤ (n + 1) * LLLRedW.alloc n m K :=
      Nat.mul_le_mul_right _ (by omega)
    have hAs : (p.val + 1) * LLLRedW.alloc n m K = p.val * LLLRedW.alloc n m K +
        LLLRedW.alloc n m K := Nat.succ_mul _ _
    have hTm : (p.val + 2) * (LLLRedW.time n m K + 15) ≤ (n + 2) * (LLLRedW.time n m K + 15) :=
      Nat.mul_le_mul_right _ (by omega)
    have hTs : (p.val + 2) * (LLLRedW.time n m K + 15) =
        p.val * (LLLRedW.time n m K + 14) + p.val + 2 * (LLLRedW.time n m K + 15) := by ring
    have hfk2 : Fits w (s.k - 1) := hfit.of_le (by obtain ⟨-, -, -, hhi⟩ := hlay; omega)
    have hfk3 : Fits w (s.k - 2) := hfit.of_le (by obtain ⟨-, -, -, hhi⟩ := hlay; omega)
    wram_exec [hkk, hk2]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁.regs kap = κ.val ∧ x₁.regs ll = p.val ∧ x₁.regs pp = p.val ∧
        x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs frontier = F ∧
        x₁.regs pbt = Pb + 2 ∧ x₁.regs plt = Pl + 2 ∧ x₁.regs pdc = Pd + 1 ∧ x₁.regs mm = m ∧
        x₁.regs nn = n ∧ x₁.regs one = 1 ∧ x₁.regs zero = 0 ∧ x₁.regs two = 2 ∧
        x₁.regs kk = s.k := by
      subst hx₁
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        wram_simp [hkk, hκv, hpv, hbeta, hhalf, hf, hpbt, hplt, hpdc, hmm, hnn]
    obtain ⟨e₁k, e₁l, e₁p, e₁β, e₁h, e₁f, e₁b, e₁lt, e₁d, e₁m, e₁n, e₁one, e₁z, e₁two, e₁kk⟩ := e₁
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (redCall_exec hw x₁ (s := s) (κ := κ) (l := p) (K := K) e₁β e₁h e₁f e₁b e₁lt e₁d
      e₁m e₁n e₁k e₁l (by rw [Fin.lt_def]; omega) hlay hhiF (by rw [em₁]; exact hst) hB.start
      (hfit.of_le (by omega)))
      with y₁ ⟨hst₁, hm₁, hF₁, hF₁', hr₁⟩
    obtain ⟨F₁, hF₁e⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
    rw [hF₁e] at hst₁ hF₁ hF₁'
    have k₁ : y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs pbt = Pb + 2 ∧
        y₁.regs plt = Pl + 2 ∧ y₁.regs pdc = Pd + 1 ∧ y₁.regs mm = m ∧ y₁.regs nn = n ∧
        y₁.regs kap = κ.val ∧ y₁.regs pp = p.val ∧ y₁.regs one = 1 ∧ y₁.regs zero = 0 ∧
        y₁.regs two = 2 ∧ y₁.regs kk = s.k := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rwa [hr₁ _ (by decide) (by decide)])
    obtain ⟨k₁β, k₁h, k₁b, k₁lt, k₁d, k₁m, k₁n, k₁k, k₁p, k₁one, k₁z, k₁two, k₁kk⟩ := k₁
    refine WP.seq ?_
    wram_call (lovasz_exec hw y₁ (s := iRed s κ p) (p := p) (κ := κ) (K := K) k₁β hF₁e k₁lt k₁d
      k₁n k₁k k₁p k₁one hpk hlay (by omega) hst₁ hB₁ (hfit.of_le (by omega)))
      with y₂ ⟨hfl, hm₂, hF₂, hF₂', hr₂⟩
    obtain ⟨F₂, hF₂e⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
    rw [hF₂e] at hF₂ hF₂'
    have k₂ : y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs pbt = Pb + 2 ∧
        y₂.regs plt = Pl + 2 ∧ y₂.regs pdc = Pd + 1 ∧ y₂.regs mm = m ∧ y₂.regs nn = n ∧
        y₂.regs kap = κ.val ∧ y₂.regs pp = p.val ∧ y₂.regs one = 1 ∧ y₂.regs zero = 0 ∧
        y₂.regs two = 2 ∧ y₂.regs kk = s.k := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rwa [hr₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)])
    obtain ⟨k₂β, k₂h, k₂b, k₂lt, k₂d, k₂m, k₂n, k₂k, k₂p, k₂one, k₂z, k₂two, k₂kk⟩ := k₂
    have hst₂ : StAt w y₂.mem Pb Pl Pd (iRed s κ p) lo hi F₂ :=
      (hst₁.of_mem hlay (by omega) hm₂).mono hF₂
    have hfr₂ : ∀ a < F, (a < lo ∨ hi ≤ a) → y₂.mem a = x.mem a := fun a ha h => by
      rw [hm₂ a (by omega), hm₁ a ha h, em₁]
    wram_call (branch_exec hw y₂ (s := s) (p := p) (κ := κ) (K := K) (F := F) hpv hpk hk k₂β k₂h
      hF₂e k₂b k₂lt k₂d k₂m k₂n k₂k k₂p k₂one k₂z k₂two k₂kk hlay hhiF (by omega) hst₂ hfl hB₁
      hBmid hBsw (hfit.of_le (by omega)))
      with y₃ ⟨hst₃, hkk₃, hm₃, hF₃, hF₃'⟩
    rw [hstep]
    exact ⟨by omega, hst₃, hkk₃, fun a ha h => by rw [hm₃ a (by omega) h, hfr₂ a ha h],
      by omega, by omega⟩

end LLLStepW

end ShortestVectorLIP.WordRAM
