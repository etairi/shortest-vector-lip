import ShortestVectorLIP.WordRAM.FactorLLL82.Closed2
import ShortestVectorLIP.WordRAM.FactorLLL82.Normalize

/-!
# The [LLL82] factoring oracle on the word RAM

The factoring oracle of the paper (`Algorithm.lll82FactorOracle`, implemented by algorithm (3.5)
of Lenstra–Lenstra–Lovász [LLL82]) maps a coefficient list `l` to `[]` if `deg l = 0`, and
otherwise to the factors of the primitive part `f = primPartZ l` found by algorithm (3.5),
normalized to a positive leading coefficient and without duplicates (`Algorithm.lll82Run`). This
file runs it on the word RAM and packages the program as the contract
`FactorCode Algorithm.lll82FactorOracle` of `WordRAM/OracleContracts.lean` (`lll82FactorCode`),
which replaces the hypothesis [LLL82] by a program. No numbered statement of the paper is proved
here.

## The program

`LLL82TopW.program` (`266` registers; the callees in the banks `0, …, 250`): `deg l` (`TrimZ`); if
it is `0`, the empty list (`NilW`); otherwise the primitive part (`PrimPartZW`), algorithm (3.5)
(`Factor35W`), the normalization of the factors (`MapNormalizeW`) and the removal of duplicates
(`DedupW`). The registers `pa`, `beta`, `half` are not written.

## Costs and the constant

For an input of size `s = intListSize l`, the parameters of `f` are at most `s`, so
`S = facS s = 1300 (s + 1)^3` is a uniform size bound (`FacTop.facBound_top`), the entries of `l`
are below `2^s` and the factors found have at most `S` entries below `2^S`. The program runs
within `time S` instructions and allocates at most `alloc S` cells, sums of the costs of the
callees at `S` with

* `time S ≤ 2^40 (S + 1)^11` (`time_le`, dominated by `Factor35W`, `FacClosed2.factor35_time_le`),
* `alloc S ≤ 2^32 (S + 1)^10` (`alloc_le`).

Since `S + 1 ≤ 1301 (s + 1)^3`, `3 · 11 ≤ 33` and `2^40 · 1301^11 ≤ 33^33`, both are at most
`citedPolyBound 33 s = (33 (s + 1))^33` (`fac_poly_le_cited`): the constant of the contract is
`c = 33`, the least `c` with `3 · 11 ≤ c`.

## Main results

* `LLL82TopW.exec`: the program on the word RAM;
* `LLL82TopW.citedRun`: the contract `FactorCode.exec` within `(33 (s + 1))^33` instructions;
* `lll82FactorCode : FactorCode Algorithm.lll82FactorOracle`, with the constant `c = 33`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring
open ShortestVectorLIP.Algorithm (lll82Normalize)

namespace LLL82TopW

/-! ### The program -/

/-- Input: the coefficient list `l` (preserved). -/
abbrev pa : Fin 266 := 251
/-- The radix (preserved). -/
abbrev beta : Fin 266 := 252
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 266 := 253
/-- The frontier. -/
abbrev frontier : Fin 266 := 254
/-- Output: the address of the list of the factors. -/
abbrev res : Fin 266 := 255
/-- The length of `l`. -/
abbrev la : Fin 266 := 256
/-- `|trim l|` (scratch). -/
abbrev tl : Fin 266 := 257
/-- The pointer to the leading coefficient (scratch). -/
abbrev ld : Fin 266 := 258
/-- `deg l`. -/
abbrev dg : Fin 266 := 259
/-- Constant zero. -/
abbrev zero : Fin 266 := 260
/-- The content of `l` (scratch). -/
abbrev ct : Fin 266 := 261
/-- The signed content of `l` (scratch). -/
abbrev sg : Fin 266 := 262
/-- The primitive part `f = primPartZ l`. -/
abbrev pf : Fin 266 := 263
/-- The factors of `f` found by algorithm (3.5). -/
abbrev pF : Fin 266 := 264
/-- The normalized factors. -/
abbrev pG : Fin 266 := 265

/-- The bank of `NilW`. -/
theorem h4 : 4 ≤ 266 := by norm_num
/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 266 := by norm_num
/-- The bank of `DedupW`. -/
theorem h41 : 41 ≤ 266 := by norm_num
/-- The bank of `MapNormalizeW`. -/
theorem h79 : 79 ≤ 266 := by norm_num
/-- The bank of `PrimPartZW`. -/
theorem h83 : 83 ≤ 266 := by norm_num
/-- The bank of `Factor35W`. -/
theorem h251 : 251 ≤ 266 := by norm_num

/-- A register at or above `k` is outside the bank `0, …, k − 1`. -/
theorem nb {k : ℕ} (h : k ≤ 266) (j : Fin 266) (hj : k ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h hj i

/-- **The [LLL82] oracle**: `deg l`; the empty list if it is `0`; otherwise the primitive part,
algorithm (3.5), the normalization and the removal of duplicates. -/
def program : Code .standard 266 := ram[
  zero ← #0; la ← *pa;
  ⟪TrimZ.call h13 pa la frontier tl ld dg⟫;
  if dg = zero then [ ⟪NilW.call h4 frontier res⟫ ] else [
    ⟪PrimPartZW.call h83 pa la beta half frontier ct sg pf⟫;
    ⟪Factor35W.call h251 pf beta half frontier pF⟫;
    ⟪MapNormalizeW.call h79 pF beta frontier pG⟫;
    ⟪DedupW.call h41 pG frontier res⟫ ] ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ :=
  TrimZ.time S + PrimPartZW.time S S + Factor35W.time S + MapNormalizeW.time S S S +
    DedupW.time S S S + 40

/-- The cells allocated in the uniform size bound `S`. -/
def alloc (S : ℕ) : ℕ :=
  PrimPartZW.alloc S S + Factor35W.alloc S + MapNormalizeW.alloc S S S + DedupW.alloc S + 3

/-! ### Closed forms of the costs -/

/-- **The cost of the oracle**: `time S ≤ 2^40 (S + 1)^11`. -/
theorem time_le (S : ℕ) : time S ≤ 2 ^ 40 * (S + 1) ^ 11 := by
  unfold time
  have h1 := FacBounds.trimZ_time_le (le_refl S)
  have h2 := FacBounds.primPart_time_le (le_refl S) (le_refl S)
  have h3 := FacClosed2.factor35_time_le S
  have h4 := MapNormalizeW.time_le_poly (le_refl S) (le_refl S) (le_refl S)
  have h5 := DedupW.time_le_poly (le_refl S) (le_refl S) (le_refl S)
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 11 by norm_num)
  have p3 := FacClosed.pow_le (S := S) (show 3 ≤ 11 by norm_num)
  have p4 := FacClosed.pow_le (S := S) (show 4 ≤ 11 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 11)
  omega

/-- **The cells of the oracle**: `alloc S ≤ 2^32 (S + 1)^10`. -/
theorem alloc_le (S : ℕ) : alloc S ≤ 2 ^ 32 * (S + 1) ^ 10 := by
  unfold alloc DedupW.alloc
  have h2 := FacBounds.primPart_alloc_le (le_refl S) (le_refl S)
  have h3 := FacClosed2.factor35_alloc_le S
  have h4 := MapNormalizeW.alloc_le_poly (le_refl S) (le_refl S) (le_refl S)
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 10 by norm_num)
  have p3 := FacClosed.pow_le (S := S) (show 3 ≤ 10 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 10)
  omega

/-- **The cost in the cited form**: `time (facS s) ≤ (33 (s + 1))^33`. -/
theorem time_le_cited (s : ℕ) : time (facS s) ≤ citedPolyBound 33 s :=
  (time_le (facS s)).trans (fac_poly_le_cited (by norm_num) (by norm_num))

/-- **The cells in the cited form**: `alloc (facS s) ≤ (33 (s + 1))^33`. -/
theorem alloc_le_cited (s : ℕ) : alloc (facS s) ≤ citedPolyBound 33 s :=
  (alloc_le (facS s)).trans (fac_poly_le_cited (by norm_num) (by norm_num))

/-! ### The program on the word RAM -/

/-- **The [LLL82] oracle on the word RAM.** For a coefficient list `l` (`IntListAt` at `pa` below
the frontier `f`) of size `s = intListSize l`, the program writes `Algorithm.lll82Run l`
(`IntListListAt`) and leaves its address in `res`, within `time (facS s)` instructions; the
frontier stays in `[f, f + alloc (facS s)]`. Memory below `f`, `pa`, the radix and the half width
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 266) {l : List ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = f)
    (hl : IntListAt w x.mem (x.regs pa) l f)
    (hfit : Fits w (f + alloc (facS (intListSize l)))) :
    ∃ y, ExecWithin w program x y (time (facS (intListSize l))) ∧
      IntListListAt w y.mem (y.regs res) (Algorithm.lll82Run l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (facS (intListSize l)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  -- sizes
  have hK0 := FacTop.intListBound_size l
  obtain ⟨hdegs, -, hlens⟩ := FacTop.params_le (l := l)
  have hS0 := FacTop.facBound_top l
  have hls0 : l.length ≤ intListSize l := by unfold intListSize; omega
  obtain ⟨s, hs⟩ : ∃ s, intListSize l = s := ⟨_, rfl⟩
  rw [hs] at hK0 hdegs hlens hS0 hls0 hfit ⊢
  obtain ⟨S, hSe⟩ : ∃ S, facS s = S := ⟨_, rfl⟩
  rw [hSe] at hS0 hfit ⊢
  have hsS : s ≤ S := by
    have h3 : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    rw [← hSe]
    unfold facS
    omega
  -- costs of the callees in the uniform bound
  have hT0 : TrimZ.time l.length ≤ TrimZ.time S := by unfold TrimZ.time; omega
  have hPt : PrimPartZW.time l.length s ≤ PrimPartZW.time S S :=
    GcdPrimW.primPart_time_mono (by omega) hsS
  have hPa : PrimPartZW.alloc l.length s ≤ PrimPartZW.alloc S S :=
    GcdPrimW.primPart_alloc_mono (by omega) hsS
  have hfit' := hfit
  unfold alloc at hfit'
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨Pa, hPa0⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  rw [hPa0] at hl
  have hlen : x.mem Pa = l.length := hl.2.1
  have hfPa : Fits w Pa := hfit'.of_le (by have := hl.1; omega)
  unfold program
  wram_exec [hPa0, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 266, r ≠ zero → r ≠ la → x₁.regs r = x.regs r := by
    intro r b₁ b₂; subst hx₁; wram_simp
  -- `deg l`
  have hc1 := TrimZ.call_exec h13 (nb h13 la) (nb h13 frontier) (nb h13 tl) (nb h13 ld)
    (nb h13 dg) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x₁
    (rpa := pa) (l := l) (f := f) (by rw [g₁ frontier (by decide) (by decide), hfr])
    (by rw [em₁, g₁ pa (by decide) (by decide), hPa0]; exact hl.toView)
    (by subst hx₁; wram_simp [hlen]) (hfit'.of_le (by omega))
  wram_call hc1 with y₂ ⟨-, hdg₂, -, hF₂, hm₂, hout₂⟩
  have g₂ : ∀ r : Fin 266, 251 ≤ r.val → r ≠ tl → r ≠ ld → r ≠ dg → r ≠ frontier →
      y₂.regs r = x₁.regs r := fun r hr b₁ b₂ b₃ b₄ =>
    hout₂ r (nb h13 r (by omega)) b₁ b₂ b₃ b₄
  have hrg₂ (r : Fin 266) (hr : 251 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dg := by decide) (b₄ : r ≠ frontier := by decide)
      (c₁ : r ≠ zero := by decide) (c₂ : r ≠ la := by decide) : y₂.regs r = x.regs r := by
    rw [g₂ r hr b₁ b₂ b₃ b₄, g₁ r c₁ c₂]
  have hzero₂ : y₂.regs zero = 0 := by
    rw [g₂ zero (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have hla₂ : y₂.regs la = l.length := by
    rw [g₂ la (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp [hlen]
  have hm₂x : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  by_cases hd : deg l = 0
  · -- `deg l = 0`: the empty list
    have hrun : Algorithm.lll82Run l = [] := by rw [Algorithm.lll82Run, ite_eq_left hd]
    wram_exec [hdg₂, hzero₂, hd]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have g₃ : ∀ r : Fin 266, x₃.regs r = y₂.regs r := by intro r; subst hx₃; rfl
    wram_call (NilW.call_exec h4 (nb h4 res) (by decide) hw x₃ (rfr := frontier) (f := f + 2)
      (by rw [g₃, hF₂]) (hfit'.of_le (by omega))) with y ⟨hres, hlist, hfr', hmem, hout⟩
    have gy : ∀ r : Fin 266, 251 ≤ r.val → r ≠ res → r ≠ frontier → y.regs r = x₃.regs r :=
      fun r hr b₁ b₂ => hout r (nb h4 r (by omega)) b₁ b₂
    have hnil : NilW.time = 5 := rfl
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · rw [hres, hfr', hrun]
      exact hlist
    · omega
    · unfold alloc
      omega
    · rw [hmem a (by omega), em₃, hm₂x a ha]
    · rw [gy pa (by decide) (by decide) (by decide), g₃, hrg₂ pa]
    · rw [gy beta (by decide) (by decide) (by decide), g₃, hrg₂ beta, hbeta]
    · rw [gy half (by decide) (by decide) (by decide), g₃, hrg₂ half, hhalf]
  · -- `deg l > 0`: the primitive part, algorithm (3.5), normalization, duplicates
    have hpos : 0 < deg l := Nat.pos_of_ne_zero hd
    obtain ⟨hpp, hppdeg, -⟩ := Algorithm.primPartZ_facts hpos
    obtain ⟨hFlen, hFmem⟩ := FacTop.factor35_sizes hpp hppdeg
    have hrun : Algorithm.lll82Run l =
        ((factor35 (primPartZ l)).map lll82Normalize).dedup := by
      rw [Algorithm.lll82Run, ite_eq_right hd]
    have hLsN : (factor35 (primPartZ l)).length ≤ S := by omega
    have hLsL : ∀ g ∈ factor35 (primPartZ l), g.length ≤ S := fun g hg => by
      have := (hFmem g hg).2.1
      omega
    have hLsK : ∀ g ∈ factor35 (primPartZ l), IntListBound g S := fun g hg =>
      (intListBound_of_log_le (hFmem g hg).2.2).mono (by have := hS0.c_le; omega)
    have hNL : ∀ g ∈ (factor35 (primPartZ l)).map lll82Normalize, g.length ≤ S := by
      intro g hg
      rw [List.mem_map] at hg
      obtain ⟨q, hq, rfl⟩ := hg
      exact (NormalizeW.length_lll82Normalize_le q).trans (hLsL q hq)
    have hNK : ∀ g ∈ (factor35 (primPartZ l)).map lll82Normalize, IntListBound g S := by
      intro g hg
      rw [List.mem_map] at hg
      obtain ⟨q, hq, rfl⟩ := hg
      exact NormalizeW.lll82Normalize_bound (hLsK q hq)
    have hNN : ((factor35 (primPartZ l)).map lll82Normalize).length =
        (factor35 (primPartZ l)).length := List.length_map _
    have hMt := MapNormalizeW.time_mono hLsN (le_refl S) (le_refl S)
    have hMa := MapNormalizeW.alloc_mono hLsN (le_refl S) (le_refl S)
    have hDt := DedupW.time_mono (show ((factor35 (primPartZ l)).map lll82Normalize).length ≤ S
      by omega) (le_refl S) (le_refl S)
    have hDa := DedupW.alloc_mono (show ((factor35 (primPartZ l)).map lll82Normalize).length ≤ S
      by omega)
    wram_exec [hdg₂, hzero₂, hd]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have g₃ : ∀ r : Fin 266, x₃.regs r = y₂.regs r := by intro r; subst hx₃; rfl
    -- the primitive part
    have hc3 := PrimPartZW.call_exec h83 (nb h83 la) (nb h83 beta) (nb h83 half)
      (nb h83 frontier) (nb h83 ct) (nb h83 sg) (nb h83 pf) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hw x₃ (rpa := pa) (l := l) (f := f + 2) (K := s)
      (by rw [g₃, hrg₂ beta, hbeta]) (by rw [g₃, hrg₂ half, hhalf]) (by rw [g₃, hF₂])
      (by rw [em₃, g₃, hrg₂ pa, hPa0]; exact ((hl.mono_mem hm₂x).mono (by omega)).toView)
      (by rw [g₃, hla₂]) hK0 (hfit'.of_le (by omega))
    wram_call hc3 with y₄ ⟨-, -, hpf₄, -, -, hpflo₄, hF₄hi, hm₄, hout₄⟩
    obtain ⟨F₄, hF₄e⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
    rw [hF₄e] at hpf₄ hF₄hi
    have hF₄lo : f + 2 ≤ F₄ := by have := hpf₄.1; omega
    have g₄ : ∀ r : Fin 266, 251 ≤ r.val → r ≠ ct → r ≠ sg → r ≠ pf → r ≠ frontier →
        y₄.regs r = x₃.regs r := fun r hr b₁ b₂ b₃ b₄ =>
      hout₄ r (nb h83 r (by omega)) b₁ b₂ b₃ b₄
    have hm₄x : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
      rw [hm₄ a (by omega), em₃, hm₂x a ha]
    have hb₄ : y₄.regs beta = radix w := by
      rw [g₄ beta (by decide) (by decide) (by decide) (by decide) (by decide), g₃, hrg₂ beta,
        hbeta]
    have hh₄ : y₄.regs half = w / 2 := by
      rw [g₄ half (by decide) (by decide) (by decide) (by decide) (by decide), g₃, hrg₂ half,
        hhalf]
    -- algorithm (3.5)
    wram_exec
    have hc5 := Factor35W.call_exec h251 (nb h251 beta) (nb h251 half) (nb h251 frontier)
      (nb h251 pF) (by decide) hw y₄ (rf := pf) (f := primPartZ l) (F := F₄) (S := S) hpp hppdeg
      hS0 hb₄ hh₄ hF₄e hpf₄ (hfit'.of_le (by omega))
    wram_call hc5 with y₆ ⟨hF₆, hF₆lo, hF₆hi, hm₆, hout₆⟩
    obtain ⟨F₆, hF₆e⟩ : ∃ F, y₆.regs frontier = F := ⟨_, rfl⟩
    rw [hF₆e] at hF₆ hF₆lo hF₆hi
    have g₆ : ∀ r : Fin 266, 251 ≤ r.val → r ≠ pF → r ≠ frontier → y₆.regs r = y₄.regs r :=
      fun r hr b₁ b₂ => hout₆ r (nb h251 r hr) b₁ b₂
    have hb₆ : y₆.regs beta = radix w := by
      rw [g₆ beta (by decide) (by decide) (by decide), hb₄]
    -- the normalization
    wram_exec
    have hc7 := MapNormalizeW.call_exec h79 (nb h79 beta) (nb h79 frontier) (nb h79 pG)
      (by decide) hw y₆ (rpl := pF) (Ls := factor35 (primPartZ l)) (f := F₆) (L := S) (K := S)
      hb₆ hF₆e hF₆ hLsL hLsK (hfit'.of_le (by omega))
    wram_call hc7 with y₈ ⟨hG₈, hG₈list, hF₈lo, hF₈hi, hm₈, hout₈⟩
    obtain ⟨F₈, hF₈e⟩ : ∃ F, y₈.regs frontier = F := ⟨_, rfl⟩
    rw [hF₈e] at hG₈list hF₈lo hF₈hi
    have g₈ : ∀ r : Fin 266, 251 ≤ r.val → r ≠ pG → r ≠ frontier → y₈.regs r = y₆.regs r :=
      fun r hr b₁ b₂ => hout₈ r (nb h79 r (by omega)) b₁ b₂
    -- the removal of duplicates
    have hc9 := DedupW.call_exec h41 (nb h41 frontier) (nb h41 res) (by decide) hw y₈
      (rpl := pG) (Ls := (factor35 (primPartZ l)).map lll82Normalize) (f := F₈) (L := S) (K := S)
      hF₈e (by rw [hG₈]; exact hG₈list) hNL hNK (hfit'.of_le (by omega))
    wram_call hc9 with y ⟨hres, hlist, hfr', hmem, hout⟩
    have gy : ∀ r : Fin 266, 251 ≤ r.val → r ≠ res → r ≠ frontier → y.regs r = y₈.regs r :=
      fun r hr b₁ b₂ => hout r (nb h41 r (by omega)) b₁ b₂
    have hregs (r : Fin 266) (hr : 251 ≤ r.val := by decide) (b₁ : r ≠ res := by decide)
        (b₂ : r ≠ frontier := by decide) (b₃ : r ≠ pG := by decide) (b₄ : r ≠ pF := by decide)
        (b₅ : r ≠ ct := by decide) (b₆ : r ≠ sg := by decide) (b₇ : r ≠ pf := by decide)
        (b₈ : r ≠ tl := by decide) (b₉ : r ≠ ld := by decide) (b₁₀ : r ≠ dg := by decide)
        (c₁ : r ≠ zero := by decide) (c₂ : r ≠ la := by decide) : y.regs r = x.regs r := by
      rw [gy r hr b₁ b₂, g₈ r hr b₃ b₂, g₆ r hr b₄ b₂, g₄ r hr b₅ b₆ b₇ b₂, g₃,
        hrg₂ r hr b₈ b₉ b₁₀ b₂ c₁ c₂]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, hregs pa, ?_, ?_⟩
    · unfold time
      omega
    · rw [hres, hfr', hrun]
      exact hlist
    · omega
    · unfold alloc
      omega
    · rw [hmem a (by omega), hm₈ a (by omega), hm₆ a (by omega), hm₄x a ha]
    · rw [hregs beta, hbeta]
    · rw [hregs half, hhalf]

/-- **The contract** `FactorCode.exec`: `CitedRun` within `(33 (s + 1))^33` instructions,
`s = intListSize l`. -/
theorem citedRun {w : ℕ} (x : Data 266) {f : ℕ} {l : List ℤ} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hl : IntListAt w x.mem (x.regs pa) l f)
    (hfit : Fits w (f + citedPolyBound 33 (intListSize l))) :
    CitedRun w program x frontier [pa, beta, half] f (citedPolyBound 33 (intListSize l))
      fun y => IntListListAt w y.mem (y.regs res) (Algorithm.lll82FactorOracle.run l)
        (y.regs frontier) := by
  have hal := alloc_le_cited (intListSize l)
  have hti := time_le_cited (intListSize l)
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exec hw x hbeta hhalf hf hl (hfit.of_le (by omega))
  refine ⟨y, hy.mono hti, h₁, h₂, by omega, h₄, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact h₅
  · rw [h₆, hbeta]
  · rw [h₇, hhalf]

end LLL82TopW

/-! ### The code of [LLL82] -/

/-- **[LLL82] on the word RAM, implemented**: `LLL82TopW.program` computes
`Algorithm.lll82FactorOracle.run` (the normalized irreducible factors by algorithm (3.5)) within
`citedPolyBound 33 (intListSize l)` instructions. -/
def lll82FactorCode : FactorCode Algorithm.lll82FactorOracle where
  r := 266
  code := LLL82TopW.program
  pa := LLL82TopW.pa
  beta := LLL82TopW.beta
  half := LLL82TopW.half
  frontier := LLL82TopW.frontier
  res := LLL82TopW.res
  roles_nodup := by decide
  c := 33
  run_size := FacTop.run_size_le (by norm_num)
  exec := fun x _ _ hw hbeta hhalf hf hl hfit => LLL82TopW.citedRun x hw hbeta hhalf hf hl hfit

end ShortestVectorLIP.WordRAM
