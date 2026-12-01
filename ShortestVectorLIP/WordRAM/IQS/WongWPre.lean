import ShortestVectorLIP.WordRAM.IQS.WongWChain
import ShortestVectorLIP.WordRAM.IQS.PreW

/-!
# [IQS18] on the word RAM: preimages and kernel vectors of a spanning list

One step of the second Wong sequence and of the path maps of the rank increment ([IQS17] Algorithm 2, lines 5 and 9;
`wongGens`, `pathMapGens`, `wongNextSpan` in `ShrunkSubspace/IQS/RankIncrement.lean` and `WordRAM/IQS/FormsFInc.lean`)
maps a list `L` of vectors back through `A₀`: the list `L.map (pre A₀) ++ kerList A₀` of the preimages of the vectors of
`L` and the spanning vectors of `ker A₀`, for the Bareiss finder. This module computes it on the word RAM from the
data of `A₀` (`A0DataAt`: the final Bareiss state, `δ`, `adj S` and the kernel list, computed once per rank increment).
It proves no numbered lemma of the paper.

## The program (`PreKerW`, 160 registers)

1. For `j < |L|`: `PreW` (bank `0, …, 139`) on the `j`-th vector of `L`, and the address of its output in a new record
   of a chain (`ChainOf`, `WongWChain.lean`) at the frontier.
2. For `j < card β`: the address of the `j`-th kernel vector (from the list of `A0DataAt`) in a new record.
3. `ChainListW` (bank `0, …, 11`): the list of the chain, in order.

No number is copied: the kernel vectors are shared with `A0DataAt`.

## Costs

For `m = card α`, `n = card β`, a list of `l` vectors and inputs (`δ`, `adj S`, the vectors) of at most `K` bits:
`time m n l K = l (PreW.time m n K + 20) + 12 n + ChainListW.time (l + n) + 40` and
`alloc m n l K = l (PreW.alloc m n K + 2) + 2 n + ChainListW.alloc (l + n)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-- The kernel list of the Bareiss finder has `card β` vectors. -/
theorem bareiss_kerList_length {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α]
    [DecidableEq β] (M : Matrix α β ℚ) : (MaxMinorFinder.bareiss.kerList M).length = FinEnum.card β := by
  rw [MaxMinorFinder.kerList, List.length_map, finEnum_length_toList]

namespace PreKerW

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

/-! ### Registers and program -/

/-- `PreW` input `pst` (bank register). -/
abbrev pPst : Fin 160 := 122
/-- `PreW` input `pdelta` (bank register). -/
abbrev pPdelta : Fin 160 := 123
/-- `PreW` input `padj` (bank register). -/
abbrev pPadj : Fin 160 := 124
/-- `PreW` input `pw` (bank register). -/
abbrev pPw : Fin 160 := 125
/-- `PreW` radix (bank register). -/
abbrev pBeta : Fin 160 := 126
/-- `PreW` half width (bank register). -/
abbrev pHalf : Fin 160 := 127
/-- `PreW` frontier (bank register). -/
abbrev pFrontier : Fin 160 := 128
/-- `PreW` output (bank register). -/
abbrev pRes : Fin 160 := 129
/-- `ChainListW` input `hd` (bank register). -/
abbrev cHd : Fin 160 := 0
/-- `ChainListW` input `nn` (bank register). -/
abbrev cNn : Fin 160 := 1
/-- `ChainListW` input `kk` (bank register). -/
abbrev cKk : Fin 160 := 2
/-- `ChainListW` frontier (bank register). -/
abbrev cFrontier : Fin 160 := 3
/-- `ChainListW` output (bank register). -/
abbrev cRes : Fin 160 := 4
/-- Input: the address of the record `A0DataAt` of `A₀` (preserved). -/
abbrev pq : Fin 160 := 140
/-- Input: the address of the list `L` (`FVecListAt`; preserved). -/
abbrev pl : Fin 160 := 141
/-- The radix (preserved). -/
abbrev beta : Fin 160 := 142
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 160 := 143
/-- The frontier. -/
abbrev frontier : Fin 160 := 144
/-- Output: the address of the list `L.map pre ++ kerList` (`FVecListAt`). -/
abbrev res : Fin 160 := 145
/-- Constant one. -/
abbrev one : Fin 160 := 146
/-- Constant two. -/
abbrev two : Fin 160 := 147
/-- `|L|`. -/
abbrev nl : Fin 160 := 148
/-- The number `card β` of kernel vectors. -/
abbrev nk : Fin 160 := 149
/-- The length `card β` of the vectors. -/
abbrev kk : Fin 160 := 150
/-- The newest record of the chain. -/
abbrev hd : Fin 160 := 151
/-- The loop index. -/
abbrev jj : Fin 160 := 152
/-- Scratch. -/
abbrev t : Fin 160 := 153
/-- Scratch. -/
abbrev s : Fin 160 := 154
/-- The address of the final Bareiss state. -/
abbrev cst : Fin 160 := 155
/-- The address of `δ`. -/
abbrev cd : Fin 160 := 156
/-- The address of `adj S`. -/
abbrev ca : Fin 160 := 157
/-- The address of the kernel list. -/
abbrev ck : Fin 160 := 158
/-- The second cell of a new record. -/
abbrev rec : Fin 160 := 159

/-- One vector of `L`: its preimage (`PreW`) and a new record with its address. -/
def preBody : Code .standard 160 := ram[
  t ← pl + two; t ← t + jj; t ← *t;
  pPst ← cst; pPdelta ← cd; pPadj ← ca; pPw ← t; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪PreW.program.rename (natBank (by norm_num))⟫;
  s ← pRes; t ← pFrontier;
  *t ← s; rec ← t + one; *rec ← hd; hd ← t; frontier ← rec + one; jj ← jj + one ]

/-- One kernel vector: a new record with its address. -/
def kerBody : Code .standard 160 := ram[
  t ← ck + two; t ← t + jj; s ← *t;
  t ← frontier; *t ← s; rec ← t + one; *rec ← hd; hd ← t; frontier ← rec + one; jj ← jj + one ]

/-- **`L.map pre ++ kerList` on the word RAM**: the pointers of the data of `A₀`, the chain of the preimages and of the
kernel vectors, and its list (`ChainListW`). -/
def program : Code .standard 160 := ram[
  one ← #1; two ← #2;
  cst ← *pq; t ← pq + one; cd ← *t; t ← t + one; ca ← *t; t ← t + one; ck ← *t;
  nl ← *pl; nk ← *ck; t ← ck + one; kk ← *t; hd ← #0; jj ← #0;
  while jj < nl do [ ⟪preBody⟫ ];
  jj ← #0;
  while jj < nk do [ ⟪kerBody⟫ ];
  cHd ← hd; t ← nl + nk; cNn ← t; cKk ← kk; cFrontier ← frontier;
  ⟪ChainListW.program.rename (natBank (by norm_num))⟫;
  res ← cRes; frontier ← cFrontier ]

/-! ### Costs -/

/-- The instruction bound, for an `m × n` matrix, a list of `l` vectors and inputs of at most `K` bits. -/
def time (m n l K : ℕ) : ℕ := l * (PreW.time m n K + 20) + 12 * n + ChainListW.time (l + n) + 40

/-- The cells allocated at the frontier. -/
def alloc (m n l K : ℕ) : ℕ := l * (PreW.alloc m n K + 2) + 2 * n + ChainListW.alloc (l + n)

/-- `time` is monotone. -/
theorem time_mono {m m' n n' l l' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hl : l ≤ l') (hK : K ≤ K') :
    time m n l K ≤ time m' n' l' K' := by
  unfold time
  have h₁ := PreW.time_mono hm hn hK
  have h₂ := Nat.mul_le_mul hl (show PreW.time m n K + 20 ≤ PreW.time m' n' K' + 20 by omega)
  have h₃ := ChainListW.time_mono (show l + n ≤ l' + n' by omega)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' l l' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hl : l ≤ l') (hK : K ≤ K') :
    alloc m n l K ≤ alloc m' n' l' K' := by
  unfold alloc
  have h₁ := PreW.alloc_mono hm hn hK
  have h₂ := Nat.mul_le_mul hl (show PreW.alloc m n K + 2 ≤ PreW.alloc m' n' K' + 2 by omega)
  have h₃ := ChainListW.alloc_mono (show l + n ≤ l' + n' by omega)
  omega

/-- **Closed form of `time`**: `time m n l K ≤ 5·10⁷ (l + 1) (n + 1)⁴ (K + 1)³`. -/
theorem time_le (m n l K : ℕ) : time m n l K ≤ 50000100 * (l + 1) * (n + 1) ^ 4 * (K + 1) ^ 3 := by
  unfold time ChainListW.time
  have h := PreW.time_le m n K
  obtain ⟨Z, hZ⟩ : ∃ Z, (n + 1) ^ 4 * (K + 1) ^ 3 = Z := ⟨_, rfl⟩
  have e₁ : 50000000 * (n + 1) ^ 4 * (K + 1) ^ 3 = 50000000 * Z := by rw [← hZ]; ring
  rw [e₁] at h
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn : n + 1 ≤ Z := by
    rw [← hZ]
    have h₁ : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc n + 1 ≤ (n + 1) ^ 4 := h₁
      _ = (n + 1) ^ 4 * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h₂
  have h₂ : l * (PreW.time m n K + 20) ≤ l * (50000020 * Z) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : 50000100 * (l + 1) * (n + 1) ^ 4 * (K + 1) ^ 3 = l * (50000100 * Z) + 50000100 * Z := by
    rw [← hZ]; ring
  rw [e₂]
  have h₃ : l * (50000020 * Z) + 8 * l ≤ l * (50000100 * Z) := by nlinarith
  omega

/-- **Closed form of `alloc`**: `alloc m n l K ≤ 210005 (l + 1) (n + 1)⁴ (K + 1)²`. -/
theorem alloc_le (m n l K : ℕ) : alloc m n l K ≤ 210005 * (l + 1) * (n + 1) ^ 4 * (K + 1) ^ 2 := by
  unfold alloc ChainListW.alloc
  have h := PreW.alloc_le m n K
  obtain ⟨Z, hZ⟩ : ∃ Z, (n + 1) ^ 4 * (K + 1) ^ 2 = Z := ⟨_, rfl⟩
  have e₁ : 210000 * (n + 1) ^ 4 * (K + 1) ^ 2 = 210000 * Z := by rw [← hZ]; ring
  rw [e₁] at h
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn : n + 1 ≤ Z := by
    rw [← hZ]
    have h₁ : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc n + 1 ≤ (n + 1) ^ 4 := h₁
      _ = (n + 1) ^ 4 * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h₂
  have h₂ : l * (PreW.alloc m n K + 2) ≤ l * (210002 * Z) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : 210005 * (l + 1) * (n + 1) ^ 4 * (K + 1) ^ 2 = l * (210005 * Z) + 210005 * Z := by
    rw [← hZ]; ring
  rw [e₂]
  have h₃ : l * (210002 * Z) + l ≤ l * (210005 * Z) := by nlinarith
  omega

/-! ### The preimages -/

/-- The invariant of the first loop after `j` vectors, from the data `y₀` at its start (frontier `f`): the registers
`140, …` other than the frontier, the chain head, the index and the scratch, the frontier, the chain of the preimages
of the first `j` vectors of `L` (newest first), and the memory below `f`. -/
def PInv (w : ℕ) (y₀ : Data 160) (M : Matrix α β ℚ) (L : List (α → ℚ)) (f A : ℕ) (j : ℕ) (y : Data 160) : Prop :=
  (∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec → y.regs q = y₀.regs q) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + j * A ∧
    ChainOf (FVecP w) y.mem (y.regs hd) ((L.take j).map (MaxMinorFinder.bareiss.pre M)).reverse (y.regs frontier) ∧
    (∀ a < f, y.mem a = y₀.mem a)

/-- The chain of the first `j + 1` preimages. -/
theorem take_succ_map_reverse {γ δ : Type*} (g : γ → δ) (L : List γ) {j : ℕ} (hj : j < L.length) :
    ((L.take (j + 1)).map g).reverse = g (L.get ⟨j, hj⟩) :: ((L.take j).map g).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append, List.reverse_append]
  rfl

set_option maxHeartbeats 1000000 in
/-- **One vector of `L`.** -/
theorem preBody_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 160) {M : Matrix α β ℚ} {L : List (α → ℚ)}
    {K f PS PD PA PL : ℕ}
    (r_pl : y₀.regs pl = PL) (r_cst : y₀.regs cst = PS) (r_cd : y₀.regs cd = PD) (r_ca : y₀.regs ca = PA)
    (r_one : y₀.regs one = 1) (r_two : y₀.regs two = 2) (r_beta : y₀.regs beta = radix w)
    (r_half : y₀.regs half = w / 2)
    (hst : BareissStateAt w y₀.mem PS (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w y₀.mem PD (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w y₀.mem PA
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hL : FVecListAt w y₀.mem PL L f) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ K)
    (hfit : Fits w (f + L.length * (PreW.alloc (FinEnum.card α) (FinEnum.card β) K + 2))) (y : Data 160)
    (hy : PInv w y₀ M L f (PreW.alloc (FinEnum.card α) (FinEnum.card β) K + 2) (y.regs jj) y)
    (hlt : y.regs jj < L.length) :
    ∃ z, ExecWithin w preBody y z (PreW.time (FinEnum.card α) (FinEnum.card β) K + 18) ∧
      PInv w y₀ M L f (PreW.alloc (FinEnum.card α) (FinEnum.card β) K + 2) (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hch, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ h, y.regs hd = h := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hch
  rw [hH] at hch
  set A := PreW.alloc (FinEnum.card α) (FinEnum.card β) K with hA
  have hAt : F + A + 2 ≤ f + L.length * (A + 2) := by
    have : (j + 1) * (A + 2) ≤ L.length * (A + 2) := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  have g : ∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec →
      y.regs q = y₀.regs q := hregs
  have s_pl : y.regs pl = PL := by rw [g pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_pl]
  have s_cst : y.regs cst = PS := by rw [g cst (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_cst]
  have s_cd : y.regs cd = PD := by rw [g cd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_cd]
  have s_ca : y.regs ca = PA := by rw [g ca (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_ca]
  have s_one : y.regs one = 1 := by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_one]
  have s_two : y.regs two = 2 := by rw [g two (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_two]
  have s_beta : y.regs beta = radix w := by rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by rw [g half (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_half]
  have hPL : PL + 1 + L.length < f := hL.1
  have hcell : y.mem (PL + 2 + j) = y₀.mem (PL + 2 + j) := hmem _ (by omega)
  have hv : FVecAt w y.mem (y₀.mem (PL + 2 + j)) (L.get ⟨j, hlt⟩) F :=
    ((hL.2.2.2 ⟨j, hlt⟩).mono_mem hmem).mono hF0
  have hf₁ : Fits w (PL + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (PL + 2 + j) := hfit.of_le (by omega)
  unfold preBody
  wram_exec [s_pl, s_two, hj, hcell, s_cst, s_cd, s_ca, s_beta, s_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (PreW.exec hw (x₁.comap (natBank (k := 140) (n := 160) (by norm_num))) (M := M)
    (u := L.get ⟨j, hlt⟩) (K := K) (f := F)
    (by show x₁.regs pBeta = radix w; subst hx₁; wram_simp [s_beta])
    (by show x₁.regs pHalf = w / 2; subst hx₁; wram_simp [s_half])
    (by show x₁.regs pFrontier = F; subst hx₁; wram_simp [hF])
    (by show BareissStateAt w x₁.mem (x₁.regs pPst) _ F; rw [em₁]; subst hx₁; wram_simp [s_cst]
        exact (hst.mono_mem hmem).mono hF0)
    (by show RatAt w x₁.mem (x₁.regs pPdelta) _ F; rw [em₁]; subst hx₁; wram_simp [s_cd]
        exact (hδ.mono_mem hmem).mono hF0)
    (by show MatAt w x₁.mem (x₁.regs pPadj) _ F; rw [em₁]; subst hx₁; wram_simp [s_ca]
        exact RatVec.matAt_mono (hadj.mono_mem hmem) hF0)
    (by show FVecAt w x₁.mem (x₁.regs pPw) _ F; rw [em₁]; subst hx₁; wram_simp; exact hv)
    hδb hadjb (fun i => hLb _ (List.get_mem _ _) i) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hpre₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs pFrontier = F' := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ p, y₁.regs pRes = p := ⟨_, rfl⟩
  have hpre₁' : FVecAt w y₁.mem P₁ (MaxMinorFinder.bareiss.pre M (L.get ⟨j, hlt⟩)) F₁ := by
    rw [← hP₁, ← hF₁]; exact hpre₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + A := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 160, 140 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have t_one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [s_one]
  have t_jj : y₁.regs jj = j := by rw [k₁ jj (by decide)]; subst hx₁; wram_simp [hj]
  have t_hd : y₁.regs hd = H := by rw [k₁ hd (by decide)]; subst hx₁; wram_simp [hH]
  have kr : ∀ q : Fin 160, 140 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq n₁ => by
    rw [k₁ q hq]
    have m₁ : q ≠ pPst := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ pPdelta := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ pPadj := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ pPw := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ pBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ pHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ pFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hmy : ∀ a < f, y₁.mem a = y₀.mem a := fun a ha => by rw [hmem₁ a (by omega), em₁, hmem a ha]
  have hch₁ : ChainOf (FVecP w) y₁.mem H ((L.take j).map (MaxMinorFinder.bareiss.pre M)).reverse F₁ :=
    ((hch.mono_mem_vec fun a ha => by rw [hmem₁ a ha, em₁]).mono_vec hlo₁')
  have hf₃ : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (j + 1) := hfit.of_le (by omega)
  have hpush := ChainOf.push_vec (r := P₁) hch₁ hpre₁'
  rw [← take_succ_map_reverse _ _ hlt] at hpush
  wram_exec [hP₁, hF₁, t_one, t_hd, t_jj]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp; omega, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [kr q h₁ h₅]
    exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · wram_simp
    have : (j + 1) * (A + 2) = j * (A + 2) + (A + 2) := Nat.succ_mul j (A + 2)
    omega
  · wram_simp
    exact hpush
  · wram_simp
    exact hmy a ha

/-! ### The kernel vectors -/

/-- The invariant of the second loop after `j` kernel vectors, from the data `y₁` at its start (frontier `F₁`): the
registers, the frontier, the chain of `L.map pre ++ (kerList).take j` (newest first), and the memory below `F₁`. -/
def KInv (w : ℕ) (y₁ : Data 160) (M : Matrix α β ℚ) (L : List (α → ℚ)) (F₁ : ℕ) (j : ℕ) (y : Data 160) : Prop :=
  (∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec → y.regs q = y₁.regs q) ∧
    F₁ ≤ y.regs frontier ∧ y.regs frontier ≤ F₁ + 2 * j ∧
    ChainOf (FVecP w) y.mem (y.regs hd)
      (L.map (MaxMinorFinder.bareiss.pre M) ++ (MaxMinorFinder.bareiss.kerList M).take j).reverse (y.regs frontier) ∧
    (∀ a < F₁, y.mem a = y₁.mem a)

/-- One more kernel vector in the chain. -/
theorem append_take_succ_reverse {γ : Type*} (L₁ L₂ : List γ) {j : ℕ} (hj : j < L₂.length) :
    (L₁ ++ L₂.take (j + 1)).reverse = L₂[j] :: (L₁ ++ L₂.take j).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, ← List.append_assoc, List.reverse_append]
  rfl

/-- **One kernel vector.** -/
theorem kerBody_exec {w : ℕ} (y₁ : Data 160) {M : Matrix α β ℚ} {L : List (α → ℚ)} {F₁ PK : ℕ}
    (r_ck : y₁.regs ck = PK) (r_one : y₁.regs one = 1) (r_two : y₁.regs two = 2)
    (hK : FVecListAt w y₁.mem PK (MaxMinorFinder.bareiss.kerList M) F₁)
    (hfit : Fits w (F₁ + 2 * FinEnum.card β)) (y : Data 160) (hy : KInv w y₁ M L F₁ (y.regs jj) y)
    (hlt : y.regs jj < FinEnum.card β) :
    ∃ z, ExecWithin w kerBody y z 10 ∧ KInv w y₁ M L F₁ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hch, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ h, y.regs hd = h := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hch
  rw [hH] at hch
  have hlen := bareiss_kerList_length M
  have hlt' : j < (MaxMinorFinder.bareiss.kerList M).length := by rw [hlen]; exact hlt
  have g : ∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec →
      y.regs q = y₁.regs q := hregs
  have s_ck : y.regs ck = PK := by rw [g ck (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), r_ck]
  have s_one : y.regs one = 1 := by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_one]
  have s_two : y.regs two = 2 := by rw [g two (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), r_two]
  have hPK : PK + 1 + (MaxMinorFinder.bareiss.kerList M).length < F₁ := hK.1
  have hcell : y.mem (PK + 2 + j) = y₁.mem (PK + 2 + j) := hmem _ (by omega)
  have hv : FVecAt w y.mem (y₁.mem (PK + 2 + j)) ((MaxMinorFinder.bareiss.kerList M)[j]) F :=
    ((hK.2.2.2 ⟨j, hlt'⟩).mono_mem hmem).mono hF0
  have hf₁ : Fits w (PK + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (PK + 2 + j) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (j + 1) := hfit.of_le (by omega)
  have hpush := ChainOf.push_vec (r := y₁.mem (PK + 2 + j)) hch hv
  rw [← append_take_succ_reverse _ _ hlt'] at hpush
  unfold kerBody
  wram_exec [s_ck, s_two, hj, hcell, hF, s_one, hH]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp; omega, by wram_simp; omega, ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp
    exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · wram_simp
    exact hpush
  · wram_simp
    exact hmem a ha

/-! ### The program -/

set_option maxHeartbeats 2000000 in
/-- **`L.map pre ++ kerList` on the word RAM.** For `w ≥ 2`, the record `A0DataAt` of a matrix `M : Matrix α β ℚ` at
`pq` (the final Bareiss state, `δ = bareiss.delta M`, the adjugate `adj S` of the maximal minor and
`bareiss.kerList M`) and a list `L` of vectors `α → ℚ` at `pl` (`FVecListAt`), both below the frontier `f`, `δ`,
`adj S` and the vectors of `L` of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc m n |L| K` fitting a word (`m = card α`, `n = card β`), the program writes the list
`L.map (bareiss.pre M) ++ bareiss.kerList M` (`FVecListAt`; the kernel vectors are shared) and leaves its address in
`res`, within `time m n |L| K` instructions; all new cells lie in `[f, f + alloc m n |L| K)`. Memory below `f`, the
radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {M : Matrix α β ℚ} {L : List (α → ℚ)} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : A0DataAt w x.mem (x.regs pq) M f) (hL : FVecListAt w x.mem (x.regs pl) L f)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) L.length K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) L.length K) ∧
      FVecListAt w y.mem (y.regs res) (L.map (MaxMinorFinder.bareiss.pre M) ++ MaxMinorFinder.bareiss.kerList M)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) L.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pq = x.regs pq ∧ y.regs pl = x.regs pl := by
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPQ] at hQ ⊢
  rw [hPL] at hL ⊢
  obtain ⟨hQf, hst, hδ, hadj, hker⟩ := hQ
  have hlen := bareiss_kerList_length M
  have hal : alloc (FinEnum.card α) (FinEnum.card β) L.length K = L.length * (PreW.alloc (FinEnum.card α)
      (FinEnum.card β) K + 2) + 2 * FinEnum.card β + (L.length + FinEnum.card β + 2) := rfl
  rw [hal] at hfit ⊢
  have hnl : x.mem PL = L.length := hL.length_eq
  have hnk : x.mem (x.mem (PQ + 3)) = FinEnum.card β := by rw [hker.length_eq, hlen]
  have hkk : x.mem (x.mem (PQ + 3) + 1) = FinEnum.card β := hker.2.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfq₁ : Fits w (PQ + 1) := hfit.of_le (by omega)
  have hfq₂ : Fits w (PQ + 1 + 1) := hfit.of_le (by omega)
  have hfq₃ : Fits w (PQ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hPK : x.mem (PQ + 3) + 1 + (MaxMinorFinder.bareiss.kerList M).length < f := hker.1
  have hfk : Fits w (x.mem (PQ + 3) + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPQ, hPL, hnl, hnk, hkk]
  refine WP.name fun y₀ hy₀ => ?_
  have e_mem : y₀.mem = x.mem := by subst hy₀; rfl
  have e_jj : y₀.regs jj = 0 := by subst hy₀; wram_simp
  have e_r : ∀ q : Fin 160, q ≠ one → q ≠ two → q ≠ cst → q ≠ t → q ≠ cd → q ≠ ca → q ≠ ck → q ≠ nl → q ≠ nk →
      q ≠ kk → q ≠ hd → q ≠ jj → y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂; subst hy₀; wram_simp
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e_two : y₀.regs two = 2 := by subst hy₀; wram_simp
  have e_cst : y₀.regs cst = x.mem PQ := by subst hy₀; wram_simp [hPQ]
  have e_cd : y₀.regs cd = x.mem (PQ + 1) := by subst hy₀; wram_simp [hPQ]
  have e_ca : y₀.regs ca = x.mem (PQ + 2) := by subst hy₀; wram_simp [hPQ]
  have e_ck : y₀.regs ck = x.mem (PQ + 3) := by subst hy₀; wram_simp [hPQ]
  have e_nl : y₀.regs nl = L.length := by subst hy₀; wram_simp [hPL, hnl]
  have e_nk : y₀.regs nk = FinEnum.card β := by subst hy₀; wram_simp [hPQ, hnk]
  have e_kk : y₀.regs kk = FinEnum.card β := by subst hy₀; wram_simp [hPQ, hkk]
  have e_pl : y₀.regs pl = PL := by
    rw [e_r pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPL]
  have e_pq : y₀.regs pq = PQ := by
    rw [e_r pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPQ]
  have e_beta : y₀.regs beta = radix w := by
    rw [e_r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hbeta]
  have e_half : y₀.regs half = w / 2 := by
    rw [e_r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hhalf]
  have e_fr : y₀.regs frontier = f := by
    rw [e_r frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  -- the preimages
  have hI₀ : PInv w y₀ M L f (PreW.alloc (FinEnum.card α) (FinEnum.card β) K + 2) (y₀.regs jj) y₀ := by
    rw [e_jj]
    exact ⟨fun _ _ _ _ _ _ _ _ => rfl, by rw [e_fr], by rw [e_fr]; omega, by
      rw [List.take_zero, List.map_nil, List.reverse_nil]; exact ChainOf.nil, fun _ _ => rfl⟩
  obtain ⟨y₁, hrun₁, ⟨hregs₁, hF0₁, hF1₁, hch₁, hmem₁⟩, -⟩ := ExecWithin.loop_count (index := jj) (limit := nl)
    (N := L.length) (T := PreW.time (FinEnum.card α) (FinEnum.card β) K + 18) (body := preBody)
    (PInv w y₀ M L f (PreW.alloc (FinEnum.card α) (FinEnum.card β) K + 2))
    (fun z hz => by rw [hz.1 nl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_nl])
    (preBody_exec hw y₀ e_pl e_cst e_cd e_ca e_one e_two e_beta e_half (by rw [e_mem]; exact hst)
      (by rw [e_mem]; exact hδ) (by rw [e_mem]; exact hadj) (by rw [e_mem]; exact hL) hδb hadjb hLb
      (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [e_jj, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hF0₁ hF1₁ hch₁
  rw [List.take_of_length_le (le_of_eq rfl)] at hch₁
  have g₁ : ∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec →
      y₁.regs q = y₀.regs q := hregs₁
  have f_ck : y₁.regs ck = x.mem (PQ + 3) := by
    rw [g₁ ck (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_ck]
  have f_one : y₁.regs one = 1 := by
    rw [g₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_one]
  have f_two : y₁.regs two = 2 := by
    rw [g₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_two]
  have f_nk : y₁.regs nk = FinEnum.card β := by
    rw [g₁ nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_nk]
  -- the kernel vectors
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have e₂_jj : y₂.regs jj = 0 := by subst hy₂; wram_simp
  have e₂_mem : y₂.mem = y₁.mem := by subst hy₂; rfl
  have e₂_r : ∀ q : Fin 160, q ≠ jj → y₂.regs q = y₁.regs q := by intro q h; subst hy₂; wram_simp
  have hK₂ : FVecListAt w y₂.mem (x.mem (PQ + 3)) (MaxMinorFinder.bareiss.kerList M) F₁ := by
    rw [e₂_mem]
    exact (hker.mono_mem fun a ha => by rw [hmem₁ a ha, e_mem]).mono hF0₁
  have hJ₀ : KInv w y₂ M L F₁ (y₂.regs jj) y₂ := by
    rw [e₂_jj]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, by rw [e₂_r frontier (by decide), hF₁], by
      rw [e₂_r frontier (by decide), hF₁]; omega, ?_, fun _ _ => rfl⟩
    rw [List.take_zero, List.append_nil, e₂_r hd (by decide), e₂_r frontier (by decide), hF₁, e₂_mem]
    exact hch₁
  obtain ⟨y₃, hrun₃, ⟨hregs₃, hF0₃, hF1₃, hch₃, hmem₃⟩, -⟩ := ExecWithin.loop_count (index := jj) (limit := nk)
    (N := FinEnum.card β) (T := 10) (body := kerBody) (KInv w y₂ M L F₁)
    (fun z hz => by rw [hz.1 nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e₂_r nk (by decide), f_nk])
    (kerBody_exec y₂ (by rw [e₂_r ck (by decide), f_ck]) (by rw [e₂_r one (by decide), f_one])
      (by rw [e₂_r two (by decide), f_two]) hK₂ (hfit.of_le (by omega)))
    (by omega) hJ₀
  rw [e₂_jj, Nat.sub_zero] at hrun₃
  refine WP.of_execWithin hrun₃ ?_
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hF0₃ hF1₃ hch₃
  rw [← hlen, List.take_of_length_le (le_of_eq rfl)] at hch₃
  have g₃ : ∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec →
      y₃.regs q = y₁.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [hregs₃ q h₁ h₂ h₃ h₄ h₅ h₆ h₇, e₂_r q h₄]
  have r_nl : y₃.regs nl = L.length := by
    rw [g₃ nl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ nl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_nl]
  have r_nk : y₃.regs nk = FinEnum.card β := by
    rw [g₃ nk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), f_nk]
  have r_kk : y₃.regs kk = FinEnum.card β := by
    rw [g₃ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_kk]
  have hfl : Fits w (L.length + FinEnum.card β) := hfit.of_le (by omega)
  have hlen' : (L.map (MaxMinorFinder.bareiss.pre M) ++ MaxMinorFinder.bareiss.kerList M).length =
      L.length + FinEnum.card β := by
    rw [List.length_append, List.length_map, hlen]
  -- the list of the chain
  wram_exec [r_nl, r_nk, r_kk, hF₃]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (ChainListW.exec hw (x₄.comap (natBank (k := 12) (n := 160) (by norm_num)))
    (L := L.map (MaxMinorFinder.bareiss.pre M) ++ MaxMinorFinder.bareiss.kerList M) (f := F₃)
    (by show x₄.regs cFrontier = F₃; subst hx₄; wram_simp [hF₃])
    (by show x₄.regs cNn = _; rw [hlen']; subst hx₄; wram_simp [r_nl, r_nk])
    (by show x₄.regs cKk = FinEnum.card β; subst hx₄; wram_simp [r_kk])
    (by show ChainOf (FVecP w) x₄.mem (x₄.regs cHd) _ F₃; rw [em₄]; subst hx₄; wram_simp; exact hch₃)
    (by rw [hlen']; exact hfit.of_le (by unfold ChainListW.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hlist₄, hres₄, hfr₄, hmem₄, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin 160, 12 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq => hout₄ q (natBank_ne _ hq)
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs cFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₄, hR₄⟩ : ∃ r, y₄.regs cRes = r := ⟨_, rfl⟩
  have hlist₄' : FVecListAt w y₄.mem R₄ (L.map (MaxMinorFinder.bareiss.pre M) ++ MaxMinorFinder.bareiss.kerList M)
      F₄ := by rw [← hR₄, ← hF₄]; exact hlist₄
  have hfr₄' : F₄ = F₃ + (L.length + FinEnum.card β + 2) := by
    rw [← hF₄, ← hlen']; exact hfr₄
  have g₄ : ∀ q : Fin 160, 140 ≤ q.val → q ≠ frontier → q ≠ hd → q ≠ jj → q ≠ t → q ≠ s → q ≠ rec →
      y₄.regs q = y₀.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [k₄ q (by omega)]
    have m₁ : q ≠ cHd := RatVec.fin_ne_of_lt h₁ (by decide)
    have m₂ : q ≠ cNn := RatVec.fin_ne_of_lt h₁ (by decide)
    have m₃ : q ≠ cKk := RatVec.fin_ne_of_lt h₁ (by decide)
    have m₄ : q ≠ cFrontier := RatVec.fin_ne_of_lt h₁ (by decide)
    subst hx₄; wram_simp
    rw [g₃ q h₁ h₂ h₃ h₄ h₅ h₆ h₇, g₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  wram_exec [hR₄, hF₄]
  have eT₁ : L.length * (PreW.time (FinEnum.card α) (FinEnum.card β) K + 18 + 2) =
      L.length * (PreW.time (FinEnum.card α) (FinEnum.card β) K + 20) := rfl
  have eT₂ : FinEnum.card β * (10 + 2) = 12 * FinEnum.card β := by ring
  refine ⟨by unfold time ChainListW.time; rw [hlen', eT₁, eT₂]; omega, by wram_simp; exact hlist₄', by wram_simp; omega,
    by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₄ a (by omega), em₄, hmem₃ a (by omega), e₂_mem, hmem₁ a ha, e_mem], ?_, ?_, ?_,
    ?_⟩
  · wram_simp
    rw [g₄ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_beta]
  · wram_simp
    rw [g₄ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_half]
  · wram_simp
    rw [g₄ pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pq]
  · wram_simp
    rw [g₄ pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pl]

/-- **`L.map pre ++ kerList` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 160 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : Matrix α β ℚ} {L : List (α → ℚ)} {K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hQ : A0DataAt w x.mem (x.regs (g pq)) M f) (hL : FVecListAt w x.mem (x.regs (g pl)) L f)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) L.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) L.length K) ∧
      FVecListAt w y.mem (y.regs (g res)) (L.map (MaxMinorFinder.bareiss.pre M) ++ MaxMinorFinder.bareiss.kerList M)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) L.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hQ hL hδb hadjb hLb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end PreKerW

end ShortestVectorLIP.WordRAM.IqsW
