import ShortestVectorLIP.WordRAM.IQS.IncRankW
import ShortestVectorLIP.WordRAM.IQS.BackSelW2
import ShortestVectorLIP.WordRAM.IQS.ExitSearchW
import ShortestVectorLIP.WordRAM.IQS.A0DataW

/-!
# [IQS18] on the word RAM: the rank increment, II (the program)

The program `IncRankW.program` (384 registers) computes `incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S`,
`S = {0, …, k − 1}` ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25), in the register layout of the
contract `IncRankSpec` (`WordRAM/IQS/Specs.lean`). It proves no numbered lemma of the paper.

1. `prologue`: the data of `A₀` once (`A0DataW`), its rank `R`, and the exit search of the second Wong sequence
   (`ExitSearchW`), which keeps the members `wongGens k` it computes in a chain;
2. if no exit index was found (`certBranch`): the certificate list `(wongGens (R + 1)).map pre ++ kerList` (`PreKerW`) of
   the last member;
3. otherwise (`exitBranch`): failure if the exit index `ℓ` exceeds `d'`, else the backward selection (`BackSelW`) on the
   chain of `wongGens (ℓ − 1), …, wongGens 0` and then the pencil step (`pathBranch`, `IncRankW.lean`);
4. `epilogue`: the record `IncResAt` of the result.

Every number is bounded by `K = kb m n d β = A0DataW.kerBits (m d) (n d) β`, which bounds the entries of `adj S` for
entries of `A₀` of at most `β` bits (`AdjW.ratBits_adjugate_bareissMinor_le`), and `β` itself.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix Kronecker

namespace IncRankW

variable {p m n d : ℕ}

/-! ### Code -/

/-- The certificate list of the last member, `(wongGens (R + 1)).map pre ++ kerList` (`PreKerW`). -/
def certBranch : Code .standard 384 := ram[
  kPq ← qd; kPl ← ccur; kBeta ← irBeta; kHalf ← irHalf; kFrontier ← irFrontier;
  ⟪PreKerW.program.rename (natBank (by norm_num))⟫;
  irFrontier ← kFrontier; ptr ← kRes; tag ← zero ]

/-- The backward selection (`BackSelW`) on the chain of `wongGens (ℓ − 1), …, wongGens 0`, then the pencil step. -/
def selBranch : Code .standard 384 := ram[
  t ← chd + one; t ← *t;
  bPb ← irPb; bDd ← irD; bPa ← irPa; bPq ← qd; bPt ← t; bEll ← lel; bBeta ← irBeta; bHalf ← irHalf;
  bFrontier ← irFrontier;
  ⟪BackSelW.program.rename (natBank (by norm_num))⟫;
  irFrontier ← bFrontier; csq ← bRes; flg ← bFlag;
  if flg = zero then [ tag ← two ] else [ ⟪pathBranch⟫ ] ]

/-- Failure if the exit index exceeds `d'`, otherwise `selBranch`. -/
def exitBranch : Code .standard 384 := ram[ if irDp < lel then [ tag ← two ] else [ ⟪selBranch⟫ ] ]

/-- The data of `A₀` (`A0DataW`), its rank `R`, and the exit search (`ExitSearchW`). -/
def prologue : Code .standard 384 := ram[
  one ← #1; two ← #2; zero ← #0;
  aPm ← irPa; aBeta ← irBeta; aHalf ← irHalf; aFrontier ← irFrontier;
  ⟪A0DataW.program.rename (natBank (by norm_num))⟫;
  qd ← aRes; irFrontier ← aFrontier;
  t ← *qd; t ← t + two; rr ← *t;
  ePb ← irPb; eDd ← irD; ePa ← irPa; ePq ← qd; eBeta ← irBeta; eHalf ← irHalf; eFrontier ← irFrontier;
  ⟪ExitSearchW.program.rename (natBank (by norm_num))⟫;
  irFrontier ← eFrontier; fnd ← eFound; lel ← eEll; chd ← eHd; ccur ← eCur ]

/-- **The rank increment on the word RAM** ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25). -/
def program : Code .standard 384 := ram[
  ⟪prologue⟫;
  if fnd = zero then [ ⟪certBranch⟫ ] else [ ⟪exitBranch⟫ ];
  ⟪epilogue⟫ ]

/-! ### Costs -/

/-- The bit bound of every number: `A0DataW.kerBits (m d) (n d) β`. -/
def kb (m n d β : ℕ) : ℕ := A0DataW.kerBits (m * d) (n * d) β

/-- The instruction bound. -/
def instr (p m n d d' k β : ℕ) : ℕ :=
  A0DataW.time (m * d) (n * d) β + ExitSearchW.time p m n d (kb m n d β) +
    PreKerW.time (m * d) (n * d) (m * d) (kb m n d β) + BackSelW.time p m n d d' (kb m n d β) +
    pathTime m n d d' k (kb m n d β) + 100

/-- The cells allocated at the frontier. -/
def allocB (p m n d d' k β : ℕ) : ℕ :=
  A0DataW.alloc (m * d) (n * d) β + ExitSearchW.alloc p m n d (kb m n d β) +
    PreKerW.alloc (m * d) (n * d) (m * d) (kb m n d β) + BackSelW.alloc p m n d d' (kb m n d β) +
    pathAlloc m n d d' k (kb m n d β) + 2

/-- The bound of the contract: instructions and cells. -/
def time (p m n d d' k β : ℕ) : ℕ := instr p m n d d' k β + allocB p m n d d' k β

/-- `kb` is monotone. -/
theorem kb_mono {m m' n n' d d' β β' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β') :
    kb m n d β ≤ kb m' n' d' β' :=
  A0DataW.kerBits_mono (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hn hd) hβ

/-- `β ≤ kb m n d β`. -/
theorem le_kb (m n d β : ℕ) : β ≤ kb m n d β := by unfold kb A0DataW.kerBits; omega

/-- `pathTime` is monotone. -/
theorem pathTime_mono {m m' n n' d d₁ e e' k k' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d₁) (he : e ≤ e')
    (hk : k ≤ k') (hK : K ≤ K') : pathTime m n d e k K ≤ pathTime m' n' d₁ e' k' K' := by
  unfold pathTime
  have h₁ := PathPencilW.time_mono hm hn hd he
  have h₂ := FinderW.time_mono (Nat.mul_le_mul (Nat.mul_le_mul hm hd) he) (Nat.mul_le_mul (Nat.mul_le_mul hn hd) he)
    hK
  have h₃ := FindLambdaW.time_mono (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hn hd) he hk hK
  omega

/-- `pathAlloc` is monotone. -/
theorem pathAlloc_mono {m m' n n' d d₁ e e' k k' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d₁) (he : e ≤ e')
    (hk : k ≤ k') (hK : K ≤ K') : pathAlloc m n d e k K ≤ pathAlloc m' n' d₁ e' k' K' := by
  unfold pathAlloc
  have h₁ := PathPencilW.alloc_mono hm hn hd he
  have h₂ := FinderW.alloc_mono (Nat.mul_le_mul (Nat.mul_le_mul hm hd) he) (Nat.mul_le_mul (Nat.mul_le_mul hn hd) he)
    hK
  have h₃ := FindLambdaW.alloc_mono (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hn hd) he hk hK
  omega

/-- `instr` is monotone. -/
theorem instr_mono {p p₁ m m₁ n n₁ d d₁ d' d₁' k k₁ β β₁ : ℕ} (hp : p ≤ p₁) (hm : m ≤ m₁) (hn : n ≤ n₁)
    (hd : d ≤ d₁) (hd' : d' ≤ d₁') (hk : k ≤ k₁) (hβ : β ≤ β₁) :
    instr p m n d d' k β ≤ instr p₁ m₁ n₁ d₁ d₁' k₁ β₁ := by
  unfold instr
  have hK := kb_mono hm hn hd hβ
  have hmd : m * d ≤ m₁ * d₁ := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n₁ * d₁ := Nat.mul_le_mul hn hd
  have h₁ := A0DataW.time_mono hmd hnd hβ
  have h₂ := ExitSearchW.time_mono hp hm hn hd hK
  have h₃ := PreKerW.time_mono hmd hnd hmd hK
  have h₄ := BackSelW.time_mono hp hm hn hd hd' hK
  have h₅ := pathTime_mono hm hn hd hd' hk hK
  omega

/-- `allocB` is monotone. -/
theorem allocB_mono {p p₁ m m₁ n n₁ d d₁ d' d₁' k k₁ β β₁ : ℕ} (hp : p ≤ p₁) (hm : m ≤ m₁) (hn : n ≤ n₁)
    (hd : d ≤ d₁) (hd' : d' ≤ d₁') (hk : k ≤ k₁) (hβ : β ≤ β₁) :
    allocB p m n d d' k β ≤ allocB p₁ m₁ n₁ d₁ d₁' k₁ β₁ := by
  unfold allocB
  have hK := kb_mono hm hn hd hβ
  have hmd : m * d ≤ m₁ * d₁ := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n₁ * d₁ := Nat.mul_le_mul hn hd
  have h₁ := A0DataW.alloc_mono hmd hnd hβ
  have h₂ := ExitSearchW.alloc_mono hp hm hn hd hK
  have h₃ := PreKerW.alloc_mono hmd hnd hmd hK
  have h₄ := BackSelW.alloc_mono hp hm hn hd hd' hK
  have h₅ := pathAlloc_mono hm hn hd hd' hk hK
  omega

/-- **`time` is monotone** in all seven parameters. -/
theorem time_mono {p p₁ m m₁ n n₁ d d₁ d' d₁' k k₁ β β₁ : ℕ} (hp : p ≤ p₁) (hm : m ≤ m₁) (hn : n ≤ n₁)
    (hd : d ≤ d₁) (hd' : d' ≤ d₁') (hk : k ≤ k₁) (hβ : β ≤ β₁) :
    time p m n d d' k β ≤ time p₁ m₁ n₁ d₁ d₁' k₁ β₁ := by
  unfold time
  have h₁ := instr_mono hp hm hn hd hd' hk hβ
  have h₂ := allocB_mono hp hm hn hd hd' hk hβ
  omega

/-! ### The backward selection and the exit branch -/

/-- The chain of the members up to the exit index `ℓ` starts with `wongGens ℓ`, then `wongGens (ℓ − 1), …, wongGens 0`. -/
theorem wongChain_eq_cons (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ)
    (ℓ : ℕ) : ExitSearchW.wongChain B A₀ ℓ = wongGens MaxMinorFinder.bareiss A₀ (blowup B d) ℓ ::
      (List.range ℓ).reverse.map (wongGens MaxMinorFinder.bareiss A₀ (blowup B d)) := by
  simp only [ExitSearchW.wongChain, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 4000000 in
/-- **The backward selection and the pencil step** ([IQS17] Algorithm 2, lines 9–25), for an exit index `ℓ ≤ d'`: the
result `incrementFromExit bareiss A₀ (blowup B d) ℓ d' S` in the registers. -/
theorem selBranch_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {d' k K F PB PA Q H ℓ : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_pb : y.regs irPb = PB) (r_d : y.regs irD = d) (r_pa : y.regs irPa = PA) (r_dp : y.regs irDp = d')
    (r_k : y.regs irK = k) (r_qd : y.regs qd = Q) (r_chd : y.regs chd = H) (r_lel : y.regs lel = ℓ)
    (r_rr : y.regs rr = MaxMinorFinder.bareiss.rk A₀) (r_one : y.regs one = 1) (r_two : y.regs two = 2)
    (r_zero : y.regs zero = 0)
    (hB : RatFamAt w y.mem PB B F) (hA : FMatAt w y.mem PA A₀ F) (hQ : A0DataAt w y.mem Q A₀ F)
    (hT : ChainOf (FListP w) y.mem H (ExitSearchW.wongChain B A₀ ℓ) F) (hℓd : ℓ ≤ d')
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hCb : ∀ (cs : List (Fin p × Fin d × Fin d)) i j, ratBits (pathPencil (blowup B d) cs d' i j) ≤ K)
    (hPenb : ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℕ), c < k → ∀ i j,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • pathPencil (blowup B d) cs d') i j) ≤ K)
    (hfit : Fits w (F + (BackSelW.alloc p m n d ℓ K + pathAlloc m n d d' k K))) :
    ∃ z, ExecWithin w selBranch y z (BackSelW.time p m n d ℓ K + pathTime m n d d' k K + 30) ∧
      ResRegs w z (incrementFromExit MaxMinorFinder.bareiss A₀ (blowup B d) ℓ d'
        ((List.range k).map (Nat.cast : ℕ → ℚ))) (z.regs irFrontier) ∧
      F ≤ z.regs irFrontier ∧ z.regs irFrontier ≤ F + (BackSelW.alloc p m n d ℓ K + pathAlloc m n d d' k K) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ tag → q ≠ ptr → q ≠ t → q ≠ pcc → q ≠ rkc → q ≠ rd →
        q ≠ csq → q ≠ flg → z.regs q = y.regs q := by
  rw [wongChain_eq_cons] at hT
  obtain ⟨hHF, -, hT'⟩ := hT
  have hf₁ : Fits w (H + 1) := hfit.of_le (by omega)
  unfold selBranch
  wram_exec [r_chd, r_one, r_pb, r_d, r_pa, r_qd, r_lel, r_beta, r_half, r_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (BackSelW.exec hw (x₁.comap (natBank (k := 202) (n := 384) (by norm_num))) (ℓ := ℓ) (K := K) (f := F)
    (B := B) (A₀ := A₀)
    (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [r_beta])
    (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp [r_half])
    (by show x₁.regs bFrontier = F; subst hx₁; wram_simp [r_fr])
    (by show x₁.regs bDd = d; subst hx₁; wram_simp [r_d])
    (by show x₁.regs bEll = ℓ; subst hx₁; wram_simp [r_lel])
    (by show RatFamAt w x₁.mem (x₁.regs bPb) B F; rw [em₁]; subst hx₁; wram_simp [r_pb]; exact hB)
    (by show FMatAt w x₁.mem (x₁.regs bPa) A₀ F; rw [em₁]; subst hx₁; wram_simp [r_pa]; exact hA)
    (by show A0DataAt w x₁.mem (x₁.regs bPq) A₀ F; rw [em₁]; subst hx₁; wram_simp [r_qd]; exact hQ)
    (by show ChainOf (FListP w) x₁.mem (x₁.regs bPt) _ F; rw [em₁]; subst hx₁; wram_simp [r_chd]; exact hT')
    hAb hBb hδb hadjb hPb hUb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs bFrontier = F' := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + BackSelW.alloc p m n d ℓ K := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 384, 202 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have kr₁ : ∀ q : Fin 384, 203 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq n₁ => by
    rw [k₁ q (by omega)]
    have m₁ : q ≠ bPb := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ bDd := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ bPa := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ bPq := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₅ : q ≠ bPt := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₆ : q ≠ bEll := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₇ : q ≠ bBeta := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₈ : q ≠ bHalf := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    have m₉ : q ≠ bFrontier := RatVec.fin_ne_of_lt (show 202 ≤ q.val by omega) (by decide)
    subst hx₁; wram_simp
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have u_zero : y₁.regs zero = 0 := by rw [kr₁ zero (by decide) (by decide), r_zero]
  have u_two : y₁.regs two = 2 := by rw [kr₁ two (by decide) (by decide), r_two]
  cases hbs : backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] with
  | none =>
    rw [hbs] at hres₁
    have hfl0 : y₁.regs bFlag = 0 := hres₁
    rw [incrementFromExit_of_le_none _ _ _ hℓd hbs]
    wram_exec [hF₁, hfl0, u_zero, u_two]
    exact ⟨by dsimp only [ResRegs]; wram_simp, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hm₁ a ha, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => by wram_simp; exact kr₁ q h₁ h₅⟩
  | some cs =>
    rw [hbs] at hres₁
    obtain ⟨hfl1, hCS₁⟩ := hres₁
    obtain ⟨CS, hCSv⟩ : ∃ v, y₁.regs bRes = v := ⟨_, rfl⟩
    have hCS₁' : CsListAt y₁.mem CS cs F₁ := by rw [← hCSv, ← hF₁]; exact hCS₁
    have hfl1' : y₁.regs bFlag = 1 := hfl1
    rw [incrementFromExit_of_le_some _ _ _ hℓd hbs]
    wram_exec [hF₁, hfl1', u_zero, hCSv]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have kx : ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ csq → q ≠ flg → q ≠ t → x₂.regs q = y.regs q :=
      fun q hq n₁ n₂ n₃ n₄ => by rw [← kr₁ q hq n₄]; subst hx₂; wram_simp
    obtain ⟨z, hz, hres, hlo₂, hhi₂, hmem₂, hregs₂⟩ := pathBranch_exec hw x₂ (B := B) (A₀ := A₀) (cs := cs)
      (K := K) (F := F₁) (PB := PB) (PA := PA) (CS := CS)
      (by rw [kx irBeta (by decide) (by decide) (by decide) (by decide) (by decide), r_beta])
      (by rw [kx irHalf (by decide) (by decide) (by decide) (by decide) (by decide), r_half])
      (by subst hx₂; wram_simp [hF₁])
      (by rw [kx irPb (by decide) (by decide) (by decide) (by decide) (by decide), r_pb])
      (by rw [kx irD (by decide) (by decide) (by decide) (by decide) (by decide), r_d])
      (by rw [kx irPa (by decide) (by decide) (by decide) (by decide) (by decide), r_pa])
      (by rw [kx irDp (by decide) (by decide) (by decide) (by decide) (by decide), r_dp])
      (by rw [kx irK (by decide) (by decide) (by decide) (by decide) (by decide), r_k])
      (by subst hx₂; wram_simp [hCSv])
      (by rw [kx rr (by decide) (by decide) (by decide) (by decide) (by decide), r_rr])
      (by rw [kx one (by decide) (by decide) (by decide) (by decide) (by decide), r_one])
      (by rw [kx two (by decide) (by decide) (by decide) (by decide) (by decide), r_two])
      (by rw [kx zero (by decide) (by decide) (by decide) (by decide) (by decide), r_zero])
      (by rw [em₂]; exact ((hB.mono_mem hm₁).mono hlo₁'))
      (by rw [em₂]; exact ((hA.mono_mem hm₁).mono hlo₁'))
      (by rw [em₂]; exact hCS₁') hAb (hCb cs) (hPenb cs) (hfit.of_le (by omega))
    refine WP.of_execWithin hz ?_
    refine ⟨by omega, hres, by omega, by omega, fun a ha => by rw [hmem₂ a (by omega), em₂, hm₁ a ha],
      fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_⟩
    rw [hregs₂ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, kx q h₁ h₂ h₉ h₁₀ h₅]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
/-- **The exit branch** ([IQS17] Algorithm 2, lines 9–25): the result `incrementFromExit bareiss A₀ (blowup B d) ℓ d' S`
in the registers. -/
theorem exitBranch_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {d' k K F PB PA Q H ℓ : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_pb : y.regs irPb = PB) (r_d : y.regs irD = d) (r_pa : y.regs irPa = PA) (r_dp : y.regs irDp = d')
    (r_k : y.regs irK = k) (r_qd : y.regs qd = Q) (r_chd : y.regs chd = H) (r_lel : y.regs lel = ℓ)
    (r_rr : y.regs rr = MaxMinorFinder.bareiss.rk A₀) (r_one : y.regs one = 1) (r_two : y.regs two = 2)
    (r_zero : y.regs zero = 0)
    (hB : RatFamAt w y.mem PB B F) (hA : FMatAt w y.mem PA A₀ F) (hQ : A0DataAt w y.mem Q A₀ F)
    (hT : ChainOf (FListP w) y.mem H (ExitSearchW.wongChain B A₀ ℓ) F)
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hCb : ∀ (cs : List (Fin p × Fin d × Fin d)) i j, ratBits (pathPencil (blowup B d) cs d' i j) ≤ K)
    (hPenb : ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℕ), c < k → ∀ i j,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • pathPencil (blowup B d) cs d') i j) ≤ K)
    (hfit : Fits w (F + (BackSelW.alloc p m n d d' K + pathAlloc m n d d' k K))) :
    ∃ z, ExecWithin w exitBranch y z (BackSelW.time p m n d d' K + pathTime m n d d' k K + 32) ∧
      ResRegs w z (incrementFromExit MaxMinorFinder.bareiss A₀ (blowup B d) ℓ d'
        ((List.range k).map (Nat.cast : ℕ → ℚ))) (z.regs irFrontier) ∧
      F ≤ z.regs irFrontier ∧ z.regs irFrontier ≤ F + (BackSelW.alloc p m n d d' K + pathAlloc m n d d' k K) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ tag → q ≠ ptr → q ≠ t → q ≠ pcc → q ≠ rkc → q ≠ rd →
        q ≠ csq → q ≠ flg → z.regs q = y.regs q := by
  unfold exitBranch
  by_cases hlt : d' < ℓ
  · rw [incrementFromExit_of_lt _ _ _ hlt]
    wram_exec [r_dp, r_lel, hlt, r_two]
    exact ⟨by dsimp only [ResRegs]; wram_simp, by wram_simp [r_fr]; exact le_rfl, by wram_simp [r_fr]; omega,
      fun a ha => by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => by wram_simp⟩
  · wram_exec [r_dp, r_lel, hlt]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁ = y := by subst hx₁; rfl
    subst e₁
    have hℓd : ℓ ≤ d' := by omega
    have hBt : BackSelW.time p m n d ℓ K ≤ BackSelW.time p m n d d' K :=
      BackSelW.time_mono le_rfl le_rfl le_rfl le_rfl hℓd le_rfl
    have hBa : BackSelW.alloc p m n d ℓ K ≤ BackSelW.alloc p m n d d' K :=
      BackSelW.alloc_mono le_rfl le_rfl le_rfl le_rfl hℓd le_rfl
    obtain ⟨z, hz, hres, hlo, hhi, hmem, hregs⟩ := selBranch_exec hw x₁ r_beta r_half r_fr r_pb r_d r_pa r_dp r_k
      r_qd r_chd r_lel r_rr r_one r_two r_zero hB hA hQ hT hℓd hAb hBb hδb hadjb hPb hUb hCb hPenb
      (hfit.of_le (by omega))
    refine WP.of_execWithin hz ?_
    exact ⟨by omega, hres, hlo, by omega, hmem, hregs⟩

/-! ### The certificate -/

set_option maxHeartbeats 1000000 in
/-- **The certificate** ([IQS17] Algorithm 2, lines 7–8): the list `(wongGens (R + 1)).map pre ++ kerList` of the last
member, in the registers. -/
theorem certBranch_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {d' K F Q Cu : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_qd : y.regs qd = Q) (r_ccur : y.regs ccur = Cu) (r_zero : y.regs zero = 0)
    (hQ : A0DataAt w y.mem Q A₀ F)
    (hL : FVecListAt w y.mem Cu (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1)) F)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1), ∀ j,
      ratBits (v j) ≤ K)
    (hfit : Fits w (F + PreKerW.alloc (m * d) (n * d) (m * d) K)) :
    ∃ z, ExecWithin w certBranch y z (PreKerW.time (m * d) (n * d) (m * d) K + 8) ∧
      ResRegs w z (IncrementResult.certificate (m := Fin m × Fin d) (d' := d')
        ((wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1)).map
          (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀)) (z.regs irFrontier) ∧
      F ≤ z.regs irFrontier ∧ z.regs irFrontier ≤ F + PreKerW.alloc (m * d) (n * d) (m * d) K ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ tag → q ≠ ptr → z.regs q = y.regs q := by
  have hmd₀ : Fintype.card (Fin m × Fin d) = m * d := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hlen : (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1)).length ≤ m * d := by
    rw [← hmd₀]; exact length_wongGens_le _ _ _ _
  have hcα : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcβ : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hta : PreKerW.alloc (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d))
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1)).length K ≤
      PreKerW.alloc (m * d) (n * d) (m * d) K := by
    rw [hcα, hcβ]; exact PreKerW.alloc_mono le_rfl le_rfl hlen le_rfl
  have htt : PreKerW.time (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d))
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1)).length K ≤
      PreKerW.time (m * d) (n * d) (m * d) K := by
    rw [hcα, hcβ]; exact PreKerW.time_mono le_rfl le_rfl hlen le_rfl
  unfold certBranch
  wram_exec [r_qd, r_ccur, r_beta, r_half, r_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (PreKerW.exec hw (x₁.comap (natBank (k := 160) (n := 384) (by norm_num))) (M := A₀)
    (L := wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (MaxMinorFinder.bareiss.rk A₀ + 1)) (K := K) (f := F)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [r_beta])
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [r_half])
    (by show x₁.regs kFrontier = F; subst hx₁; wram_simp [r_fr])
    (by show A0DataAt w x₁.mem (x₁.regs kPq) A₀ F; rw [em₁]; subst hx₁; wram_simp [r_qd]; exact hQ)
    (by show FVecListAt w x₁.mem (x₁.regs kPl) _ F; rw [em₁]; subst hx₁; wram_simp [r_ccur]; exact hL)
    hδb hadjb hLb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hU₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs kFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PU, hPU⟩ : ∃ v, y₁.regs kRes = v := ⟨_, rfl⟩
  have hU₁' : FVecListAt w y₁.mem PU ((wongGens MaxMinorFinder.bareiss A₀ (blowup B d)
      (MaxMinorFinder.bareiss.rk A₀ + 1)).map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀)
      F₁ := by rw [← hPU, ← hF₁]; exact hU₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + PreKerW.alloc (m * d) (n * d) (m * d) K := by have := hF₁ ▸ hhi₁; omega
  have k₁ : ∀ q : Fin 384, 160 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have kr : ∀ q : Fin 384, 203 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [k₁ q (by omega)]
    have m₁ : q ≠ kPq := RatVec.fin_ne_of_lt (show 160 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ kPl := RatVec.fin_ne_of_lt (show 160 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ kBeta := RatVec.fin_ne_of_lt (show 160 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ kHalf := RatVec.fin_ne_of_lt (show 160 ≤ q.val by omega) (by decide)
    have m₅ : q ≠ kFrontier := RatVec.fin_ne_of_lt (show 160 ≤ q.val by omega) (by decide)
    subst hx₁; wram_simp
  have u_zero : y₁.regs zero = 0 := by rw [kr zero (by decide), r_zero]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hF₁, hPU, u_zero]
  exact ⟨⟨by wram_simp, by wram_simp; exact hU₁'⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hm₁ a ha, fun q h₁ h₂ h₃ h₄ => by wram_simp; exact kr q h₁⟩

/-! ### The prologue -/

set_option maxHeartbeats 4000000 in
/-- **The prologue**: the data of `A₀` (`A0DataW`), its rank, and the exit search (`ExitSearchW`). -/
theorem prologue_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 384) {K F PB PA β : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs irBeta = radix w) (hhalf : x.regs irHalf = w / 2) (hf : x.regs irFrontier = F)
    (hpb : x.regs irPb = PB) (hd : x.regs irD = d) (hpa : x.regs irPa = PA)
    (hB : RatFamAt w x.mem PB B F) (hA : FMatAt w x.mem PA A₀ F) (hβ : ∀ i j, RatHeightLE β (A₀ i j))
    (hMb : ∀ i j, ratBits (A₀ i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K)
    (hWb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀ + 1, ∀ v ∈ wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ u ∈ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ K)
    (hSb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d)
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k), ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (F + (A0DataW.alloc (m * d) (n * d) β + ExitSearchW.alloc p m n d K))) :
    ∃ y, ExecWithin w prologue x y (A0DataW.time (m * d) (n * d) β + ExitSearchW.time p m n d K + 40) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧
      A0DataAt w y.mem (y.regs qd) A₀ (y.regs irFrontier) ∧ y.regs rr = MaxMinorFinder.bareiss.rk A₀ ∧
      y.regs fnd = (ExitSearchW.exitRes B A₀).isSome.toNat ∧
      (∀ ℓ, ExitSearchW.exitRes B A₀ = some ℓ → y.regs lel = ℓ) ∧
      ChainOf (FListP w) y.mem (y.regs chd) (ExitSearchW.wongChain B A₀ (ExitSearchW.exitLast B A₀))
        (y.regs irFrontier) ∧
      FVecListAt w y.mem (y.regs ccur) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (ExitSearchW.exitLast B A₀))
        (y.regs irFrontier) ∧
      F ≤ y.regs irFrontier ∧ y.regs irFrontier ≤ F + (A0DataW.alloc (m * d) (n * d) β + ExitSearchW.alloc p m n d K) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ q : Fin 384, 368 ≤ q.val → q ≠ irFrontier → y.regs q = x.regs q := by
  have hcα : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcβ : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold prologue
  wram_exec [hpa, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (A0DataW.exec hw (x₁.comap (natBank (k := 166) (n := 384) (by norm_num))) (M := A₀) (b := β) (f := F)
    (by show x₁.regs aBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs aHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs aFrontier = F; subst hx₁; wram_simp [hf])
    (by show FMatAt w x₁.mem (x₁.regs aPm) A₀ F; rw [em₁]; subst hx₁; wram_simp [hpa]; exact hA)
    hβ (by rw [hcα, hcβ]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hQ₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs aFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQv⟩ : ∃ v, y₁.regs aRes = v := ⟨_, rfl⟩
  have hQ₁' : A0DataAt w y₁.mem Q A₀ F₁ := by rw [← hQv, ← hF₁]; exact hQ₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + A0DataW.alloc (m * d) (n * d) β := by rw [← hF₁, ← hcα, ← hcβ]; exact hhi₁
  have k₁ : ∀ q : Fin 384, 166 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have kr₁ : ∀ q : Fin 384, 203 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => k₁ q (by omega)
  have u_one : y₁.regs one = 1 := by rw [kr₁ one (by decide)]; subst hx₁; wram_simp
  have u_two : y₁.regs two = 2 := by rw [kr₁ two (by decide)]; subst hx₁; wram_simp
  have u_zero : y₁.regs zero = 0 := by rw [kr₁ zero (by decide)]; subst hx₁; wram_simp
  have u_role : ∀ q : Fin 384, 368 ≤ q.val → q ≠ irFrontier → y₁.regs q = x.regs q := fun q hq n₁ => by
    rw [kr₁ q (by omega)]
    have m₁ : q ≠ one := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ two := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ zero := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ aPm := RatVec.fin_ne_of_lt (show 166 ≤ q.val by omega) (by decide)
    have m₅ : q ≠ aBeta := RatVec.fin_ne_of_lt (show 166 ≤ q.val by omega) (by decide)
    have m₆ : q ≠ aHalf := RatVec.fin_ne_of_lt (show 166 ≤ q.val by omega) (by decide)
    have m₇ : q ≠ aFrontier := RatVec.fin_ne_of_lt (show 166 ≤ q.val by omega) (by decide)
    subst hx₁; wram_simp
  have u_beta : y₁.regs irBeta = radix w := by rw [u_role irBeta (by decide) (by decide), hbeta]
  have u_half : y₁.regs irHalf = w / 2 := by rw [u_role irHalf (by decide) (by decide), hhalf]
  have u_pb : y₁.regs irPb = PB := by rw [u_role irPb (by decide) (by decide), hpb]
  have u_d : y₁.regs irD = d := by rw [u_role irD (by decide) (by decide), hd]
  have u_pa : y₁.regs irPa = PA := by rw [u_role irPa (by decide) (by decide), hpa]
  have hm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  obtain ⟨hQf, hst, hδ, hadj, hker⟩ := hQ₁'
  have hrk : y₁.mem (y₁.mem Q + 2) = MaxMinorFinder.bareiss.rk A₀ := hst.2.2.2.1
  have hstf : y₁.mem Q + 6 ≤ F₁ := hst.1
  have hf₃ : Fits w (y₁.mem Q + 2) := hfit.of_le (by omega)
  have hB₁ : RatFamAt w y₁.mem PB B F₁ := (hB.mono_mem hm₁).mono hlo₁'
  have hA₁ : FMatAt w y₁.mem PA A₀ F₁ := (hA.mono_mem hm₁).mono hlo₁'
  -- the exit search
  wram_exec [hQv, hF₁, u_two, hrk, u_pb, u_d, u_pa, u_beta, u_half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ExitSearchW.exec hw (x₂.comap (natBank (k := 203) (n := 384) (by norm_num))) (K := K) (f := F₁)
    (B := B) (A₀ := A₀)
    (by show x₂.regs eBeta = radix w; subst hx₂; wram_simp [u_beta])
    (by show x₂.regs eHalf = w / 2; subst hx₂; wram_simp [u_half])
    (by show x₂.regs eFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs eDd = d; subst hx₂; wram_simp [u_d])
    (by show RatFamAt w x₂.mem (x₂.regs ePb) B F₁; rw [em₂]; subst hx₂; wram_simp [u_pb]; exact hB₁)
    (by show FMatAt w x₂.mem (x₂.regs ePa) A₀ F₁; rw [em₂]; subst hx₂; wram_simp [u_pa]; exact hA₁)
    (by show A0DataAt w x₂.mem (x₂.regs ePq) A₀ F₁; rw [em₂]; subst hx₂; wram_simp [hQv]
        exact ⟨hQf, hst, hδ, hadj, hker⟩)
    hMb hδb hadjb hBb hWb hUb hSb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfnd₂, hell₂, hch₂, hcur₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs eFrontier = F' := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + ExitSearchW.alloc p m n d K := hF₂ ▸ hhi₂
  have k₂ : ∀ q : Fin 384, 203 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have kr₂ : ∀ q : Fin 384, 203 ≤ q.val → q ≠ t → q ≠ rr → q ≠ qd → q ≠ irFrontier → y₂.regs q = y₁.regs q :=
      fun q hq n₁ n₂ n₃ n₄ => by
    rw [k₂ q hq]
    have m₁ : q ≠ ePb := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ eDd := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ ePa := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ ePq := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    have m₅ : q ≠ eBeta := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    have m₆ : q ≠ eHalf := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    have m₇ : q ≠ eFrontier := RatVec.fin_ne_of_lt (show 203 ≤ q.val by omega) (by decide)
    subst hx₂; wram_simp
  have v_qd : y₂.regs qd = Q := by rw [k₂ qd (by decide)]; subst hx₂; wram_simp [hQv]
  have v_rr : y₂.regs rr = MaxMinorFinder.bareiss.rk A₀ := by rw [k₂ rr (by decide)]; subst hx₂; wram_simp [hQv, hrk]
  have v_one : y₂.regs one = 1 := by rw [kr₂ one (by decide) (by decide) (by decide) (by decide) (by decide), u_one]
  have v_two : y₂.regs two = 2 := by rw [kr₂ two (by decide) (by decide) (by decide) (by decide) (by decide), u_two]
  have v_zero : y₂.regs zero = 0 := by
    rw [kr₂ zero (by decide) (by decide) (by decide) (by decide) (by decide), u_zero]
  have hQ₂ : A0DataAt w y₂.mem Q A₀ F₂ :=
    (A0DataAt.mono_mem ⟨hQf, hst, hδ, hadj, hker⟩ hm₂).mono hlo₂'
  obtain ⟨Hc, hHc⟩ : ∃ v, y₂.regs eHd = v := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ v, y₂.regs eCur = v := ⟨_, rfl⟩
  have hch₂' : ChainOf (FListP w) y₂.mem Hc (ExitSearchW.wongChain B A₀ (ExitSearchW.exitLast B A₀)) F₂ := by
    rw [← hHc, ← hF₂]; exact hch₂
  have hcur₂' : FVecListAt w y₂.mem Cc (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (ExitSearchW.exitLast B A₀))
      F₂ := by rw [← hCc, ← hF₂]; exact hcur₂
  have hfnd₂' : y₂.regs eFound = (ExitSearchW.exitRes B A₀).isSome.toNat := hfnd₂
  have hell₂' : ∀ ℓ, ExitSearchW.exitRes B A₀ = some ℓ → y₂.regs eEll = ℓ := hell₂
  wram_exec [hF₂, hHc, hCc]
  refine ⟨by rw [hcα, hcβ]; omega, by wram_simp [v_one], by wram_simp [v_two], by wram_simp [v_zero],
    by wram_simp [v_qd]; exact hQ₂, by wram_simp [v_rr], by wram_simp [hfnd₂'],
    fun ℓ hℓ => by wram_simp; exact hell₂' ℓ hℓ, by wram_simp; exact hch₂', by wram_simp; exact hcur₂',
    by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha],
    fun q h₁ h₂ => ?_⟩
  have m₁ : q ≠ fnd := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  have m₂ : q ≠ lel := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  have m₃ : q ≠ chd := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  have m₄ : q ≠ ccur := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  have m₅ : q ≠ t := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  have m₆ : q ≠ rr := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  have m₇ : q ≠ qd := RatVec.fin_ne_of_lt (show 368 ≤ q.val by omega) (by decide)
  wram_simp
  rw [kr₂ q (by omega) m₅ m₆ m₇ h₂, u_role q h₁ h₂]

/-! ### The program -/

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 8000000 in
/-- **The rank increment on the word RAM** ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25), in the form
of the contract `IncRankSpec.exec`: for `w ≥ 2`, a family `B` of `p` rational `m × n` matrices at `irPb` (`RatFamAt`) and
a matrix `A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ` at `irPa` (`FMatAt`) below the frontier `F`, `d`, `d'`, `k` in
`irD`, `irDp`, `irK`, every number of the trace of at most `β` bits (`IncRankTraceLE`), the radix in `irBeta`, `w / 2` in
`irHalf`, and the largest address `F + time p m n d d' k β` fitting a word, the program writes the record `IncResAt` of
`incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' {0, …, k − 1}` and leaves its address in `irRes`, within
`time p m n d d' k β` instructions; all new cells lie in `[F, F + time p m n d d' k β)`. Memory below `F` and the role
registers other than the frontier and the result are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 384) {d' k β F PB PA : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs irBeta = radix w) (hhalf : x.regs irHalf = w / 2) (hf : x.regs irFrontier = F)
    (hpb : x.regs irPb = PB) (hd : x.regs irD = d) (hpa : x.regs irPa = PA) (hdp : x.regs irDp = d')
    (hk : x.regs irK = k) (hB : RatFamAt w x.mem PB B F) (hA : FMatAt w x.mem PA A₀ F)
    (htr : IncRankTraceLE B A₀ d' k β) (hfit : Fits w (F + time p m n d d' k β)) :
    ∃ y, ExecWithin w program x y (time p m n d d' k β) ∧
      IncResAt w y.mem (y.regs irRes)
        (incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' ((List.range k).map (Nat.cast : ℕ → ℚ)))
        (y.regs irFrontier) ∧
      F ≤ y.regs irFrontier ∧ y.regs irFrontier ≤ F + time p m n d d' k β ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs irBeta = radix w ∧ y.regs irHalf = w / 2 ∧
      y.regs irPb = PB ∧ y.regs irD = d ∧ y.regs irPa = PA ∧ y.regs irDp = d' ∧ y.regs irK = k := by
  -- the bits of the trace
  obtain ⟨tB, tA, tP, tU, tS, tδ, -, tC, tPen, -, -, -, -⟩ := htr
  have hβK : β ≤ kb m n d β := le_kb m n d β
  have hmulK : AdjW.mulBits (m * d) (n * d) β ≤ kb m n d β := by unfold kb A0DataW.kerBits; omega
  have hcα : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcβ : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hβ : ∀ i j, RatHeightLE β (A₀ i j) := fun i j => ratHeightLE_of_ratBits_le (tA i j)
  have hAb : ∀ i j, ratBits (A₀ i j) ≤ kb m n d β := fun i j => (tA i j).trans hβK
  have hBb : ∀ g a b, ratBits (B g a b) ≤ kb m n d β := fun g a b => (tB g a b).trans hβK
  have hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ kb m n d β := tδ.trans hβK
  have hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ kb m n d β := fun a c => by
    have h : ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
        (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤
        AdjW.mulBits (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) β :=
      AdjW.ratBits_adjugate_bareissMinor_le A₀ hβ a c
    rw [hcα, hcβ] at h
    exact h.trans hmulK
  have hWb : ∀ k' ≤ MaxMinorFinder.bareiss.rk A₀ + 1, ∀ v ∈ wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k',
      ∀ j, ratBits (v j) ≤ kb m n d β :=
    fun k' hk' v hv j => ((tP k' [] (by simpa using hk') v hv).1 j).trans hβK
  have hUb : ∀ k' ≤ MaxMinorFinder.bareiss.rk A₀, ∀ u ∈ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k').map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ kb m n d β :=
    fun k' hk' u hu j => ((tU k' [] (by simp only [List.length_nil]; omega) u hu).1 j).trans hβK
  have hSb : ∀ k' ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d)
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k'), ∀ j, ratBits (v j) ≤ kb m n d β :=
    fun k' hk' v hv j => (tS k' hk' v hv j).trans hβK
  have hCb : ∀ (cs : List (Fin p × Fin d × Fin d)) i j, ratBits (pathPencil (blowup B d) cs d' i j) ≤ kb m n d β :=
    fun cs i j => (tC cs i j).trans hβK
  have hPenb : ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℕ), c < k → ∀ i j,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • pathPencil (blowup B d) cs d') i j) ≤
        kb m n d β :=
    fun cs c hc i j => (tPen cs (c : ℚ) (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩) i j).trans hβK
  have hRmd : MaxMinorFinder.bareiss.rk A₀ ≤ m * d := ExitSearchW.bareiss_rk_le A₀
  -- the costs
  have hal : time p m n d d' k β = instr p m n d d' k β + allocB p m n d d' k β := rfl
  rw [hal] at hfit ⊢
  have hI : instr p m n d d' k β = A0DataW.time (m * d) (n * d) β + ExitSearchW.time p m n d (kb m n d β) +
      PreKerW.time (m * d) (n * d) (m * d) (kb m n d β) + BackSelW.time p m n d d' (kb m n d β) +
      pathTime m n d d' k (kb m n d β) + 100 := rfl
  have hA' : allocB p m n d d' k β = A0DataW.alloc (m * d) (n * d) β + ExitSearchW.alloc p m n d (kb m n d β) +
      PreKerW.alloc (m * d) (n * d) (m * d) (kb m n d β) + BackSelW.alloc p m n d d' (kb m n d β) +
      pathAlloc m n d d' k (kb m n d β) + 2 := rfl
  rw [hI, hA'] at hfit ⊢
  -- the prologue
  obtain ⟨y₁, h₁, u_one, u_two, u_zero, hQ₁, u_rr, u_fnd, u_lel, hch₁, hcur₁, hlo₁, hhi₁, hmem₁, u_role⟩ :=
    prologue_exec hw x (K := kb m n d β) (β := β) (B := B) (A₀ := A₀) hbeta hhalf hf hpb hd hpa hB hA hβ hAb hδb
      hadjb hBb hWb hUb hSb (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs irFrontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hQ₁ hch₁ hcur₁ hlo₁ hhi₁
  have v_beta : y₁.regs irBeta = radix w := by rw [u_role irBeta (by decide) (by decide), hbeta]
  have v_half : y₁.regs irHalf = w / 2 := by rw [u_role irHalf (by decide) (by decide), hhalf]
  have v_pb : y₁.regs irPb = PB := by rw [u_role irPb (by decide) (by decide), hpb]
  have v_d : y₁.regs irD = d := by rw [u_role irD (by decide) (by decide), hd]
  have v_pa : y₁.regs irPa = PA := by rw [u_role irPa (by decide) (by decide), hpa]
  have v_dp : y₁.regs irDp = d' := by rw [u_role irDp (by decide) (by decide), hdp]
  have v_k : y₁.regs irK = k := by rw [u_role irK (by decide) (by decide), hk]
  have hB₁ : RatFamAt w y₁.mem PB B F₁ := (hB.mono_mem hmem₁).mono hlo₁
  have hA₁ : FMatAt w y₁.mem PA A₀ F₁ := (hA.mono_mem hmem₁).mono hlo₁
  obtain ⟨Q, hQv⟩ : ∃ v, y₁.regs qd = v := ⟨_, rfl⟩
  rw [hQv] at hQ₁
  have hres_def : ExitSearchW.exitRes B A₀ =
      searchNat (wongExitTest MaxMinorFinder.bareiss A₀ (blowup B d)) 0 (MaxMinorFinder.bareiss.rk A₀ + 1) := rfl
  unfold program
  wram_exec []
  refine WP.of_execWithin h₁ ?_
  cases hres : ExitSearchW.exitRes B A₀ with
  | none =>
    -- the certificate
    have hlast : ExitSearchW.exitLast B A₀ = MaxMinorFinder.bareiss.rk A₀ + 1 := by
      rw [ExitSearchW.exitLast, hres, Option.getD_none]
    rw [hlast] at hcur₁
    have hfnd0 : y₁.regs fnd = 0 := by rw [u_fnd, hres]; rfl
    obtain ⟨Cu, hCu⟩ : ∃ v, y₁.regs ccur = v := ⟨_, rfl⟩
    rw [hCu] at hcur₁
    wram_exec [hfnd0, u_zero]
    refine WP.name fun x₂ hx₂ => ?_
    have e₂ : x₂ = y₁ := by subst hx₂; rfl
    subst e₂
    obtain ⟨y₂, h₂, hres₂, hlo₂, hhi₂, hmem₂, hregs₂⟩ := certBranch_exec hw x₂ (d' := d') (K := kb m n d β)
      (F := F₁) (Q := Q) (Cu := Cu) (B := B) (A₀ := A₀) v_beta v_half hF₁ hQv hCu u_zero hQ₁ hcur₁ hδb hadjb
      (hWb _ le_rfl) (hfit.of_le (by omega))
    refine WP.of_execWithin h₂ ?_
    rw [← incrementRank_of_none MaxMinorFinder.bareiss A₀ (blowup B d) (d' := d')
      (S := (List.range k).map (Nat.cast : ℕ → ℚ)) (by rw [← hres_def, hres])] at hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs irFrontier = F' := ⟨_, rfl⟩
    rw [hF₂] at hres₂ hlo₂ hhi₂
    have w_one : y₂.regs one = 1 := by rw [hregs₂ one (by decide) (by decide) (by decide) (by decide), u_one]
    obtain ⟨y₃, h₃, hrec₃, hfr₃, hmem₃, hregs₃⟩ := epilogue_exec y₂ hF₂ w_one hres₂ (hfit.of_le (by omega))
    refine WP.of_execWithin h₃ ?_
    have hrole : ∀ q : Fin 384, 368 ≤ q.val → q ≠ irFrontier → q ≠ irRes → y₃.regs q = x.regs q :=
      fun q h₁ h₂ h₃ => by
        rw [hregs₃ q (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide)) h₂ h₃,
          hregs₂ q (by omega) h₂ (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide)),
          u_role q h₁ h₂]
    refine ⟨by omega, hrec₃, by omega, by omega, fun a ha => by rw [hmem₃ a (by omega), hmem₂ a (by omega),
      hmem₁ a ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrole irBeta (by decide) (by decide) (by decide), hbeta]
    · rw [hrole irHalf (by decide) (by decide) (by decide), hhalf]
    · rw [hrole irPb (by decide) (by decide) (by decide), hpb]
    · rw [hrole irD (by decide) (by decide) (by decide), hd]
    · rw [hrole irPa (by decide) (by decide) (by decide), hpa]
    · rw [hrole irDp (by decide) (by decide) (by decide), hdp]
    · rw [hrole irK (by decide) (by decide) (by decide), hk]
  | some ℓ =>
    -- the exit index `ℓ`
    have hlast : ExitSearchW.exitLast B A₀ = ℓ := by rw [ExitSearchW.exitLast, hres, Option.getD_some]
    rw [hlast] at hch₁
    have hℓR : ℓ ≤ MaxMinorFinder.bareiss.rk A₀ + 1 := by
      have := (searchNat_eq_some (by rw [← hres_def, hres] : searchNat (wongExitTest MaxMinorFinder.bareiss A₀
        (blowup B d)) 0 (MaxMinorFinder.bareiss.rk A₀ + 1) = some ℓ)).2.1
      omega
    have hfnd1 : y₁.regs fnd = 1 := by rw [u_fnd, hres]; rfl
    have hlel : y₁.regs lel = ℓ := u_lel ℓ hres
    obtain ⟨H, hH⟩ : ∃ v, y₁.regs chd = v := ⟨_, rfl⟩
    rw [hH] at hch₁
    have hne : (1 : ℕ) ≠ 0 := by decide
    wram_exec [hfnd1, u_zero, hne]
    refine WP.name fun x₂ hx₂ => ?_
    have e₂ : x₂ = y₁ := by subst hx₂; rfl
    subst e₂
    obtain ⟨y₂, h₂, hres₂, hlo₂, hhi₂, hmem₂, hregs₂⟩ := exitBranch_exec hw x₂ (k := k) (K := kb m n d β) (F := F₁)
      (PB := PB) (PA := PA) (Q := Q) (H := H) (ℓ := ℓ) (B := B) (A₀ := A₀) v_beta v_half hF₁ v_pb v_d v_pa v_dp v_k
      hQv hH hlel u_rr u_one u_two u_zero hB₁ hA₁ hQ₁ hch₁ hAb hBb hδb hadjb
      (fun i' cs' h v hv j => ((tP i' cs' (by omega) v hv).1 j).trans hβK)
      (fun i' cs' h v hv j => ((tU i' cs' (by omega) v hv).1 j).trans hβK) hCb hPenb (hfit.of_le (by omega))
    refine WP.of_execWithin h₂ ?_
    rw [← incrementRank_of_some MaxMinorFinder.bareiss A₀ (blowup B d) (d' := d')
      (S := (List.range k).map (Nat.cast : ℕ → ℚ)) (by rw [← hres_def, hres])] at hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs irFrontier = F' := ⟨_, rfl⟩
    rw [hF₂] at hres₂ hlo₂ hhi₂
    have w_one : y₂.regs one = 1 := by
      rw [hregs₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), u_one]
    obtain ⟨y₃, h₃, hrec₃, hfr₃, hmem₃, hregs₃⟩ := epilogue_exec y₂ hF₂ w_one hres₂ (hfit.of_le (by omega))
    refine WP.of_execWithin h₃ ?_
    have hrole : ∀ q : Fin 384, 368 ≤ q.val → q ≠ irFrontier → q ≠ irRes → y₃.regs q = x.regs q :=
      fun q h₁ h₂ h₃ => by
        rw [hregs₃ q (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide)) h₂ h₃,
          hregs₂ q (by omega) h₂ (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide))
            (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide))
            (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide))
            (RatVec.fin_ne_of_lt h₁ (by decide)) (RatVec.fin_ne_of_lt h₁ (by decide)),
          u_role q h₁ h₂]
    refine ⟨by omega, hrec₃, by omega, by omega, fun a ha => by rw [hmem₃ a (by omega), hmem₂ a (by omega),
      hmem₁ a ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrole irBeta (by decide) (by decide) (by decide), hbeta]
    · rw [hrole irHalf (by decide) (by decide) (by decide), hhalf]
    · rw [hrole irPb (by decide) (by decide) (by decide), hpb]
    · rw [hrole irD (by decide) (by decide) (by decide), hd]
    · rw [hrole irPa (by decide) (by decide) (by decide), hpa]
    · rw [hrole irDp (by decide) (by decide) (by decide), hdp]
    · rw [hrole irK (by decide) (by decide) (by decide), hk]

end IncRankW

end ShortestVectorLIP.WordRAM.IqsW
