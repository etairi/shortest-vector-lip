import ShortestVectorLIP.WordRAM.KL90.Lemma93W

/-!
# [KL90] stage W3 on the word RAM: Lemma 9.3′ (the program and the code)

The assembly of the parts of `Lemma93W.lean`: `Lemma93W.exec` (the program computes `lemma93 O S`
exactly) and the code `lemma93CodeOf C : Lemma93Code O` of SOL-NORM, whose bound is the monotone
envelope `lemma93Bound` of `time + alloc`. No result of the paper is proved here.

## Main results

* `Lemma93W.exec`;
* `lemma93CodeOf C : Lemma93Code O`, `lemma93CodeOf_code` (rfl), `lemma93CodeOf_time` (rfl).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

namespace Lemma93W

variable {O : MembershipOracle} (C : MembershipCode O)

/-! ### The program -/

set_option maxHeartbeats 16000000 in
/-- **Lemma 9.3′ on the word RAM.** With `S` (`PermListAt`, degree `n` in `nn`) at `pS` below the
frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + alloc C n |S|` fitting a word, the
program sets `flag` to `0` if `lemma93 O S = none`, and to `1` with `N` (`PermListAt`) at `res` if
`lemma93 O S = some N`, within `time C n |S|` instructions. Memory below `f` and the registers
`pS`, `nn`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc C n S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n S.length) ∧
      (match KL90.lemma93 O S with
        | none => y.regs flag = 0
        | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = x.regs q := by
  -- the pieces of the bounds
  obtain ⟨AP, hAP⟩ : ∃ v, PrimActW.alloc finActCode finEqCode n S.length 0 n n n = v := ⟨_, rfl⟩
  obtain ⟨AK, hAK⟩ : ∃ v, KernelGensW.alloc C n n S.length = v := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ v, (n + n) * (n + n) = v := ⟨_, rfl⟩
  obtain ⟨AO, hAO⟩ : ∃ v, OrderW.alloc C n S.length = v := ⟨_, rfl⟩
  obtain ⟨AB, hAB⟩ : ∃ v, BruteW.alloc C n S.length = v := ⟨_, rfl⟩
  obtain ⟨AG, hAG⟩ : ∃ v, bigAlloc C n S.length = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, 4 * (n * n) * (n * n) = v := ⟨_, rfl⟩
  have hal : alloc C n S.length = 1 + n * S.length + AP + AK + k₀ * n +
      citedPolyBound C.c (n + k₀) + AO + AB + AG + Q := by
    unfold alloc; rw [hAP, hAK, hk₀, hAO, hAB, hAG, hQ]
  obtain ⟨TM, hTM⟩ : ∃ v, MovedPtW.time n S.length = v := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ v, PrimActW.time finActCode finEqCode n S.length 0 n n n = v := ⟨_, rfl⟩
  obtain ⟨TK, hTK⟩ : ∃ v, KernelGensW.time C n n S.length = v := ⟨_, rfl⟩
  obtain ⟨TT, hTT⟩ : ∃ v, TrivBW.time n k₀ = v := ⟨_, rfl⟩
  obtain ⟨TS, hTS⟩ : ∃ v, SubBW.time C n S.length k₀ = v := ⟨_, rfl⟩
  obtain ⟨TO, hTO⟩ : ∃ v, OrderW.time C n S.length = v := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ v, BruteW.time C n S.length = v := ⟨_, rfl⟩
  obtain ⟨TG, hTG⟩ : ∃ v, bigTime C n S.length = v := ⟨_, rfl⟩
  have htm : time C n S.length = TM + TP + TK + TT + TS + TO + TB + TG + 200 := by
    unfold time; rw [hTM, hTP, hTK, hk₀, hTT, hTS, hTO, hTB, hTG]
  rw [hal] at hfit ⊢
  rw [htm]
  have f2 := PrimActW.fits_two hw
  have f0 : Fits w 0 := f2.of_le (by omega)
  have f1 : Fits w 1 := f2.of_le (by omega)
  have hSf := hS.1
  unfold program
  wram_exec
  -- the first moved point
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hres₂, hmem₂, -, -, hframe₂⟩ :=
    MovedPtW.exec_rename (w := w) (bnk C (hT C)) (bnk_injective C (hT C)) y₁ (n := n) (f := f)
      (T := S)
      (by show PermListAt w y₁.mem (y₁.regs b0) S f
          have e : y₁.regs b0 = x.regs pS := by subst hy₁; wram_simp
          rw [e, em₁]; exact hS)
      (by show y₁.regs b1 = n; subst hy₁; wram_simp [hnn])
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  rw [hTM] at hy₂
  have s₁ : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ zero → q ≠ one → q ≠ flag → q ≠ res →
      y₂.regs q = x.regs q := by
    intro q hq e1 e2 e3 e4
    rw [hframe₂ q fun j => bnk_ne C (hT C) j q hq]
    have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    subst hy₁; wram_simp
  have v₂ : y₂.regs zero = 0 ∧ y₂.regs one = 1 ∧ y₂.regs flag = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hframe₂ _ fun j => bnk_ne C (hT C) j _ (by simp)] <;> subst hy₁ <;>
      wram_simp
  obtain ⟨y₂z, y₂o, y₂f⟩ := v₂
  have hres₂' : y₂.regs b2 = movedVal S := hres₂
  have m₂ : ∀ a, y₂.mem a = x.mem a := fun a => by rw [hmem₂, em₁]
  have hkeepF : ∀ (y : Data (32 + KB C)),
      (∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = y₂.regs q) →
      ∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = x.regs q := fun y hy q hq => by
    rw [hy q hq, s₁ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 7; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 8; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 5; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 6; omega))]
  have y₂n : y₂.regs nn = n := by
    rw [s₁ nn (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  have y₂S : y₂.regs pS = x.regs pS := s₁ pS (by simp) (by simp) (by simp) (by simp) (by simp)
  have y₂b : y₂.regs beta = radix w := by
    rw [s₁ beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have y₂h : y₂.regs half = w / 2 := by
    rw [s₁ half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have y₂fr : y₂.regs frontier = f := by
    rw [s₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp), hf]
  obtain ⟨hmn, hms⟩ := movedVal_eq_iff S
  rcases hmv : KL90.movedPt S with _ | X
  · -- no moved point
    have hv : movedVal S = n := hmn.1 hmv
    have hL : KL90.lemma93 O S = none := by unfold KL90.lemma93; rw [hmv]
    wram_exec [hres₂', hv, y₂n]
    rw [hL]
    refine ⟨by wram_simp [y₂f], by wram_simp [y₂fr]; omega, by wram_simp [y₂fr]; omega,
      fun a ha => by wram_simp; exact m₂ a, hkeepF _ fun q hq => ?_⟩
    have n1 : q ≠ xv := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have n2 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    wram_simp
  have hv : movedVal S = X := hms X hmv
  have hXn : (X : ℕ) ≠ n := by have := X.2; omega
  have hL : KL90.lemma93 O S = KL90.lemma93At O S X := by unfold KL90.lemma93; rw [hmv]
  wram_exec [hres₂', hv, y₂n, hXn]
  -- the orbit of `X` and the action on the blocks
  refine WP.name fun y₃ hy₃ => ?_
  have g₃ : ∀ q : Fin (32 + KB C), q ≠ xv → y₃.regs q = y₂.regs q := fun q hq => by
    subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hpos₄, hneg₄, hlo₄, hhi₄, hm₄, hk₄⟩ :=
    orbCode_exec C hw y₃ (S := S) (X := X) (by rw [g₃ frontier (by simp), y₂fr])
      (by rw [g₃ nn (by simp), y₂n]) (by rw [g₃ beta (by simp), y₂b])
      (by rw [g₃ half (by simp), y₂h]) (by subst hy₃; wram_simp [hres₂', hv])
      (by rw [g₃ one (by simp), y₂o])
      (by rw [g₃ pS (by simp), y₂S, em₃]; exact hS.mono_mem fun a _ => m₂ a)
      (by rw [hAP]; exact hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  rw [hTP] at hy₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄, hAP] at hhi₄
  rw [hF₄] at hlo₄
  have g₄ : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ px → q ≠ t → q ≠ pT2 → q ≠ mbv →
      q ≠ frontier → q ≠ xv → y₄.regs q = y₂.regs q := fun q hq e1 e2 e3 e4 e5 e6 => by
    rw [hk₄ q hq e1 e2 e3 e4 e5, g₃ q e6]
  have y₄z : y₄.regs zero = 0 := by rw [g₄ zero (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp), y₂z]
  have y₄f : y₄.regs flag = 0 := by rw [g₄ flag (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp), y₂f]
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hm₄ a ha, em₃, m₂ a]
  have hk4 : ∀ q : Fin (32 + KB C), q.val < 4 → y₄.regs q = y₂.regs q := fun q hq =>
    g₄ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 16; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 11; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 12; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 4; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 9; omega))
  by_cases ho : 2 ≤ (KL90.orbitPts KL90.eqRel S [X] n).length
  swap
  · have ht : y₄.regs t = 0 := hneg₄ (by omega)
    have hL' : KL90.lemma93 O S = none := by rw [hL]; unfold KL90.lemma93At; exact dite_eq_right ho
    wram_exec [ht, y₄z]
    rw [hL']
    refine ⟨by wram_simp [y₄f], by wram_simp [hF₄]; omega, by wram_simp [hF₄]; omega,
      fun a ha => by wram_simp; exact m₄ a ha, hkeepF _ fun q hq => ?_⟩
    have n2 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    wram_simp; exact hk4 q hq
  obtain ⟨ht, hmb, hT2⟩ := hpos₄ ho
  rw [hF₄] at hT2
  have hlb : (KL90.primPts KL90.eqRel S X n (by omega)).length ≤ n := by
    rw [PrimActW.primPts_eq_firstReps]
    exact (length_firstReps_le _ _).trans (by
      rw [List.length_finRange]; exact KL90.length_orbitPts_eqRel_le S X)
  have hlT2 : (S.map (KL90.primAct KL90.eqRel S X n (by omega))).length = S.length := by
    rw [List.length_map]
  have hKl := KL90.length_kernelGens_le O S (S.map (KL90.primAct KL90.eqRel S X n (by omega)))
  have hKl' : (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n (by omega)))).length ≤
      k₀ := by
    rw [← hk₀]; exact hKl.trans (Nat.mul_le_mul (by omega) (by omega))
  have hKA := Lemma92W.kernelGens_alloc_mono_ms C (n := n) hlb (le_refl S.length)
  have hKT := Lemma92W.kernelGens_time_mono_ms C (n := n) hlb (le_refl S.length)
  rw [hAK] at hKA; rw [hTK] at hKT
  have hTTm := SolW.trivB_time_mono n hKl'
  rw [hTT] at hTTm
  wram_exec [ht, y₄z]
  -- the kernel `K`
  obtain ⟨y₅, hy₅, hK₅, htf₅, hlo₅, hhi₅, hm₅, hk₅⟩ :=
    kerCode_exec C hw y₄ (S := S) (T := S.map (KL90.primAct KL90.eqRel S X n (by omega))) hF₄
      (by rw [g₄ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₂n])
      hmb (by rw [g₄ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        y₂b])
      (by rw [g₄ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₂h])
      (by rw [g₄ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₂S]
          exact (hS.mono_mem m₄).mono (by omega))
      hT2
      (by rw [hlT2, min_self]
          have := Nat.mul_le_mul_right n hKl'
          exact hfit.of_le (by omega))
  have hminK : KernelGensW.time C n (KL90.primPts KL90.eqRel S X n (by omega)).length
      (min S.length (S.map (KL90.primAct KL90.eqRel S X n (by omega))).length) =
      KernelGensW.time C n (KL90.primPts KL90.eqRel S X n (by omega)).length S.length := by
    rw [hlT2, min_self]
  refine WP.of_execWithin hy₅ ?_
  rw [hlT2, min_self] at hy₅ hhi₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  rw [hF₅] at hK₅ hlo₅ hhi₅
  have g₅ : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ pK → q ≠ frontier → q ≠ tf →
      y₅.regs q = y₄.regs q := hk₅
  have m₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [hm₅ a (by omega), m₄ a ha]
  have hk5 : ∀ q : Fin (32 + KB C), q.val < 4 → y₅.regs q = y₂.regs q := fun q hq => by
    rw [g₅ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 13; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 4; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 14; omega)),
      hk4 q hq]
  have y₅z : y₅.regs zero = 0 := by rw [g₅ zero (by simp) (by simp) (by simp) (by simp), y₄z]
  have y₅o : y₅.regs one = 1 := by
    rw [g₅ one (by simp) (by simp) (by simp) (by simp), g₄ one (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), y₂o]
  have y₅f : y₅.regs flag = 0 := by rw [g₅ flag (by simp) (by simp) (by simp) (by simp), y₄f]
  have y₅n : y₅.regs nn = n := by rw [hk5 nn (by simp), y₂n]
  have y₅b : y₅.regs beta = radix w := by rw [hk5 beta (by simp), y₂b]
  have y₅h : y₅.regs half = w / 2 := by rw [hk5 half (by simp), y₂h]
  have hS₅ : PermListAt w y₅.mem (y₅.regs pS) S F₅ := by
    rw [hk5 pS (by simp), y₂S]; exact (hS.mono_mem m₅).mono (by omega)
  have hAt : KL90.lemma93 O S = if KL90.trivB (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel
      S X n (by omega)))) then
      (if PermGroup.order O S ≤ n * n then KL90.bruteNormal O S
      else (KL90.lemma92 O (S.map (KL90.primAct KL90.eqRel S X n (by omega)))).map
        (KL90.preimageGens O S (S.map (KL90.primAct KL90.eqRel S X n (by omega)))))
      else if KL90.subB O S (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n
        (by omega)))) then none
      else some (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n (by omega)))) := by
    rw [hL]; unfold KL90.lemma93At; exact dite_eq_left ho
  by_cases htr : KL90.trivB (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n
      (by omega)))) = true
  · -- `K` is trivial: the order test
    have htf : y₅.regs tf = 1 := by rw [htf₅, ite_eq_left_iff.2 (fun h => absurd htr h)]
    rw [ite_eq_left_iff.2 (fun h => absurd htr h)] at hAt
    wram_exec [htf, y₅z]
    obtain ⟨y₆, hy₆, hsm₆, hlo₆, hhi₆, hm₆, hk₆⟩ :=
      ordCode_exec C hw y₅ (S := S) hF₅ y₅n y₅b y₅h y₅z y₅o hS₅
        (by rw [hAO]; exact hfit.of_le (by omega)) (by rw [hQ]; exact hfit.of_le (by omega))
    refine WP.of_execWithin hy₆ ?_
    rw [hAO] at hhi₆
    obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs frontier = v := ⟨_, rfl⟩
    rw [hF₆] at hlo₆ hhi₆
    have g₆ : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ ov → q ≠ frontier → q ≠ nsq → q ≠ t →
        q ≠ sm → y₆.regs q = y₅.regs q := hk₆
    have m₆ : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by rw [hm₆ a (by omega), m₅ a ha]
    have hk6 : ∀ q : Fin (32 + KB C), q.val < 4 → y₆.regs q = y₂.regs q := fun q hq => by
      rw [g₆ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 17; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 4; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 18; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 16; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 21; omega)),
        hk5 q hq]
    have y₆z : y₆.regs zero = 0 := by rw [g₆ zero (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), y₅z]
    have y₆n : y₆.regs nn = n := by rw [hk6 nn (by simp), y₂n]
    have y₆b : y₆.regs beta = radix w := by rw [hk6 beta (by simp), y₂b]
    have y₆h : y₆.regs half = w / 2 := by rw [hk6 half (by simp), y₂h]
    have hS₆ : PermListAt w y₆.mem (y₆.regs pS) S F₆ := by
      rw [hk6 pS (by simp), y₂S]; exact (hS.mono_mem m₆).mono (by omega)
    by_cases hord : PermGroup.order O S ≤ n * n
    · -- small order: brute force
      have hsm : y₆.regs sm = 1 := by rw [hsm₆, ite_eq_left_iff.2 (fun h => absurd hord h)]
      rw [ite_eq_left_iff.2 (fun h => absurd hord h)] at hAt
      wram_exec [hsm, y₆z]
      obtain ⟨y₇, hy₇, hout₇, hlo₇, hhi₇, hm₇, hk₇⟩ :=
        smallCode_exec C hw y₆ (S := S) hF₆ y₆n y₆b y₆h hS₆ hord
          (by rw [hAB]; exact hfit.of_le (by omega))
      refine WP.of_execWithin hy₇ ?_
      rw [hAB] at hhi₇
      rw [hAt]
      refine ⟨by omega, hout₇, by omega, by omega, fun a ha => by rw [hm₇ a (by omega), m₆ a ha],
        hkeepF _ fun q hq => ?_⟩
      rw [hk₇ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 5; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 6; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 4; omega)),
        hk6 q hq]
    · -- large order: Lemma 9.2 and the preimage
      have hsm : y₆.regs sm = 0 := by rw [hsm₆, ite_eq_right_iff.2 (fun h => absurd h hord)]
      rw [ite_eq_right_iff.2 (fun h => absurd h hord)] at hAt
      have hBle : Lemma92W.alloc C (KL90.primPts KL90.eqRel S X n (by omega)).length S.length
          ((KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length)
          (((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length) *
            ((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length)) +
          PreimageGensW.alloc C n (KL90.primPts KL90.eqRel S X n (by omega)).length S.length
            S.length (((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length) *
            ((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length)) ≤ AG := by
        rw [← hAG]; unfold bigAlloc
        exact Finset.le_sup (f := fun b => Lemma92W.alloc C b S.length (b * b)
          ((b + b * b) * (b + b * b)) + PreimageGensW.alloc C n b S.length S.length
          ((b + b * b) * (b + b * b))) (Finset.mem_range.2 (by omega))
      have hBt : Lemma92W.time C (KL90.primPts KL90.eqRel S X n (by omega)).length S.length
          ((KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length)
          (((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length) *
            ((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length)) +
          PreimageGensW.time C n (KL90.primPts KL90.eqRel S X n (by omega)).length S.length
            S.length (((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length) *
            ((KL90.primPts KL90.eqRel S X n (by omega)).length +
            (KL90.primPts KL90.eqRel S X n (by omega)).length *
            (KL90.primPts KL90.eqRel S X n (by omega)).length)) ≤ TG := by
        rw [← hTG]; unfold bigTime
        exact Finset.le_sup (f := fun b => Lemma92W.time C b S.length (b * b)
          ((b + b * b) * (b + b * b)) + PreimageGensW.time C n b S.length S.length
          ((b + b * b) * (b + b * b))) (Finset.mem_range.2 (by omega))
      wram_exec [hsm, y₆z]
      obtain ⟨y₇, hy₇, hout₇, hlo₇, hhi₇, hm₇, hk₇⟩ :=
        bigCode_exec C hw y₆ (S := S) (T := S.map (KL90.primAct KL90.eqRel S X n (by omega)))
          hF₆ y₆n
          (by rw [g₆ mbv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            g₅ mbv (by simp) (by simp) (by simp) (by simp)]; exact hmb)
          y₆b y₆h
          (by rw [g₆ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₅o])
          y₆z hS₆
          (by rw [g₆ pT2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
              g₅ pT2 (by simp) (by simp) (by simp) (by simp)]
              exact (hT2.mono_mem fun a ha => by rw [hm₆ a (by omega), hm₅ a ha]).mono (by omega))
          (by rw [hlT2]; exact hfit.of_le (by omega))
      rw [hlT2] at hy₇ hhi₇
      refine WP.of_execWithin hy₇ ?_
      rw [hAt]
      have hflag : y₆.regs flag = 0 := by
        rw [g₆ flag (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₅f]
      refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hm₇ a (by omega), m₆ a ha],
        hkeepF _ fun q hq => ?_⟩
      · rcases hm92 : (KL90.lemma92 O (S.map (KL90.primAct KL90.eqRel S X n (by omega)))).map
            (KL90.preimageGens O S (S.map (KL90.primAct KL90.eqRel S X n (by omega)))) with _ | N
        · rw [hm92] at hout₇; show _ = 0; rw [hout₇, hflag]
        · rw [hm92] at hout₇; exact hout₇
      · rw [hk₇ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 5; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 6; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 4; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 20; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 19; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 16; omega)), hk6 q hq]
  · -- `K` is nontrivial: the inclusion test
    have htf : y₅.regs tf = 0 := by rw [htf₅, ite_eq_right_iff.2 (fun h => absurd h htr)]
    have htrF : KL90.trivB (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n
        (by omega)))) = false := by simpa using htr
    rw [htrF] at hAt
    simp only [Bool.false_eq_true, ite_false] at hAt
    have hSc := SubBW.time_mono C (le_refl n) (le_refl S.length) hKl'
    rw [hTS] at hSc
    have hc₁ := membership_citedPolyBound_le C.c (show n + (KL90.kernelGens O S
      (S.map (KL90.primAct KL90.eqRel S X n (by omega)))).length ≤ n + k₀ by omega)
    wram_exec [htf, y₅z]
    obtain ⟨y₆, hy₆, hsub₆, hnsub₆, hfr₆, hm₆, hk₆⟩ :=
      subCode_exec C hw y₅ (S := S) hF₅ y₅b y₅h y₅z y₅o hS₅ hK₅ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₆ ?_
    have hk6 : ∀ q : Fin (32 + KB C), q.val < 4 → y₆.regs q = y₂.regs q := fun q hq => by
      rw [hk₆ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 5; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 6; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 15; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 16; omega)), hk5 q hq]
    by_cases hsub : KL90.subB O S (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n
        (by omega)))) = true
    · rw [ite_eq_left_iff.2 (fun h => absurd hsub h)] at hAt
      rw [hAt]
      refine ⟨by omega, by show y₆.regs flag = 0; rw [hsub₆ hsub, y₅f], by omega, by omega,
        fun a ha => by rw [hm₆ a (by omega), m₅ a ha], hkeepF _ hk6⟩
    · have hsubF : KL90.subB O S (KL90.kernelGens O S (S.map (KL90.primAct KL90.eqRel S X n
          (by omega)))) = false := by simpa using hsub
      rw [hsubF] at hAt
      simp only [Bool.false_eq_true, ite_false] at hAt
      rw [hAt]
      obtain ⟨hfl₆, hres₆⟩ := hnsub₆ hsubF
      refine ⟨by omega, ?_, by omega, by omega,
        fun a ha => by rw [hm₆ a (by omega), m₅ a ha], hkeepF _ hk6⟩
      dsimp only
      refine ⟨hfl₆, ?_⟩
      rw [hres₆, hfr₆]
      exact hK₅.mono_mem fun a ha => hm₆ a ha

end Lemma93W

/-! ### The code of SOL-NORM -/

variable {O : MembershipOracle}

/-- Raising the instruction bound of an execution. -/
private theorem ew_mono93 {r w T T' : ℕ} {c : Code .standard r} {x y : Data r}
    (h : ExecWithin w c x y T) (hT : T ≤ T') : ExecWithin w c x y T' :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk.trans hT, he⟩

/-- The bound of the Lemma-9.3′ code: the monotone envelope of `time + alloc` of `Lemma93W`. -/
def lemma93Bound (C : MembershipCode O) (n s : ℕ) : ℕ :=
  monoEnv (fun a b => Lemma93W.time C a b + Lemma93W.alloc C a b) n s

/-- The register roles of the Lemma-9.3′ code are distinct. -/
theorem lemma93_roles_nodup {M : ℕ} :
    [(Lemma93W.pS : Fin (32 + M)), Lemma93W.nn, Lemma93W.beta, Lemma93W.half, Lemma93W.frontier,
      Lemma93W.flag, Lemma93W.res].Nodup := by
  simp [Fin.ext_iff]

/-- The contract of the Lemma-9.3′ code, as a standalone theorem. -/
theorem lemma93Code_exec (C : MembershipCode O) {w : ℕ} (x : Data (32 + Lemma93W.KB C)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs Lemma93W.beta = radix w)
    (hhalf : x.regs Lemma93W.half = w / 2) (hf : x.regs Lemma93W.frontier = f)
    (hnn : x.regs Lemma93W.nn = n) (hS : PermListAt w x.mem (x.regs Lemma93W.pS) S f)
    (hfit : Fits w (f + lemma93Bound C n S.length)) :
    CitedRun w (Lemma93W.program C) x Lemma93W.frontier
      [Lemma93W.pS, Lemma93W.nn, Lemma93W.beta, Lemma93W.half] f (lemma93Bound C n S.length)
      fun y => match KL90.lemma93 O S with
        | none => y.regs Lemma93W.flag = 0
        | some N => y.regs Lemma93W.flag = 1 ∧
            PermListAt w y.mem (y.regs Lemma93W.res) N (y.regs Lemma93W.frontier) := by
  have hle : Lemma93W.time C n S.length + Lemma93W.alloc C n S.length ≤
      lemma93Bound C n S.length :=
    le_monoEnv (fun a b => Lemma93W.time C a b + Lemma93W.alloc C a b) n S.length
  obtain ⟨y, hy, hout, hlo, hhi, hmem, hkeep⟩ := Lemma93W.exec C hw x hf hnn hbeta hhalf hS
    (hfit.of_le (by omega))
  refine ⟨y, ew_mono93 hy (by omega), hout, hlo, by omega, hmem, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> exact hkeep _ (by simp)

/-- **Lemma 9.3′ as a `Lemma93Code`**, from `Lemma93W C`. -/
def lemma93CodeOf (C : MembershipCode O) : Lemma93Code O where
  r := 32 + Lemma93W.KB C
  code := Lemma93W.program C
  pS := Lemma93W.pS
  nn := Lemma93W.nn
  beta := Lemma93W.beta
  half := Lemma93W.half
  frontier := Lemma93W.frontier
  flag := Lemma93W.flag
  res := Lemma93W.res
  roles_nodup := lemma93_roles_nodup
  time := lemma93Bound C
  time_mono := fun hn hs => monoEnv_mono _ hn hs
  exec := by
    intro w x n f S hw hbeta hhalf hf hnn hS hfit
    exact lemma93Code_exec C x hw hbeta hhalf hf hnn hS hfit

/-- The program of the Lemma-9.3′ code is `Lemma93W.program C`. -/
theorem lemma93CodeOf_code (C : MembershipCode O) :
    (lemma93CodeOf C).code = Lemma93W.program C := rfl

/-- The bound of the Lemma-9.3′ code. -/
theorem lemma93CodeOf_time (C : MembershipCode O) (n s : ℕ) :
    (lemma93CodeOf C).time n s = lemma93Bound C n s := rfl

end ShortestVectorLIP.WordRAM.KL90W
