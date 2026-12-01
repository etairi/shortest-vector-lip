import ShortestVectorLIP.WordRAM.Factoring.FactorGlueW1
import ShortestVectorLIP.Factoring.Algorithm

/-!
# The deletion of modular factors in algorithm (3.5) of [LLL82] on the word RAM

"From the list of irreducible factors of `(f₂ mod p)` we delete those that divide `(h₀ mod p)`"
([LLL82, (3.5)]). At Level F (`Factoring.step35`) the new list is
`facs.filter fun q => !dvdMonicTest q (toZMod p h₀)`. This file computes it on the word RAM, one
divisibility test `DvdMonicTestW` per modular factor. No numbered statement of the paper is proved
here.

## The program

`FilterDvdW.program` (`93` registers; `DvdMonicTestW` in the bank `0, …, 76`): for the list of
modular factors `facs` (`ZModListListAt`) at `pfacs` and an integer list `a` at `pa`, it reserves
the length cell and `|facs|` pointer cells at the frontier `f`, and for every factor `q` runs the
test (which keeps the frontier) and, if `q` does not divide `a mod p`, appends the pointer of `q`;
at the end it writes the number of factors kept. The factors are shared with the input.

## Costs

For `N` factors of length at most `Lq` and entries of `a` below `2^K`, the program runs within
`time N |a| Lq K = N (DvdMonicTestW.time |a| Lq K + 22) + 12` instructions; the frontier ends at
`f + N + 1`, and the scratch of the tests lies below `f + alloc N |a| Lq K`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace FilterDvdW

/-! ### Level-F facts -/

/-- The filter of a prefix, one entry further. -/
theorem filter_take_succ {α : Type*} (P : α → Bool) (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).filter P = (l.take i).filter P ++ if P l[i] then [l[i]] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  congr 1
  by_cases h : P l[i] <;> simp [h]

/-! ### The program -/

/-- Input: the modular factors (preserved). -/
abbrev pfacs : Fin 93 := 77
/-- Input: the integer list `a` (preserved). -/
abbrev pa : Fin 93 := 78
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 93 := 79
/-- The radix (preserved). -/
abbrev beta : Fin 93 := 80
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 93 := 81
/-- The frontier. -/
abbrev frontier : Fin 93 := 82
/-- Output: the address of the list of the factors kept. -/
abbrev res : Fin 93 := 83
/-- The length of `a`. -/
abbrev la : Fin 93 := 84
/-- The number `N` of factors. -/
abbrev nf : Fin 93 := 85
/-- The index `i` of the factor. -/
abbrev ii : Fin 93 := 86
/-- The number of factors kept. -/
abbrev cnt : Fin 93 := 87
/-- Address scratch. -/
abbrev addr : Fin 93 := 88
/-- The pointer to the factor. -/
abbrev pq : Fin 93 := 89
/-- The result of the test. -/
abbrev rt : Fin 93 := 90
/-- Constant one. -/
abbrev one : Fin 93 := 91
/-- Constant zero. -/
abbrev zero : Fin 93 := 92

/-- The bank of `DvdMonicTestW`. -/
theorem h77 : 77 ≤ 93 := by norm_num

/-- A register at or above `77` is outside the bank. -/
theorem nb77 (j : Fin 93) (hj : 77 ≤ j.val := by decide) : ∀ i, natBank h77 i ≠ j :=
  fun i => natBank_ne h77 hj i

/-- One factor: the test, and the pointer appended if the factor does not divide `a mod p`. -/
def body : Code .standard 93 := ram[
  addr ← pfacs + ii; addr ← addr + one; pq ← *addr;
  ⟪DvdMonicTestW.call h77 pq pa la pp beta half frontier rt⟫;
  if rt = zero then [ addr ← res + cnt; addr ← addr + one; *addr ← pq; cnt ← cnt + one ]
  else [ cnt ← cnt + zero ];
  ii ← ii + one ]

/-- **The deletion of the modular factors dividing `a mod p`.** -/
def program : Code .standard 93 := ram[
  one ← #1; zero ← #0; la ← *pa; nf ← *pfacs;
  res ← frontier; addr ← res + nf; frontier ← addr + one;
  ii ← #0; cnt ← #0;
  while ii < nf do [ ⟪body⟫ ];
  *res ← cnt ]

/-- The instruction bound, for `N` factors of length at most `Lq` and `a` of length `La` with
entries below `2^K`. -/
def time (N La Lq K : ℕ) : ℕ := N * (DvdMonicTestW.time La Lq K + 22) + 12

/-- The cells used: the output and the scratch of one test. -/
def alloc (N La Lq K : ℕ) : ℕ := N + 1 + DvdMonicTestW.alloc La Lq K

/-- `time` is monotone. -/
theorem time_mono {N N' La La' Lq Lq' K K' : ℕ} (hN : N ≤ N') (ha : La ≤ La') (hq : Lq ≤ Lq')
    (hK : K ≤ K') : time N La Lq K ≤ time N' La' Lq' K' := by
  unfold time
  have h1 := DvdMonicTestW.time_mono ha hq hK
  have h2 := Nat.mul_le_mul hN (Nat.add_le_add_right h1 22)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {N N' La La' Lq Lq' K K' : ℕ} (hN : N ≤ N') (ha : La ≤ La') (hq : Lq ≤ Lq')
    (hK : K ≤ K') : alloc N La Lq K ≤ alloc N' La' Lq' K' := by
  unfold alloc
  have := DvdMonicTestW.alloc_mono ha hq hK
  omega

/-- The test kept by the filter. -/
abbrev keep (p : ℕ) (a : List ℤ) (q : List (ZMod p)) : Bool := !dvdMonicTest q (toZMod p a)

/-- The loop invariant after `i` factors. -/
def Inv (w p : ℕ) (Pfacs Pa N f : ℕ) (M₀ : ℕ → ℕ) (facs : List (List (ZMod p))) (a : List ℤ)
    (i : ℕ) (y : Data 93) : Prop :=
  y.regs pfacs = Pfacs ∧ y.regs pa = Pa ∧ y.regs pp = p ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs la = a.length ∧ y.regs nf = N ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs frontier = f + N + 1 ∧
    y.regs cnt = ((facs.take i).filter (keep p a)).length ∧
    (∀ c < f, y.mem c = M₀ c) ∧
    ∀ j < ((facs.take i).filter (keep p a)).length,
      ZModListAt w y.mem (y.mem (f + 1 + j)) (((facs.take i).filter (keep p a)).getD j []) f

set_option maxHeartbeats 2000000 in
/-- **One factor** keeps the invariant. -/
theorem body_step {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p)
    {facs : List (List (ZMod p))} {a : List ℤ} {Pfacs Pa f K Lq : ℕ} {M₀ : ℕ → ℕ}
    (hfacs : ZModListListAt w M₀ Pfacs facs f) (ha : IntListAt w M₀ Pa a f)
    (hK : IntListBound a K) (hLq : ∀ q ∈ facs, q.length ≤ Lq)
    (hfit : Fits w (f + alloc facs.length a.length Lq K)) (y : Data 93)
    (hy : Inv w p Pfacs Pa facs.length f M₀ facs a (y.regs ii) y) (hn : y.regs ii < facs.length) :
    ∃ z, ExecWithin w body y z (DvdMonicTestW.time a.length Lq K + 20) ∧
      Inv w p Pfacs Pa facs.length f M₀ facs a (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpf, hpa, hpp, hbeta, hhalf, hla, hnf, hres, hone, hzero, hfr, hcnt, hM, hcells⟩ := hy
  obtain ⟨i, hiv⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hiv] at hn hcnt hcells ⊢
  obtain ⟨c, hcv⟩ : ∃ c, ((facs.take i).filter (keep p a)).length = c := ⟨_, rfl⟩
  rw [hcv] at hcnt
  have hc_le : c ≤ i := by
    rw [← hcv]
    exact (List.length_filter_le _ _).trans (by simp)
  have hPf : Pfacs + facs.length < f := by
    have := hfacs.1; simpa using this
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨Q, hQ⟩ : ∃ q, M₀ (Pfacs + 1 + i) = q := ⟨_, rfl⟩
  have hqat : ZModListAt w M₀ Q facs[i] f := by
    have := hfacs.2.2 i (by simpa using hn)
    simp only [List.getElem_map] at this
    rw [← hQ]
    exact this
  have hread : y.mem (Pfacs + i + 1) = Q := by
    rw [hM _ (by omega), show Pfacs + i + 1 = Pfacs + 1 + i by omega, hQ]
  have hfa : Fits w (Pfacs + i + 1) := hfit.of_le (by unfold alloc; omega)
  have hqlen := hLq _ (List.getElem_mem hn)
  have hT := DvdMonicTestW.time_mono (le_refl a.length) hqlen (le_refl K)
  have hA := DvdMonicTestW.alloc_mono (le_refl a.length) hqlen (le_refl K)
  unfold body
  wram_exec [hpf, hiv, hone, hread]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 93, r ≠ addr → r ≠ pq → x₁.regs r = y.regs r := by
    intro r b₁ b₂; subst hx₁; wram_simp
  have hc1 := DvdMonicTestW.call_exec h77 (nb77 pa) (nb77 la) (nb77 pp) (nb77 beta) (nb77 half)
    (nb77 frontier) (by decide) hp hp1 x₁ (rpq := pq) (rres := rt) (q := facs[i]) (a := a)
    (f := f + facs.length + 1) (K := K)
    (by rw [g₁ beta (by decide) (by decide), hbeta])
    (by rw [g₁ half (by decide) (by decide), hhalf])
    (by rw [g₁ frontier (by decide) (by decide), hfr])
    (by rw [g₁ pp (by decide) (by decide), hpp])
    (by have h' : x₁.regs pq = Q := by subst hx₁; wram_simp [hread]
        rw [h', em₁]; exact (hqat.mono_mem hM).mono (by omega))
    (by rw [g₁ pa (by decide) (by decide), hpa, em₁]
        exact ((ha.mono_mem hM).mono (by omega)).toView)
    (by rw [g₁ la (by decide) (by decide), hla]) hK
    (hfit.of_le (by unfold alloc; omega))
  wram_call hc1 with y₂ ⟨hrt₂, hfr₂, hm₂, hout₂⟩
  have g₂ : ∀ r : Fin 93, 77 ≤ r.val → r ≠ rt → y₂.regs r = x₁.regs r := fun r hr b =>
    hout₂ r (nb77 r hr) b
  have rg (r : Fin 93) (hr : 77 ≤ r.val := by decide) (b₁ : r ≠ rt := by decide)
      (b₂ : r ≠ addr := by decide) (b₃ : r ≠ pq := by decide) : y₂.regs r = y.regs r := by
    rw [g₂ r hr b₁, g₁ r b₂ b₃]
  have hm₂f : ∀ a' < f, y₂.mem a' = M₀ a' := fun a' ha' => by
    rw [hm₂ a' (by omega), em₁, hM a' ha']
  have hpq₂ : y₂.regs pq = Q := by
    rw [g₂ pq (by decide) (by decide)]; subst hx₁; wram_simp [hread]
  have hcells₂ : ∀ j < f + facs.length + 1, y₂.mem j = y.mem j := fun j hj => by
    rw [hm₂ j hj, em₁]
  have hfi : Fits w (i + 1) := hfit.of_le (by unfold alloc; omega)
  by_cases hk : keep p a facs[i] = true
  · -- keep the factor
    have hdvd : dvdMonicTest facs[i] (toZMod p a) = false := by
      simpa [keep] using hk
    have hrt : y₂.regs rt = 0 := by rw [hrt₂, hdvd]; rfl
    have hfc : Fits w (f + c + 1) := hfit.of_le (by unfold alloc; omega)
    have hfc1 : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
    wram_exec [hrt, rg zero, hzero, rg res, hres, rg cnt, hcnt, hpq₂, rg one, hone, rg ii, hiv]
    refine ⟨?_, by wram_simp⟩
    have hft := filter_take_succ (keep p a) facs hn
    rw [ite_eq_left hk] at hft
    unfold Inv
    wram_simp [rg pfacs, rg pa, rg pp, rg beta, rg half, rg la, rg nf, rg res, rg one, rg zero,
      hpf, hpa, hpp, hbeta, hhalf, hla, hnf, hres, hone, hzero, hfr₂]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨by rw [hft, List.length_append, hcv]; simp, fun a' ha' => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), hm₂f a' ha']
    · rw [hft, List.length_append, hcv] at hj
      simp only [List.length_singleton] at hj
      rw [hft]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hjc
      · rw [Function.update_of_ne (by omega), hcells₂ _ (by omega),
          List.getD_append _ _ _ _ (by omega)]
        have hc' : ZModListAt w y₂.mem (y.mem (f + 1 + j))
            (((facs.take i).filter (keep p a)).getD j []) f :=
          (hcells j (by omega)).mono_mem fun a'' ha'' => by rw [hm₂f a'' ha'', hM a'' ha'']
        exact hc'.mono_mem fun b hb => by rw [Function.update_of_ne (by omega)]
      · rw [hjc, show f + 1 + c = f + c + 1 by omega, Function.update_self,
          List.getD_append_right _ _ _ _ (by omega)]
        simp only [hcv, Nat.sub_self, List.getD_cons_zero]
        have hq' : ZModListAt w y₂.mem Q facs[i] f := hqat.mono_mem hm₂f
        exact hq'.mono_mem fun b hb => by rw [Function.update_of_ne (by omega)]
  · -- delete the factor
    have hdvd : dvdMonicTest facs[i] (toZMod p a) = true := by
      simpa [keep] using hk
    have hrt : y₂.regs rt = 1 := by rw [hrt₂, hdvd]; rfl
    wram_exec [hrt, rg zero, hzero, rg cnt, hcnt, rg one, hone, rg ii, hiv]
    refine ⟨?_, by wram_simp⟩
    have hft := filter_take_succ (keep p a) facs hn
    rw [ite_eq_right hk, List.append_nil] at hft
    unfold Inv
    wram_simp [rg pfacs, rg pa, rg pp, rg beta, rg half, rg la, rg nf, rg res, rg one, rg zero,
      hpf, hpa, hpp, hbeta, hhalf, hla, hnf, hres, hone, hzero, hfr₂, hzero]
    refine ⟨by rw [hft, hcv], fun a' ha' => hm₂f a' ha', fun j hj => ?_⟩
    rw [hft] at hj ⊢
    rw [hcells₂ _ (by have := hfacs.1; simp at this; omega)]
    have hc' : ZModListAt w y₂.mem (y.mem (f + 1 + j))
        (((facs.take i).filter (keep p a)).getD j []) f :=
      (hcells j hj).mono_mem fun a'' ha'' => by rw [hm₂f a'' ha'', hM a'' ha'']
    exact hc'

set_option maxHeartbeats 1000000 in
/-- **The deletion of the modular factors on the word RAM.** For a list of lists over `ZMod p`
(`ZModListListAt`) at `pfacs`, all of length at most `Lq`, an integer list `a` at `pa` with
entries below `2^K`, both below the frontier `f`, and `1 < p < radix w` in `pp`, the program writes
the list `facs.filter fun q => !dvdMonicTest q (toZMod p a)` at `f` (the factors shared), leaves
`f` in `res` and sets the frontier to `f + |facs| + 1`, within `time |facs| |a| Lq K`
instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 93)
    {facs : List (List (ZMod p))} {a : List ℤ} {f K Lq : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = f)
    (hpp : x.regs pp = p) (hfacs : ZModListListAt w x.mem (x.regs pfacs) facs f)
    (ha : IntListAt w x.mem (x.regs pa) a f) (hK : IntListBound a K)
    (hLq : ∀ q ∈ facs, q.length ≤ Lq) (hfit : Fits w (f + alloc facs.length a.length Lq K)) :
    ∃ y, ExecWithin w program x y (time facs.length a.length Lq K) ∧ y.regs res = f ∧
      ZModListListAt w y.mem f (facs.filter fun q => !dvdMonicTest q (toZMod p a))
        (f + facs.length + 1) ∧
      y.regs frontier = f + facs.length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pfacs = x.regs pfacs ∧ y.regs pa = x.regs pa ∧ y.regs pp = p ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Pf, hPf⟩ : ∃ q, x.regs pfacs = q := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  rw [hPf] at hfacs
  rw [hPa] at ha
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hPff : Pf + facs.length < f := by have := hfacs.1; simpa using this
  have hlen : x.mem Pf = facs.length := by have := hfacs.2.1; simpa using this
  have hla : x.mem Pa = a.length := ha.2.1
  have hfN : Fits w (f + facs.length) := hfit.of_le (by unfold alloc; omega)
  have hfN1 : Fits w (f + facs.length + 1) := hfit.of_le (by unfold alloc; omega)
  have hfa : Fits w a.length := hfit.of_le (by have := ha.1; unfold alloc; omega)
  unfold program
  wram_exec [hPf, hPa, hlen, hla, hfr]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w p Pf Pa facs.length f x.mem facs a (x₀.regs ii) x₀ := by
    have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
    rw [hi₀]
    subst hx₀
    unfold Inv
    wram_simp [hPf, hPa, hlen, hla, hfr, hbeta, hhalf, hpp]
    exact ⟨by simp, fun _ _ => trivial, fun j hj => by simp at hj⟩
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nf)
    (N := facs.length) (T := DvdMonicTestW.time a.length Lq K + 20) (body := body)
    (fun n y => Inv w p Pf Pa facs.length f x.mem facs a n y)
    (fun y hy => hy.2.2.2.2.2.2.1)
    (fun y hy hn => body_step hp hp1 hfacs ha hK hLq hfit y hy hn) (by omega) hI
  have eT : DvdMonicTestW.time a.length Lq K + 20 + 2 = DvdMonicTestW.time a.length Lq K + 22 :=
    by omega
  rw [hi₀, Nat.sub_zero, eT] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpf', hpa', hpp', hbeta', hhalf', -, -, hres', -, -, hfr', hcnt', hM', hcells'⟩ := hyI
  rw [List.take_length] at hcnt' hcells'
  have hflen : (facs.filter (keep p a)).length ≤ facs.length := List.length_filter_le _ _
  wram_exec [hres', hcnt']
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try wram_simp [hres', hfr', hpf', hpa', hpp', hbeta', hhalf', hPf, hPa]
  · show IntListListAt w _ f ((facs.filter (keep p a)).map ofZMod) (f + facs.length + 1)
    refine ⟨by simp; omega, by rw [Function.update_self]; simp, fun i hi => ?_⟩
    simp only [List.length_map] at hi
    rw [Function.update_of_ne (by omega), List.getElem_map]
    have hc := hcells' i hi
    rw [List.getD_eq_getElem _ _ hi] at hc
    have hc' : ZModListAt w (Function.update y.mem f ((facs.filter (keep p a)).length))
        (y.mem (f + 1 + i)) (facs.filter (keep p a))[i] f :=
      hc.mono_mem fun b hb => by rw [Function.update_of_ne (by omega)]
    exact IntListAt.mono hc' (by omega)
  · intro c hc
    simp only [Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hM' c hc

/-- Call `FilterDvdW.program` in the bank `0, …, 92` of a file of `n ≥ 93` registers: copy the
arguments, run, copy the result and the new frontier back. -/
def call {n : ℕ} (h : 93 ≤ n) (rfacs rpa rp rbeta rhalf rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bf := g pfacs; let ba := g pa; let bp := g pp; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bf ← rfacs; ba ← rpa; bp ← rp; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the deletion.** `FilterDvdW.exec` through `call`, for caller registers outside the
bank: the list kept at the frontier `f`, its address in `rres`, the new frontier in `rfr`; every
register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 93 ≤ n) {rfacs rpa rp rbeta rhalf rfr rres : Fin n}
    (hrpa : ∀ i, natBank h i ≠ rpa) (hrp : ∀ i, natBank h i ≠ rp)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (d : rres ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {facs : List (List (ZMod p))} {a : List ℤ}
    {f K Lq : ℕ} (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2)
    (hfr : x.regs rfr = f) (hpp : x.regs rp = p)
    (hfacs : ZModListListAt w x.mem (x.regs rfacs) facs f)
    (ha : IntListAt w x.mem (x.regs rpa) a f) (hK : IntListBound a K)
    (hLq : ∀ q ∈ facs, q.length ≤ Lq) (hfit : Fits w (f + alloc facs.length a.length Lq K)) :
    ∃ y, ExecWithin w (call h rfacs rpa rp rbeta rhalf rfr rres) x y
        (time facs.length a.length Lq K + 8) ∧ y.regs rres = f ∧
      ZModListListAt w y.mem f (facs.filter fun q => !dvdMonicTest q (toZMod p a))
        (f + facs.length + 1) ∧
      y.regs rfr = f + facs.length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (FilterDvdW.exec hp hp1 (x₁.comap (natBank h)) (facs := facs) (a := a) (f := f)
    (K := K) (Lq := Lq)
    (by show x₁.regs (natBank h beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank h half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (natBank h frontier) = f; subst hx₁; wram_simp [hfr])
    (by show x₁.regs (natBank h pp) = p; subst hx₁; wram_simp [hpp])
    (by show ZModListListAt w x₁.mem (x₁.regs (natBank h pfacs)) facs f; rw [em₁]; subst hx₁
        wram_simp; exact hfacs)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁]; subst hx₁; wram_simp
        exact ha)
    hK hLq hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr', hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, hlist, by wram_simp; exact hfr', fun c hc => ?_,
    fun j hj b₁ b₂ => ?_⟩
  · wram_simp
    rw [hmem c hc, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end FilterDvdW

end ShortestVectorLIP.WordRAM
