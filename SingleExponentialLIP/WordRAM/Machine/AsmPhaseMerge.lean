import SingleExponentialLIP.WordRAM.Machine.AsmPhase2
import SingleExponentialLIP.WordRAM.Groups.CosetMerge
import SingleExponentialLIP.WordRAM.Groups.PointFilter2

/-!
# Lemma 18 on the word RAM: the rebase of the answers (the merge phase, part 1)

The merge phase of the assembly (`AsmCoW.MergeCode`, Lemma 17 after the rebase, in Lemma 18 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2)
rebases the nonempty second-call answers to the integral basis `S = spanBasis H X` of the points
and merges them. This file holds the Level-F identities, the chain of answers as an array, the
sizes of the data and the element routine of the rebase; no numbered statement of the paper is
proved here.

* `filterMap_id_filterMap`: `(cs.filterMap id).filterMap g = cs.filterMap (·.bind g)`.
* `candsAt_chainAt`, `candsAt_optCosetAt`: the chain of answers `AsmCoW.CandsAt` (most recent
  first) is a `DichotomyW.ChainAt` whose values point to the answers in order (`cs.reverse`), the
  order in which `DichotomyW.ChainToArray` lays them out.
* Sizes in bit lengths and digit counts: `rebB`, `rebβg`, `rebβr` (the bounds of `RebaseListW`),
  `cosRepBits`, `cosGenDigits` (the bounds of `MergeW`).
* **`RebaseElem.code`** (`RebaseElem.elemCode : ElemCode RebaseElem.data (vecListRep n)
  (optCosetRep n n') (cosetRep n n') fun S c => c.bind fun D => D.rebaseList S`): the element
  routine of the rebase, for every `n`, `n'`, with one fixed program (`RebaseListW` on a nonempty
  answer).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

variable {n n' : ℕ}

/-! ### Level F -/

section MergeLevelF

/-- Rebasing the nonempty answers is one `filterMap` with `Option.bind`. -/
theorem filterMap_id_filterMap {γ δ : Type*} (g : γ → Option δ) (cs : List (Option γ)) :
    (cs.filterMap id).filterMap g = cs.filterMap fun c => c.bind g := by
  rw [List.filterMap_filterMap]
  rfl

/-- A value of a list is at most the maximum of the values. -/
private theorem merge_le_foldr_max {γ : Type*} (g : γ → ℕ) : ∀ {L : List γ} {a : γ}, a ∈ L →
    g a ≤ (L.map g).foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | b :: L, a, h => by
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact le_max_left _ _
    · exact (merge_le_foldr_max g h').trans (le_max_right _ _)

/-- The largest bit length of an entry of a vector of the list. -/
def rebListBits {k : ℕ} (L : List (Vec k)) : ℕ := (L.map vecBits).foldr max 0

/-- An entry of a vector of the list has at most `rebListBits` bits. -/
theorem ratBits_le_rebListBits {k : ℕ} {L : List (Vec k)} {u : Vec k} (hu : u ∈ L) (i : Fin k) :
    ratBits (u i) ≤ rebListBits L :=
  (ratBits_le_vecBits u i).trans (merge_le_foldr_max vecBits hu)

/-- The largest bit length of an entry of a generator. -/
def gensBits {d : ℕ} (gs : List (GL (Fin d) ℤ)) : ℕ :=
  (gs.map fun g : GL (Fin d) ℤ => intMatBits (g : Matrix (Fin d) (Fin d) ℤ)).foldr max 0

/-- An entry of a generator has at most `gensBits` bits. -/
theorem ratBits_le_gensBits {d : ℕ} {gs : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} (hg : g ∈ gs)
    (i j : Fin d) : ratBits (g.1 i j : ℚ) ≤ gensBits gs :=
  (ratBits_le_intMatBits (g : Matrix (Fin d) (Fin d) ℤ) i j).trans
    (merge_le_foldr_max (fun g : GL (Fin d) ℤ => intMatBits (g : Matrix (Fin d) (Fin d) ℤ)) hg)

/-- The bit bound of `RebaseListW` on the reference basis and `S`. -/
def rebB (C : CosetF n n') (S : List (Vec n)) : ℕ := max (famBits C.src) (rebListBits S)

/-- The bit bound of `RebaseListW` on the generators. -/
def rebβg (C : CosetF n n') : ℕ := gensBits C.gens

/-- The bit bound of `RebaseListW` on the representative images. -/
def rebβr (C : CosetF n n') : ℕ := famBits C.rep

/-- The largest bit length of an entry of a representative image of the cosets. -/
def cosRepBits (Ds : List (CosetF n n')) : ℕ :=
  (Ds.map fun C : CosetF n n' => famBits C.rep).foldr max 0

/-- The representative images of the cosets have entries of at most `2 ^ cosRepBits`. -/
theorem num_den_le_cosRepBits {Ds : List (CosetF n n')} {C : CosetF n n'} (hC : C ∈ Ds)
    (i : Fin C.d) (k : Fin n') :
    (C.rep i k).num.natAbs ≤ 2 ^ cosRepBits Ds ∧ (C.rep i k).den ≤ 2 ^ cosRepBits Ds :=
  num_den_le_of_ratBits_le ((ratBits_le_famBits C.rep i k).trans
    (merge_le_foldr_max (fun C : CosetF n n' => famBits C.rep) hC))

/-- The largest digit count of an entry of a generator. -/
def genDigits (w : ℕ) {d : ℕ} (g : GL (Fin d) ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d => Finset.univ.sup fun j : Fin d =>
    digitLen w ((g : Matrix (Fin d) (Fin d) ℤ) i j).natAbs

/-- The largest digit count of an entry of a generator of the cosets. -/
def cosGenDigits (w : ℕ) (Ds : List (CosetF n n')) : ℕ :=
  (Ds.map fun C : CosetF n n' => (C.gens.map (genDigits w)).foldr max 0).foldr max 0

/-- The generators of the cosets have entries of at most `cosGenDigits` digits. -/
theorem digitLen_le_cosGenDigits (w : ℕ) {Ds : List (CosetF n n')} {C : CosetF n n'}
    (hC : C ∈ Ds) {g : GL (Fin C.d) ℤ} (hg : g ∈ C.gens) (i j : Fin C.d) :
    digitLen w (g.1 i j).natAbs ≤ cosGenDigits w Ds := by
  have h₁ : digitLen w (g.1 i j).natAbs ≤ genDigits w g :=
    (Finset.le_sup (f := fun j : Fin C.d => digitLen w ((g : Matrix (Fin C.d) (Fin C.d) ℤ) i j).natAbs)
      (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i : Fin C.d => Finset.univ.sup fun j : Fin C.d =>
        digitLen w ((g : Matrix (Fin C.d) (Fin C.d) ℤ) i j).natAbs) (Finset.mem_univ i))
  exact h₁.trans ((merge_le_foldr_max (genDigits w) hg).trans
    (merge_le_foldr_max (fun C : CosetF n n' => (C.gens.map (genDigits w)).foldr max 0) hC))

end MergeLevelF

/-! ### The chain of answers -/

section Chain

variable {w : ℕ} {m : ℕ → ℕ} {f : ℕ}

/-- **The chain of answers is a chain** (`DichotomyW.ChainAt`) of the answer pointers. -/
theorem candsAt_chainAt :
    ∀ {p : ℕ} {cs : List (Option (CosetF n n'))}, AsmCoW.CandsAt w m p cs f →
      DichotomyW.ChainAt m cs.length p (Step4CoW.tblPtr m p cs) f
  | _, [], _ => trivial
  | p, c :: cs, h => by
    obtain ⟨hp, -, hcs⟩ := h
    refine ⟨hp, by rw [Step4CoW.tblPtr, ite_eq_left rfl], ?_⟩
    refine Step4CoW.chainAt_congr (candsAt_chainAt hcs) fun e' he' => ?_
    rw [Step4CoW.tblPtr, ite_eq_right (Nat.ne_of_lt he')]

/-- **The answer pointers of the chain** point to the answers in order (`cs.reverse`). -/
theorem candsAt_optCosetAt :
    ∀ {p : ℕ} {cs : List (Option (CosetF n n'))}, AsmCoW.CandsAt w m p cs f →
      ∀ (e : ℕ) (he : e < cs.reverse.length),
        OptCosetAt w m (Step4CoW.tblPtr m p cs e) cs.reverse[e] f
  | _, [], _, e, he => absurd he (by simp)
  | p, c :: cs, h, e, he => by
    obtain ⟨hp, hc, hcs⟩ := h
    rw [List.length_reverse, List.length_cons] at he
    by_cases hee : e = cs.length
    · subst hee
      have hr : (c :: cs).reverse[cs.length]'(by simp) = c := by
        rw [List.getElem_reverse]
        simp
      rw [hr, Step4CoW.tblPtr, ite_eq_left rfl]
      exact hc
    · have hlt : e < cs.length := by omega
      have hr : (c :: cs).reverse[e]'(by simp; omega) = cs.reverse[e]'(by simp; omega) := by
        simp only [List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      rw [hr, Step4CoW.tblPtr, ite_eq_right hee]
      exact candsAt_optCosetAt hcs e (by simp; omega)

end Chain

/-! ### The rebase of one answer -/

namespace RebaseElem

/-- Input: the basis `S` (preserved). -/
abbrev pe : Fin 250 := 232
/-- Input: the optional coset (preserved). -/
abbrev pin : Fin 250 := 233
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 250 := 234
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 250 := 235
/-- The first free address. -/
abbrev frontier : Fin 250 := 236
/-- Output: the address of the rebased coset. -/
abbrev res : Fin 250 := 237
/-- Output: `1` if there is a rebased coset. -/
abbrev ok : Fin 250 := 238
/-- Constant zero. -/
abbrev zero : Fin 250 := 239
/-- Constant one. -/
abbrev one : Fin 250 := 240
/-- Scratch. -/
abbrev t : Fin 250 := 241
/-- Scratch. -/
abbrev u : Fin 250 := 242

/-- Bank register `RebaseListW.pc`. -/
abbrev rlPc : Fin 250 := 221
/-- Bank register `RebaseListW.ps`. -/
abbrev rlPs : Fin 250 := 222
/-- Bank register `RebaseListW.beta`. -/
abbrev rlBeta : Fin 250 := 223
/-- Bank register `RebaseListW.half`. -/
abbrev rlHalf : Fin 250 := 224
/-- Bank register `RebaseListW.frontier`. -/
abbrev rlFrontier : Fin 250 := 225
/-- Bank register `RebaseListW.res`. -/
abbrev rlRes : Fin 250 := 226

/-- The bank of `RebaseListW`. -/
abbrev bR : Fin 232 → Fin 250 := natBank (by norm_num)

/-- **The rebase of one answer**: nothing for the empty coset; otherwise `RebaseListW`, and its
coset if it returns one. -/
def program : Code .standard 250 := ram[
  zero ← #0; one ← #1; t ← *pin;
  if t = zero then [ ok ← zero ] else [
    u ← pin + one; u ← *u;
    rlPc ← u; rlPs ← pe; rlBeta ← beta; rlHalf ← half; rlFrontier ← frontier;
    ⟪RebaseListW.program.rename bR⟫;
    frontier ← rlFrontier; t ← rlRes; u ← *t;
    if u = zero then [ ok ← zero ] else [ u ← t + one; res ← *u; ok ← one ] ] ]

/-- **The code data of the rebase** (no instance data). -/
def data : ElemData := ⟨250, program, pe, pin, beta, half, frontier, res, ok⟩

/-- **The instruction bound** (also a bound on the cells) of one answer. -/
def time (S : List (Vec n)) : Option (CosetF n n') → ℕ
  | none => 10
  | some C => RebaseListW.time n n' C.d (rebB C S) (rebβg C) (rebβr C) C.gens.length +
      RebaseListW.alloc n n' C.d (rebB C S) (rebβg C) (rebβr C) C.gens.length + 30

set_option maxHeartbeats 4000000 in
/-- **The rebase of one answer on the word RAM**: from `S` at `pe` (`VecListAt`) and an optional
coset `c` at `pin` (`OptCosetAt`), below the frontier `f`, the program sets `ok` to `1` iff
`c.bind (·.rebaseList S)` is defined and then leaves it at `res` (`CosetAt`), within
`time S c` instructions, in the shape `CitedRun`. -/
theorem exec {w : ℕ} (x : Data 250) {S : List (Vec n)} {c : Option (CosetF n n')} {f : ℕ}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hS : VecListAt w x.mem (x.regs pe) S.get f)
    (hc : OptCosetAt w x.mem (x.regs pin) c f) (hfit : Fits w (f + time S c)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time S c) fun y =>
      y.regs ok = (if (c.bind fun D => D.rebaseList S).isSome then 1 else 0) ∧
        ∀ b, (c.bind fun D => D.rebaseList S) = some b →
          CosetAt w y.mem (y.regs res) b (y.regs frontier) := by
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  rw [hPI] at hc
  rw [hPE] at hS
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  unfold CitedRun program
  cases c with
  | none =>
    have ht : x.mem PI = 0 := hc.2
    have htm : time S (none : Option (CosetF n n')) = 10 := rfl
    wram_exec [hPI, ht]
    refine ⟨⟨by wram_simp; simp, fun b hb => absurd hb (by simp)⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> wram_simp
  | some C =>
    obtain ⟨hPI2, ht, hC⟩ := hc
    have htm : time S (some C) =
        RebaseListW.time n n' C.d (rebB C S) (rebβg C) (rebβr C) C.gens.length +
        RebaseListW.alloc n n' C.d (rebB C S) (rebβg C) (rebβr C) C.gens.length + 30 := rfl
    have hpf : Fits w (PI + 1) := hfit.of_le (by omega)
    wram_exec [hPI, ht, hPE, hbeta, hhalf, hf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have a₁ : x₁.regs (bR RebaseListW.pc) = x.mem (PI + 1) := by subst hx₁; wram_simp
    have a₂ : x₁.regs (bR RebaseListW.ps) = PE := by subst hx₁; wram_simp
    have a₃ : x₁.regs (bR RebaseListW.beta) = radix w := by subst hx₁; wram_simp
    have a₄ : x₁.regs (bR RebaseListW.half) = w / 2 := by subst hx₁; wram_simp
    have a₅ : x₁.regs (bR RebaseListW.frontier) = f := by subst hx₁; wram_simp
    have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
    have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
    have x₁pe : x₁.regs pe = PE := by subst hx₁; wram_simp [hPE]
    have x₁pin : x₁.regs pin = PI := by subst hx₁; wram_simp [hPI]
    have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
    have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
    have hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ rebB C S ∧ (C.src k l).den ≤ 2 ^ rebB C S :=
      fun k l => num_den_le_of_ratBits_le ((ratBits_le_famBits C.src k l).trans (le_max_left _ _))
    have hSb : ∀ v ∈ S, ∀ l, (v l).num.natAbs ≤ 2 ^ rebB C S ∧ (v l).den ≤ 2 ^ rebB C S :=
      fun v hv l => num_den_le_of_ratBits_le
        ((ratBits_le_rebListBits hv l).trans (le_max_right _ _))
    have hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ rebβg C :=
      fun g hg i j => ratBits_le_gensBits hg i j
    have hrb : ∀ k l, ratBits (C.rep k l) ≤ rebβr C := fun k l => ratBits_le_famBits C.rep k l
    wram_call (RebaseListW.exec_rename bR (natBank_injective _) hw x₁ (C := C) (S := S) (f := f)
      (b := rebB C S) (βg := rebβg C) (βr := rebβr C) a₃ a₄ a₅
      (by rw [a₁, em₁]; exact hC) (by rw [a₂, em₁]; exact hS) hsb hSb hgb hrb
      (hfit.of_le (by omega)))
      with y₁ ⟨hopt₁, hlo₁, hhi₁, hmem₁, -, -, -, -, hout₁⟩
    obtain ⟨R, hR⟩ : ∃ p, y₁.regs rlRes = p := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs rlFrontier = F := ⟨_, rfl⟩
    have hopt' : OptCosetAt w y₁.mem R (C.rebaseList S) F₁ := by
      rw [← hR, ← hF₁]; exact hopt₁
    have hlo' : f ≤ R := by rw [← hR]; exact hlo₁
    have hhi' : F₁ ≤ f + RebaseListW.alloc n n' C.d (rebB C S) (rebβg C) (rebβr C)
        C.gens.length := by rw [← hF₁]; exact hhi₁
    have k₁ : ∀ q : Fin 250, 232 ≤ q.val → y₁.regs q = x₁.regs q :=
      fun q hq => hout₁ q (natBank_ne _ hq)
    have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
    have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
    have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
    have y₁pe : y₁.regs pe = PE := by rw [k₁ pe (by decide), x₁pe]
    have y₁pin : y₁.regs pin = PI := by rw [k₁ pin (by decide), x₁pin]
    have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
    have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
    have hb : (some C).bind (fun D => D.rebaseList S) = C.rebaseList S := rfl
    rcases hreb : C.rebaseList S with _ | D
    · -- no rebased coset
      rw [hreb] at hopt'
      have hR0 : y₁.mem R = 0 := hopt'.2
      have hRF : R + 2 ≤ F₁ := hopt'.1
      wram_exec [hF₁, hR, hR0, y₁zero]
      refine ⟨⟨by wram_simp; rw [hb, hreb]; simp, fun b hb' => by rw [hb, hreb] at hb'; simp at hb'⟩,
        by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hm₁ a ha,
        fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; rw [y₁pe, hPE]
      · wram_simp; rw [y₁pin, hPI]
      · wram_simp; rw [y₁beta, hbeta]
      · wram_simp; rw [y₁half, hhalf]
    · -- the rebased coset `D`
      rw [hreb] at hopt'
      obtain ⟨hRF, hR1, hD⟩ := hopt'
      have hfR : Fits w (R + 1) := hfit.of_le (by omega)
      have hR1' : y₁.mem R ≠ 0 := by rw [hR1]; omega
      wram_exec [hF₁, hR, hR1, y₁zero, y₁one]
      refine ⟨⟨by wram_simp; rw [hb, hreb]; simp, fun b hb' => ?_⟩,
        by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hm₁ a ha,
        fun q hq => ?_⟩
      · rw [hb, hreb] at hb'
        cases hb'
        wram_simp
        exact hD
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · wram_simp; rw [y₁pe, hPE]
        · wram_simp; rw [y₁pin, hPI]
        · wram_simp; rw [y₁beta, hbeta]
        · wram_simp; rw [y₁half, hhalf]

/-- **The element routine of the rebase** (contract `ElemCode`), for every `n`, `n'`, with the
code data `data`. -/
def elemCode (n n' : ℕ) :
    ElemCode data (vecListRep n) (optCosetRep n n') (cosetRep n n')
      fun S c => c.bind fun D => D.rebaseList S where
  roles_nodup := by decide
  time := fun _ S c => time S c
  exec := by
    intro w x S c f hw hbeta hhalf hf hS hc hfit
    exact exec x hw hbeta hhalf hf hS hc hfit

end RebaseElem

end AsmPhaseW

end SingleExponentialLIP.WordRAM
