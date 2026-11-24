import SingleExponentialLIP.WordRAM.Lattice.ShortestShellRelevant

/-!
# The shortest shell and the squared minimum on the word RAM

`ShortestShellW` refines, exactly and in the same order, the Level-F functions `relevantF`,
`shortestShellF`, `shellOf` and `sqMinF` (Lemma 2): it runs `RelevantW` (the relevant vectors
`relevantF O G B M` of the realization `M = (gramRealize (gramOf G B)).M`), `NormsW` (their
`G`-norms `xᵀ G x`, by `Form`), `SelectW` (the vectors of least norm by `RatCmp` comparisons: the
filter of `shortestShellF`, hence `shellOf O G B`), and `ZeroVecW` and `Form` (the squared minimum
`sqMinF O G B`, the norm of the first vector of the shell, or of `0` for an empty shell).

The instruction bound `ShortestShellW.time` is the contract's bound at the actual call argument plus
explicit polynomials in the dimension, the rank, the number of relevant vectors and the input
heights; `ShortestShellW.time_le_bound` states it with at most `2 (2^r - 1)` relevant vectors.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### The `G`-norms of a list of vectors -/

namespace NormsW

open RatVec Algorithm

/-- The Gram matrix of `Form` (bank register `Form.pg`). -/
abbrev fPg : Fin 125 := 103
/-- The first vector of `Form` (bank register `Form.px`). -/
abbrev fPx : Fin 125 := 104
/-- The second vector of `Form` (bank register `Form.py`). -/
abbrev fPy : Fin 125 := 105
/-- The radix of `Form` (bank register `Form.beta`). -/
abbrev fBeta : Fin 125 := 106
/-- The half width of `Form` (bank register `Form.half`). -/
abbrev fHalf : Fin 125 := 107
/-- The frontier of `Form` (bank register `Form.frontier`). -/
abbrev fFrontier : Fin 125 := 108
/-- The result of `Form` (bank register `Form.res`). -/
abbrev fRes : Fin 125 := 109
/-- The address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 125 := 113
/-- The address of the list of vectors (preserved). -/
abbrev pl : Fin 125 := 114
/-- The radix (preserved). -/
abbrev beta : Fin 125 := 115
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 125 := 116
/-- The frontier. -/
abbrev frontier : Fin 125 := 117
/-- The result: the address of the pointer array, the initial frontier. -/
abbrev res : Fin 125 := 118
/-- Constant one. -/
abbrev one : Fin 125 := 119
/-- Constant two. -/
abbrev two : Fin 125 := 120
/-- The number `K` of vectors. -/
abbrev kk : Fin 125 := 121
/-- The loop index. -/
abbrev idx : Fin 125 := 122
/-- Scratch. -/
abbrev t : Fin 125 := 123
/-- Scratch. -/
abbrev s : Fin 125 := 124

/-- The vector `t = idx`: its form `xᵀ G x` (`Form`), whose address goes into the cell
`f + t`. -/
def body : Code .standard 125 := ram[
  t ← pl + two; t ← t + idx; t ← *t; fPx ← t; fPy ← t;
  fPg ← pg; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫;
  t ← fRes; s ← res + idx; *s ← t; frontier ← fFrontier; idx ← idx + one ]

/-- **The `G`-norms** `xᵀ G x` of the `K` vectors of a list: the `K` pointer cells at the frontier
`f`, then `body` for `t = 0, …, K - 1`. -/
def program : Code .standard 125 := ram[
  one ← #1; two ← #2; kk ← *pl; res ← frontier; frontier ← frontier + kk; idx ← #0;
  while idx < kk do [ ⟪body⟫ ] ]

/-- The instruction bound, for `K` vectors of length `n` and entries of at most `β` bits and `ℓ`
digits. -/
def time (K n β ℓ : ℕ) : ℕ := K * (Form.time n β ℓ + 17) + 10

/-- The cells allocated at the frontier. -/
def alloc (K n β ℓ : ℕ) : ℕ := K + K * Form.alloc n β ℓ

/-- The invariant of the loop after `j` vectors. -/
def Inv (w : ℕ) (x : Data 125) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (L : List (Vec n))
    (f A j : ℕ) (y : Data 125) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pl = x.regs pl ∧ y.regs beta = x.regs beta ∧
    y.regs half = x.regs half ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs kk = L.length ∧ f + L.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + L.length + j * A ∧
    (∀ t' (_ht : t' < j) (hK : t' < L.length), f + L.length ≤ y.mem (f + t') ∧
      y.mem (f + t') + 2 ≤ y.mem (y.mem (f + t')) ∧
      y.mem (f + t') + 2 ≤ y.mem (y.mem (f + t') + 1) ∧
      RatAt w y.mem (y.mem (f + t')) (form G L[t'] L[t']) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- One round of the loop: the form of the next vector. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 125) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {L : List (Vec n)} {f β ℓ : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hpg : MatAt w x.mem (x.regs pg) G f)
    (hpl : VecListAt w x.mem (x.regs pl) L.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc L.length n β ℓ)) (y : Data 125)
    (hy : Inv w x G L f (Form.alloc n β ℓ) (y.regs idx) y) (hlt : y.regs idx < L.length) :
    ∃ z, ExecWithin w body y z (Form.time n β ℓ + 15) ∧
      Inv w x G L f (Form.alloc n β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pg, g_pl, g_beta, g_half, g_res, g_one, g_two, g_kk, hF0, hF, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hpG] at hpg g_pg
  rw [hpL] at hpl g_pl
  have hal : alloc L.length n β ℓ = L.length + L.length * Form.alloc n β ℓ := rfl
  have heA : (e + 1) * Form.alloc n β ℓ ≤ L.length * Form.alloc n β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * Form.alloc n β ℓ = e * Form.alloc n β ℓ + Form.alloc n β ℓ :=
    Nat.succ_mul _ _
  obtain ⟨hpl₀, -, -, hplv⟩ := hpl
  obtain ⟨P, hP⟩ : ∃ P, x.mem (pL + 2 + e) = P := ⟨_, rfl⟩
  have hrd : y.mem (pL + 2 + e) = P := by rw [hmem _ (by omega), hP]
  have hvec : VecAt w y.mem P L[e] F := by
    have h₀ : VecAt w x.mem (x.mem (pL + 2 + e)) L[e] f := hplv ⟨e, hlt⟩
    rw [hP] at h₀
    exact (h₀.mono_mem fun a ha => hmem a ha).mono (by omega)
  have hG' : MatAt w y.mem pG G F := matAt_mono (hpg.mono_mem hmem) (by omega)
  have hfits : ∀ v, v ≤ f + alloc L.length n β ℓ → Fits w v := fun v hv => hfit.of_le hv
  have h₁ : Fits w (pL + 2) := hfits _ (by omega)
  have h₂ : Fits w (pL + 2 + e) := hfits _ (by omega)
  unfold body
  wram_exec [he, g_pl, g_two, hrd, g_pg, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs fPx = P := by subst hx₁; wram_simp
  have e₂ : x₁.regs fPy = P := by subst hx₁; wram_simp
  have e₃ : x₁.regs fPg = pG := by subst hx₁; wram_simp
  have e₄ : x₁.regs fBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₅ : x₁.regs fHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₆ : x₁.regs fFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 125, 113 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ fPx := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ fPy := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ fPg := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ fBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ fHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ fFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (Form.exec hw (x₁.comap (natBank (k := 113) (n := 125) (by norm_num)))
    (G := G) (u := L[e]) (v := L[e]) (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆
    (by show MatAt w x₁.mem (x₁.regs fPg) G F; rw [e₃, em₁]; exact hG')
    (by show VecAt w x₁.mem (x₁.regs fPx) _ F; rw [e₁, em₁]; exact hvec)
    (by show VecAt w x₁.mem (x₁.regs fPy) _ F; rw [e₂, em₁]; exact hvec)
    hGb hGd (hLb _ (List.getElem_mem _)) (hLd _ (List.getElem_mem _))
    (hLb _ (List.getElem_mem _)) (hLd _ (List.getElem_mem _)) (hfits _ (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs fRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (form G L[e] L[e]) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + Form.alloc n β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ q : Fin 125, 113 ≤ q.val → q ≠ t → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁]
  have y₁res : y₁.regs res = f := by rw [k₂ res (by decide) (by decide), g_res]
  have y₁idx : y₁.regs idx = e := by rw [k₂ idx (by decide) (by decide), he]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + e) := hfits _ (by omega)
  have hfe : Fits w (e + 1) := hfits _ (by omega)
  wram_exec [hres₁', y₁res, y₁idx, hF₁, y₁one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t' ht' hK => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₂ pg (by decide) (by decide), g_pg, hpG]
  · wram_simp; rw [k₂ pl (by decide) (by decide), g_pl, hpL]
  · wram_simp; rw [k₂ beta (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ two (by decide) (by decide), g_two]
  · wram_simp; rw [k₂ kk (by decide) (by decide), g_kk]
  · wram_simp; omega
  · wram_simp; omega
  · by_cases hee : t' = e
    · subst hee
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have he'' : t' < e := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent t' he'' hK
      have hP' := h₄.1
      have r₀ : y₁.mem (f + t') = y.mem (f + t') := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + t')) = y.mem (y.mem (f + t')) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + t') + 1) = y.mem (y.mem (f + t') + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The `G`-norms of a list.** For `w ≥ 2`, a Gram matrix `G` at `pg` (`MatAt`) and a list `L`
of `K` vectors at `pl` (`VecListAt`), below the frontier `f`, entries of at most `β` bits and `ℓ`
digits, the radix in `beta`, the half width `w / 2` in `half`, and the largest address
`f + alloc K n β ℓ` fitting a word, the program writes `K` pointer cells at `f`, the cell `f + t`
pointing to the rational `form G L[t] L[t]` (`RatAt`), within `time K n β ℓ` instructions. Memory
below `f`, the radix, `half`, `pg` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 125) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {L : List (Vec n)} {f β ℓ : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpl : VecListAt w x.mem (x.regs pl) L.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc L.length n β ℓ)) :
    ∃ y, ExecWithin w program x y (time L.length n β ℓ) ∧ y.regs res = f ∧
      (∀ t' (ht : t' < L.length), f + L.length ≤ y.mem (f + t') ∧
        RatAt w y.mem (y.mem (f + t')) (form G L[t'] L[t']) (y.regs frontier)) ∧
      f + L.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc L.length n β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pg = x.regs pg ∧ y.regs pl = x.regs pl := by
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  have hpl' := hpl
  rw [hpL] at hpl'
  obtain ⟨hpln, hK, -, -⟩ := hpl'
  have hal : alloc L.length n β ℓ = L.length + L.length * Form.alloc n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfK : Fits w (f + L.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpL, hK, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G L f (Form.alloc n β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpL], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, fun t' ht' _ => absurd ht' (Nat.not_lt_zero _),
      fun a _ => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := kk)
    (N := L.length) (body := body) (Inv w x G L f (Form.alloc n β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_exec hw x hbeta hhalf hpg hpl hGb hGd hLb hLd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pg, g_pl, g_beta, g_half, g_res, -, -, -, hF0, hF, hent, hmem⟩ := hPy
  have hT : L.length * (Form.time n β ℓ + 15 + 2) = L.length * (Form.time n β ℓ + 17) := by
    ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_res, fun t' ht => ?_, hF0, by omega,
    hmem, by rw [g_beta, hbeta], by rw [g_half, hhalf], g_pg, g_pl⟩
  obtain ⟨h₁, -, -, h₄⟩ := hent t' ht ht
  exact ⟨h₁, h₄⟩

/-- `NormsW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 125 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {L : List (Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpg : MatAt w x.mem (x.regs (g pg)) G f)
    (hpl : VecListAt w x.mem (x.regs (g pl)) L.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β) (hLd : ∀ v ∈ L, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc L.length n β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length n β ℓ) ∧ y.regs (g res) = f ∧
      (∀ t' (ht : t' < L.length), f + L.length ≤ y.mem (f + t') ∧
        RatAt w y.mem (y.mem (f + t')) (form G L[t'] L[t']) (y.regs (g frontier))) ∧
      f + L.length ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc L.length n β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g pl) = x.regs (g pl) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpg hpl hGb hGd hLb hLd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end NormsW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### The vectors of least norm -/

namespace SelectW

open RatVec Algorithm

/-- The selection predicate of `shortestShellF`: `x` has the least `nrm` in `L`. -/
def selP {n : ℕ} (nrm : Vec n → ℚ) (L : List (Vec n)) (x : Vec n) : Bool :=
  L.all fun y => decide (nrm x ≤ nrm y)

/-- The norm of the vector `t` of `L` (`0` past the end). -/
def nv {n : ℕ} (nrm : Vec n → ℚ) (L : List (Vec n)) (t : ℕ) : ℚ :=
  if h : t < L.length then nrm L[t] else 0

/-- `nv` below the length. -/
theorem nv_of_lt {n : ℕ} (nrm : Vec n → ℚ) (L : List (Vec n)) {t : ℕ} (ht : t < L.length) :
    nv nrm L t = nrm L[t] := by simp [nv, ht]

/-- The vector `i` of `L` is selected iff its norm is at most all the norms. -/
theorem selP_getElem_iff {n : ℕ} {nrm : Vec n → ℚ} {L : List (Vec n)} {i : ℕ}
    (hi : i < L.length) : selP nrm L L[i] = true ↔ ∀ j < L.length, nv nrm L i ≤ nv nrm L j := by
  unfold selP
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    rw [nv_of_lt nrm L hi, nv_of_lt nrm L hj]
    exact of_decide_eq_true (h _ (List.getElem_mem hj))
  · intro h y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have := h j hj
    rw [nv_of_lt nrm L hi, nv_of_lt nrm L hj] at this
    exact decide_eq_true this

/-- One more element of a filtered prefix. -/
theorem filter_take_succ {α : Type*} (P : α → Bool) (L : List α) {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).filter P = (L.take i).filter P ++ (if P L[i] then [L[i]] else []) := by
  rw [List.take_add_one, List.filter_append, List.getElem?_eq_getElem hi]
  cases h : P L[i] <;> simp [h]

/-- The comparison code `ord` of `RatCmp`, halved and subtracted from `1`, is the indicator of
`a ≤ b`. -/
theorem one_sub_ord_div {a b : ℚ} :
    1 - (if a < b then 0 else if a = b then 1 else 2) / 2 = if a ≤ b then 1 else 0 := by
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.le]
  · simp [h]
  · simp [not_lt.2 h.le, h.ne', not_le.2 h]

/-- The flag after one more comparison. -/
theorem flag_step {N : ℕ → ℚ} {i j : ℕ} :
    (if ∀ j' < j, N i ≤ N j' then 1 else 0) *
        (1 - (if N i < N j then 0 else if N i = N j then 1 else 2) / 2) =
      (if ∀ j' < j + 1, N i ≤ N j' then 1 else 0 : ℕ) := by
  have key : (∀ j' < j + 1, N i ≤ N j') ↔ (∀ j' < j, N i ≤ N j') ∧ N i ≤ N j := by
    constructor
    · intro h; exact ⟨fun j' hj' => h j' (by omega), h j (by omega)⟩
    · rintro ⟨h₁, h₂⟩ j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact h₁ j' h
      · exact h₂
  rw [one_sub_ord_div]
  by_cases h₁ : ∀ j' < j, N i ≤ N j'
  · by_cases h₂ : N i ≤ N j
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (key.2 ⟨h₁, h₂⟩)]
    · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right (fun h => h₂ (key.1 h).2)]
  · rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ (key.1 h).1), Nat.zero_mul]

/-- A specification within `T` instructions holds within any `T' ≥ T`. -/
theorem spec_time_mono {r w T T' : ℕ} {c : Code .standard r} {x : Data r} {P : Data r → Prop}
    (h : ∃ y, ExecWithin w c x y T ∧ P y) (hT : T ≤ T') :
    ∃ y, ExecWithin w c x y T' ∧ P y := by
  obtain ⟨y, ⟨k, hk, hex⟩, hy⟩ := h
  exact ⟨y, ⟨k, hk.trans hT, hex⟩, hy⟩

/-- `RatCmp.time` is monotone. -/
theorem cmp_time_le {l l' : ℕ} (h : l ≤ l') : RatCmp.time l ≤ RatCmp.time l' := by
  unfold RatCmp.time; gcongr

/-- The first rational of `RatCmp` (bank register `RatArith.pa`). -/
abbrev cPa : Fin 94 := 57
/-- The second rational of `RatCmp` (bank register `RatArith.pb`). -/
abbrev cPb : Fin 94 := 58
/-- The radix of `RatCmp` (bank register `RatArith.beta`). -/
abbrev cBeta : Fin 94 := 59
/-- The frontier of `RatCmp` (bank register `RatArith.frontier`). -/
abbrev cFrontier : Fin 94 := 61
/-- The comparison code of `RatCmp` (bank register `RatArith.ord`). -/
abbrev cOrd : Fin 94 := 64
/-- The address of the array of norm pointers (preserved). -/
abbrev pn : Fin 94 := 77
/-- The address of the list of vectors (preserved). -/
abbrev pl : Fin 94 := 78
/-- The radix (preserved). -/
abbrev beta : Fin 94 := 79
/-- The frontier. -/
abbrev frontier : Fin 94 := 80
/-- The result: the address of the selected list, the initial frontier. -/
abbrev res : Fin 94 := 81
/-- Constant one. -/
abbrev one : Fin 94 := 82
/-- Constant two. -/
abbrev two : Fin 94 := 83
/-- The number `K` of vectors. -/
abbrev kk : Fin 94 := 84
/-- The dimension `n` of the vectors. -/
abbrev dim : Fin 94 := 85
/-- The number of selected vectors so far. -/
abbrev cnt : Fin 94 := 86
/-- The outer index. -/
abbrev ii : Fin 94 := 87
/-- The inner index. -/
abbrev jj : Fin 94 := 88
/-- Whether the norm of vector `ii` is at most the norms compared so far. -/
abbrev flag : Fin 94 := 89
/-- The pointer to the norm of vector `ii`. -/
abbrev pv : Fin 94 := 90
/-- Scratch. -/
abbrev t : Fin 94 := 91
/-- Scratch. -/
abbrev s : Fin 94 := 92
/-- Scratch. -/
abbrev qq : Fin 94 := 93

/-- One comparison: `RatCmp` on the norms of the vectors `ii` and `jj`, and `flag` multiplied by
the indicator `1 - ord / 2` of `≤`. -/
def inner : Code .standard 94 := ram[
  cPa ← pv; t ← pn + jj; cPb ← *t; cBeta ← beta; cFrontier ← frontier;
  ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
  qq ← cOrd / two; s ← one - qq; flag ← flag * s; jj ← jj + one ]

/-- The vector `ii`: the comparisons with all vectors, then its pointer into the cell
`f + 2 + cnt`, kept (by advancing `cnt`) iff `flag = 1`. -/
def outer : Code .standard 94 := ram[
  flag ← #1; jj ← #0; t ← pn + ii; pv ← *t;
  while jj < kk do [ ⟪inner⟫ ];
  t ← pl + two; t ← t + ii; t ← *t; s ← res + two; s ← s + cnt; *s ← t;
  cnt ← cnt + flag; ii ← ii + one ]

/-- **The vectors of least norm** of a list `L` (the filter of `shortestShellF`): the `K + 2`
cells of the result at the frontier `f`, the vectors in order (`outer`), and the header. -/
def program : Code .standard 94 := ram[
  one ← #1; two ← #2; kk ← *pl; t ← pl + one; dim ← *t;
  res ← frontier; t ← kk + two; frontier ← frontier + t; cnt ← #0; ii ← #0;
  while ii < kk do [ ⟪outer⟫ ];
  *res ← cnt; t ← res + one; *t ← dim ]

/-- The instruction bound of a comparison, for norms of at most `D` digits. -/
def innerTime (D : ℕ) : ℕ := RatCmp.time (2 * D) + 10

/-- The instruction bound of a vector, for `K` vectors. -/
def outerTime (K D : ℕ) : ℕ := K * (innerTime D + 2) + 20

/-- The instruction bound, for `K` vectors and norms of at most `D` digits. -/
def time (K D : ℕ) : ℕ := K * (outerTime K D + 2) + 20

/-- The cells used at the frontier: the result, and the scratch of `RatCmp`. -/
def alloc (K D : ℕ) : ℕ := K + 2 + RatCmp.alloc (2 * D)

/-- The invariant of the comparisons of vector `i` after `j` of them, from the data `y₀` at
their start. -/
def InnerInv {n : ℕ} (nrm : Vec n → ℚ) (L : List (Vec n)) (F i : ℕ) (y₀ : Data 94) (j : ℕ)
    (y : Data 94) : Prop :=
  (∀ q : Fin 94, 77 ≤ q.val → q ≠ flag → q ≠ jj → q ≠ s → q ≠ t → q ≠ qq →
      y.regs q = y₀.regs q) ∧
    y.regs flag = (if ∀ j' < j, nv nrm L i ≤ nv nrm L j' then 1 else 0) ∧
    (∀ a < F, y.mem a = y₀.mem a)

set_option maxHeartbeats 1000000 in
/-- One comparison of the inner loop. -/
theorem inner_exec {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {nrm : Vec n → ℚ} {L : List (Vec n)}
    {f D i : ℕ} {y₀ : Data 94} (hbeta : y₀.regs beta = radix w)
    (hfr : y₀.regs frontier = f + L.length + 2) (hone : y₀.regs one = 1)
    (htwo : y₀.regs two = 2) (hi : i < L.length)
    (hpv : RatAt w y₀.mem (y₀.regs pv) (nv nrm L i) f)
    (hpn : ∀ t' < L.length, RatAt w y₀.mem (y₀.mem (y₀.regs pn + t')) (nv nrm L t') f)
    (hpnf : y₀.regs pn + L.length ≤ f) (hD : ∀ t' < L.length, ratDigits w (nv nrm L t') ≤ D)
    (hfit : Fits w (f + alloc L.length D)) (y : Data 94)
    (hy : InnerInv nrm L (f + L.length + 2) i y₀ (y.regs jj) y) (hlt : y.regs jj < L.length) :
    ∃ z, ExecWithin w inner y z (innerTime D) ∧
      InnerInv nrm L (f + L.length + 2) i y₀ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hflag, hmem⟩ := hy
  obtain ⟨PN, hPN⟩ : ∃ p, y₀.regs pn = p := ⟨_, rfl⟩
  obtain ⟨PV, hPV⟩ : ∃ p, y₀.regs pv = p := ⟨_, rfl⟩
  rw [hPN] at hpn hpnf
  rw [hPV] at hpv
  have kr : ∀ q : Fin 94, 77 ≤ q.val → q ≠ flag → q ≠ jj → q ≠ s → q ≠ t → q ≠ qq →
      y.regs q = y₀.regs q := hregs
  have y_pn : y.regs pn = PN := by
    rw [kr pn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPN]
  have y_pv : y.regs pv = PV := by
    rw [kr pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPV]
  have y_beta : y.regs beta = radix w := by
    rw [kr beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have y_fr : y.regs frontier = f + L.length + 2 := by
    rw [kr frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hfr]
  have y_one : y.regs one = 1 := by
    rw [kr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have y_two : y.regs two = 2 := by
    rw [kr two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  obtain ⟨Q, hQ⟩ : ∃ Q, y₀.mem (PN + j) = Q := ⟨_, rfl⟩
  have hrd : y.mem (PN + j) = Q := by rw [hmem _ (by omega), hQ]
  have hal : alloc L.length D = L.length + 2 + RatCmp.alloc (2 * D) := rfl
  have hfits : ∀ v, v ≤ f + alloc L.length D → Fits w v := fun v hv => hfit.of_le hv
  have h₁ : Fits w (PN + j) := hfits _ (by omega)
  have hA : RatAt w y.mem PV (nv nrm L i) (f + L.length + 2) :=
    (hpv.mono_mem fun a ha => hmem a (by omega)).mono (by omega)
  have hB : RatAt w y.mem Q (nv nrm L j) (f + L.length + 2) := by
    have h₀ := hpn j hlt
    rw [hQ] at h₀
    exact (h₀.mono_mem fun a ha => hmem a (by omega)).mono (by omega)
  have hDi := hD i hi
  have hDj := hD j hlt
  have hca : RatCmp.alloc (ratDigits w (nv nrm L i) + ratDigits w (nv nrm L j)) ≤
      RatCmp.alloc (2 * D) := by unfold RatCmp.alloc; omega
  unfold inner
  wram_exec [y_pv, y_pn, hj, hrd, y_beta, y_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs cPa = PV := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Q := by subst hx₁; wram_simp
  have e₃ : x₁.regs cBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs cFrontier = f + L.length + 2 := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 94, 77 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ cPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ cFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (spec_time_mono
      (RatCmp.exec hw (x₁.comap (natBank (k := 77) (n := 94) (by norm_num)))
        (q₁ := nv nrm L i) (q₂ := nv nrm L j) e₃ e₄
        (by show RatAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁]; exact hA)
        (by show RatAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁]; exact hB)
        (hfits _ (by omega)))
      (cmp_time_le (l' := 2 * D) (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hord₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have k₂ : ∀ q : Fin 94, 77 ≤ q.val → q ≠ t → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁]
  have hm₁ : ∀ a < f + L.length + 2, y₁.mem a = y.mem a := fun a ha => by
    rw [hmem₁ a ha, em₁]
  obtain ⟨o, ho⟩ : ∃ o, (if nv nrm L i < nv nrm L j then 0
      else if nv nrm L i = nv nrm L j then 1 else 2) = o := ⟨_, rfl⟩
  have hord : y₁.regs cOrd = o := by rw [← ho]; exact hord₁
  obtain ⟨fl, hfl⟩ : ∃ fl,
      (if ∀ j' < j, nv nrm L i ≤ nv nrm L j' then 1 else 0) = fl := ⟨_, rfl⟩
  have hfl1 : fl ≤ 1 := by rw [← hfl]; split_ifs <;> omega
  have y₁flag : y₁.regs flag = fl := by rw [k₂ flag (by decide) (by decide), hflag, hfl]
  have y₁two : y₁.regs two = 2 := by rw [k₂ two (by decide) (by decide), y_two]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide), y_one]
  have y₁jj : y₁.regs jj = j := by rw [k₂ jj (by decide) (by decide), hj]
  have hprod : fl * (1 - o / 2) ≤ 1 :=
    (Nat.mul_le_mul hfl1 (Nat.sub_le 1 (o / 2))).trans (by norm_num)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp : Fits w (fl * (1 - o / 2)) := h1.of_le hprod
  have ho2 : o ≤ 2 := by rw [← ho]; split_ifs <;> omega
  have hfo : Fits w (o / 2) := h1.of_le (by omega)
  have hfs : Fits w (1 - o / 2) := h1.of_le (by omega)
  have hfj : Fits w (j + 1) := hfits _ (by omega)
  wram_exec [hord, y₁two, y₁one, y₁flag, y₁jj]
  refine ⟨by unfold innerTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₂ q hq h₄, kr q hq h₁ h₂ h₃ h₄ h₅]
  · wram_simp; rw [← hfl, ← ho]; exact flag_step
  · wram_simp; rw [hm₁ a ha, hmem a ha]

/-- The invariant of the outer loop after `i` vectors: the selected vectors among the first `i`,
in order, behind the pointer cells `f + 2 + c`. -/
def OuterInv (w : ℕ) (x : Data 94) {n : ℕ} (nrm : Vec n → ℚ) (L : List (Vec n)) (f i : ℕ)
    (y : Data 94) : Prop :=
  y.regs pn = x.regs pn ∧ y.regs pl = x.regs pl ∧ y.regs beta = x.regs beta ∧
    y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs kk = L.length ∧
    y.regs dim = n ∧ y.regs frontier = f + L.length + 2 ∧
    y.regs cnt = ((L.take i).filter (selP nrm L)).length ∧
    (∀ c < ((L.take i).filter (selP nrm L)).length,
      VecAt w y.mem (y.mem (f + 2 + c)) (((L.take i).filter (selP nrm L)).getD c 0) f) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 2000000 in
/-- One round of the outer loop: the comparisons of vector `ii` with all vectors, then its
pointer into the cell `f + 2 + cnt`, kept iff it has the least norm. -/
theorem outer_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 94) {n : ℕ} {nrm : Vec n → ℚ}
    {L : List (Vec n)} {f D : ℕ} (hbeta : x.regs beta = radix w)
    (hpn : ∀ t' < L.length, RatAt w x.mem (x.mem (x.regs pn + t')) (nv nrm L t') f)
    (hpnf : x.regs pn + L.length ≤ f) (hpl : VecListAt w x.mem (x.regs pl) L.get f)
    (hD : ∀ t' < L.length, ratDigits w (nv nrm L t') ≤ D)
    (hfit : Fits w (f + alloc L.length D)) (y : Data 94)
    (hy : OuterInv w x nrm L f (y.regs ii) y) (hlt : y.regs ii < L.length) :
    ∃ z, ExecWithin w outer y z (outerTime L.length D) ∧
      OuterInv w x nrm L f (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pn, g_pl, g_beta, g_res, g_one, g_two, g_kk, g_dim, g_fr, g_cnt, hent, hmem⟩ := hy
  obtain ⟨PN, hPN⟩ : ∃ p, x.regs pn = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPN] at hpn hpnf g_pn
  rw [hPL] at hpl g_pl
  obtain ⟨hpl₀, -, -, hplv⟩ := hpl
  have hal : alloc L.length D = L.length + 2 + RatCmp.alloc (2 * D) := rfl
  have hfits : ∀ v, v ≤ f + alloc L.length D → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨PVi, hPVi⟩ : ∃ p, x.mem (PN + i) = p := ⟨_, rfl⟩
  have hrd₁ : y.mem (PN + i) = PVi := by rw [hmem _ (by omega), hPVi]
  have h₁ : Fits w (PN + i) := hfits _ (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfits _ (by omega)
  unfold outer
  wram_exec [hi, g_pn, hrd₁]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y.mem := by subst hy₀; rfl
  have y₀flag : y₀.regs flag = 1 := by subst hy₀; wram_simp
  have y₀jj : y₀.regs jj = 0 := by subst hy₀; wram_simp
  have y₀pv : y₀.regs pv = PVi := by subst hy₀; wram_simp
  have y₀pn : y₀.regs pn = PN := by subst hy₀; wram_simp [g_pn]
  have y₀pl : y₀.regs pl = PL := by subst hy₀; wram_simp [g_pl]
  have y₀beta : y₀.regs beta = radix w := by subst hy₀; wram_simp [g_beta, hbeta]
  have y₀fr : y₀.regs frontier = f + L.length + 2 := by subst hy₀; wram_simp [g_fr]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp [g_one]
  have y₀two : y₀.regs two = 2 := by subst hy₀; wram_simp [g_two]
  have y₀kk : y₀.regs kk = L.length := by subst hy₀; wram_simp [g_kk]
  have y₀res : y₀.regs res = f := by subst hy₀; wram_simp [g_res]
  have y₀cnt : y₀.regs cnt = ((L.take i).filter (selP nrm L)).length := by
    subst hy₀; wram_simp [g_cnt]
  have y₀ii : y₀.regs ii = i := by subst hy₀; wram_simp [hi]
  have y₀dim : y₀.regs dim = n := by subst hy₀; wram_simp [g_dim]
  have hpv₀ : RatAt w y₀.mem (y₀.regs pv) (nv nrm L i) f := by
    rw [y₀pv, em₀]
    have h₀ := hpn i hlt
    rw [hPVi] at h₀
    exact h₀.mono_mem hmem
  have hpn₀ : ∀ t' < L.length, RatAt w y₀.mem (y₀.mem (y₀.regs pn + t')) (nv nrm L t') f := by
    intro t' ht'
    rw [y₀pn, em₀, hmem _ (by omega)]
    exact (hpn t' ht').mono_mem hmem
  have hpnf₀ : y₀.regs pn + L.length ≤ f := by rw [y₀pn]; exact hpnf
  obtain ⟨y₁, hrun₁, ⟨hregs₁, hflag₁, hmem₁⟩, -⟩ := ExecWithin.loop_count (index := jj)
    (limit := kk) (N := L.length) (T := innerTime D) (body := inner)
    (InnerInv nrm L (f + L.length + 2) i y₀)
    (fun z hz => by
      rw [hz.1 kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀kk])
    (inner_exec hw y₀beta y₀fr y₀one y₀two hlt hpv₀ hpn₀ hpnf₀ hD hfit) (by rw [y₀jj]; omega)
    ⟨fun _ _ _ _ _ _ _ => rfl, by rw [y₀jj, y₀flag]; simp, fun _ _ => rfl⟩
  rw [y₀jj, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  have kr₁ : ∀ q : Fin 94, 77 ≤ q.val → q ≠ flag → q ≠ jj → q ≠ s → q ≠ t → q ≠ qq →
      y₁.regs q = y₀.regs q := hregs₁
  have y₁pl : y₁.regs pl = PL := by
    rw [kr₁ pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀pl]
  have y₁pn : y₁.regs pn = PN := by
    rw [kr₁ pn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀pn]
  have y₁beta : y₁.regs beta = radix w := by
    rw [kr₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀beta]
  have y₁fr : y₁.regs frontier = f + L.length + 2 := by
    rw [kr₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      y₀fr]
  have y₁one : y₁.regs one = 1 := by
    rw [kr₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀one]
  have y₁two : y₁.regs two = 2 := by
    rw [kr₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀two]
  have y₁kk : y₁.regs kk = L.length := by
    rw [kr₁ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀kk]
  have y₁res : y₁.regs res = f := by
    rw [kr₁ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀res]
  have y₁ii : y₁.regs ii = i := by
    rw [kr₁ ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀ii]
  have y₁dim : y₁.regs dim = n := by
    rw [kr₁ dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀dim]
  obtain ⟨c₀, hc₀⟩ : ∃ c, ((L.take i).filter (selP nrm L)).length = c := ⟨_, rfl⟩
  have y₁cnt : y₁.regs cnt = c₀ := by
    rw [kr₁ cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀cnt,
      hc₀]
  have hc₀i : c₀ ≤ i := by
    rw [← hc₀]; exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
  obtain ⟨Pi, hPi⟩ : ∃ p, x.mem (PL + 2 + i) = p := ⟨_, rfl⟩
  have hrd₂ : y₁.mem (PL + 2 + i) = Pi := by
    rw [hmem₁ _ (by omega), em₀, hmem _ (by omega), hPi]
  obtain ⟨fl, hfl⟩ : ∃ fl, y₁.regs flag = fl := ⟨_, rfl⟩
  have hfl' : fl = if selP nrm L L[i] = true then 1 else 0 := by
    rw [← hfl, hflag₁]
    by_cases h : selP nrm L L[i] = true
    · rw [ite_eq_left ((selP_getElem_iff hlt).1 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((selP_getElem_iff hlt).2 h')), ite_eq_right h]
  have hfl1 : fl ≤ 1 := by rw [hfl']; split_ifs <;> omega
  have hsplit := filter_take_succ (selP nrm L) L hlt
  have hlen : ((L.take (i + 1)).filter (selP nrm L)).length = c₀ + fl := by
    rw [hsplit, List.length_append, hc₀, hfl']
    cases h : selP nrm L L[i] <;> simp
  have hf₂ : Fits w (PL + 2) := hfits _ (by omega)
  have hf₃ : Fits w (PL + 2 + i) := hfits _ (by omega)
  have hf₄ : Fits w (f + 2) := hfits _ (by omega)
  have hf₅ : Fits w (f + 2 + c₀) := hfits _ (by omega)
  have hf₆ : Fits w (c₀ + fl) := hfits _ (by omega)
  have hf₇ : Fits w (i + 1) := hfits _ (by omega)
  have hvi : VecAt w x.mem Pi L[i] f := by
    have h₀ : VecAt w x.mem (x.mem (PL + 2 + i)) L[i] f := hplv ⟨i, hlt⟩
    rwa [hPi] at h₀
  wram_exec [y₁pl, y₁two, y₁ii, hrd₂, y₁res, y₁cnt, hfl, y₁one]
  refine ⟨by unfold outerTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c hc => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [y₁pn, hPN]
  · wram_simp; rw [y₁pl, hPL]
  · wram_simp; rw [y₁beta, hbeta]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; exact y₁two
  · wram_simp; exact y₁kk
  · wram_simp; exact y₁dim
  · wram_simp; exact y₁fr
  · wram_simp; exact hlen.symm
  · rw [hlen] at hc
    by_cases hcc : c < c₀
    · have r₀ : f + 2 + c ≠ f + 2 + c₀ := by omega
      wram_simp
      rw [hmem₁ _ (by omega), em₀, hsplit, List.getD_append _ _ _ _ (by rw [hc₀]; exact hcc)]
      refine (hent c (by rw [hc₀]; exact hcc)).mono_mem fun a ha => ?_
      rw [Function.update_of_ne (by omega), hmem₁ a (by omega), em₀]
    · have hc' : c = c₀ := by omega
      have hfl₁ : fl = 1 := by omega
      have hP : selP nrm L L[i] = true := by
        by_contra h
        rw [hfl', ite_eq_right h] at hfl₁
        exact absurd hfl₁ (by norm_num)
      rw [hc']
      wram_simp
      rw [hsplit, List.getD_append_right _ _ _ _ (le_of_eq hc₀), hc₀, Nat.sub_self]
      simp only [hP, ↓reduceIte, List.getD_cons_zero]
      refine hvi.mono_mem fun a ha => ?_
      rw [Function.update_of_ne (by omega), hmem₁ a (by omega), em₀, hmem a ha]
  · wram_simp
    rw [hmem₁ a (by omega), em₀, hmem a ha]

set_option maxHeartbeats 1000000 in
/-- **The vectors of least norm.** For `w ≥ 2`, a list `L` of vectors at `pl` (`VecListAt`), an
array of `K = L.length` pointers at `pn`, the cell `pn + t` pointing to the rational `nrm L[t]`
(`RatAt`), all below the frontier `f`, norms of at most `D` digits, the radix in `beta`, and the
largest address `f + alloc K D` fitting a word, the program writes at `f` the list
`L.filter (selP nrm L)` of the vectors of least norm, in order (`VecListAt`, sharing the vectors of
`L`), and advances the frontier to `f + K + 2`, within `time K D` instructions. Memory below `f`,
the radix, `pn` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 94) {n : ℕ} {nrm : Vec n → ℚ} {L : List (Vec n)}
    {f D : ℕ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpn : ∀ t' (ht : t' < L.length), RatAt w x.mem (x.mem (x.regs pn + t')) (nrm L[t']) f)
    (hpnf : x.regs pn + L.length ≤ f) (hpl : VecListAt w x.mem (x.regs pl) L.get f)
    (hD : ∀ v ∈ L, ratDigits w (nrm v) ≤ D) (hfit : Fits w (f + alloc L.length D)) :
    ∃ y, ExecWithin w program x y (time L.length D) ∧ y.regs res = f ∧
      VecListAt w y.mem f (L.filter (selP nrm L)).get (y.regs frontier) ∧
      y.regs frontier = f + L.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pn = x.regs pn ∧ y.regs pl = x.regs pl := by
  have hpn' : ∀ t' < L.length, RatAt w x.mem (x.mem (x.regs pn + t')) (nv nrm L t') f :=
    fun t' ht => by rw [nv_of_lt nrm L ht]; exact hpn t' ht
  have hD' : ∀ t' < L.length, ratDigits w (nv nrm L t') ≤ D :=
    fun t' ht => by rw [nv_of_lt nrm L ht]; exact hD _ (List.getElem_mem ht)
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  have hpl' := hpl
  rw [hPL] at hpl'
  obtain ⟨hpl₀, hK, hn, -⟩ := hpl'
  have hal : alloc L.length D = L.length + 2 + RatCmp.alloc (2 * D) := rfl
  have hfits : ∀ v, v ≤ f + alloc L.length D → Fits w v := fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfits _ (by omega)
  have hf₁ : Fits w (PL + 1) := hfits _ (by omega)
  have hf₂ : Fits w (L.length + 2) := hfits _ (by omega)
  have hf₃ : Fits w (f + (L.length + 2)) := hfits _ (by omega)
  have hf₄ : Fits w (f + 1) := hfits _ (by omega)
  unfold program
  wram_exec [hPL, hK, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hx₀P : OuterInv w x nrm L f (x₀.regs ii) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hPL], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; simp, fun c hc => absurd hc (by simp),
      fun a _ => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := kk)
    (N := L.length) (body := outer) (OuterInv w x nrm L f)
    (fun y hy => hy.2.2.2.2.2.2.1)
    (outer_exec hw x hbeta hpn' hpnf hpl hD' hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pn, g_pl, g_beta, g_res, g_one, -, -, g_dim, g_fr, g_cnt, hent, hmem⟩ := hPy
  rw [List.take_length] at g_cnt hent
  have hcK : (L.filter (selP nrm L)).length ≤ L.length := List.length_filter_le _ _
  wram_exec [g_res, g_cnt, g_one, g_dim]
  refine ⟨by unfold time; omega, by wram_simp; exact g_res, ⟨?_, ?_, ?_, fun j => ?_⟩,
    by wram_simp; exact g_fr, fun a ha => ?_, by wram_simp; rw [g_beta, hbeta],
    by wram_simp; exact g_pn, by wram_simp; exact g_pl⟩
  · wram_simp; rw [g_fr]; omega
  · wram_simp
  · wram_simp
  · have hj := j.2
    wram_simp
    rw [g_fr, ← List.getD_eq_get _ 0 j]
    refine ((hent j hj).mono_mem fun a ha => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp
    rw [hmem a ha]

/-- `SelectW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 94 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {n : ℕ} {nrm : Vec n → ℚ} {L : List (Vec n)} {f D : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpn : ∀ t' (ht : t' < L.length), RatAt w x.mem (x.mem (x.regs (g pn) + t')) (nrm L[t']) f)
    (hpnf : x.regs (g pn) + L.length ≤ f) (hpl : VecListAt w x.mem (x.regs (g pl)) L.get f)
    (hD : ∀ v ∈ L, ratDigits w (nrm v) ≤ D) (hfit : Fits w (f + alloc L.length D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length D) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (L.filter (selP nrm L)).get (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + L.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pn) = x.regs (g pn) ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpn hpnf hpl hD hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SelectW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### The shortest shell and the squared minimum -/

namespace ShortestShellW

open Algorithm GramRealizeW RelevantW

variable {O : VoronoiOracle}

/-- The entries of the relevant vectors have height at most `r (hCB n H + H + 1) + 2`
(`ht_combF_apply_le`). -/
theorem ht_relevant_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {H : ℕ} (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (O : VoronoiOracle) {v : Vec n}
    (hv : v ∈ relevantF O G B (gramRealize (gramOf G B)).M) (j : Fin n) :
    ht (v j) ≤ B.length * (hCB n H + H + 1) + 2 := by
  rw [relevantF, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  exact ht_combF_apply_le hBH (fun i => (relevant_facts hG hB hGH hBH O hu).2.1 i) j

/-- The head of a nonempty list is its entry `0`. -/
theorem headD_eq_get {α : Type*} {S : List α} (d : α) (h : 0 < S.length) :
    S.headD d = S.get ⟨0, h⟩ := by
  cases S with
  | nil => simp at h
  | cons a S' => rfl

/-- The bound on the bits and digits of the entries of `G`, of the relevant vectors and of `0`. -/
abbrev βR (r n H : ℕ) : ℕ := 2 * (r * (hCB n H + H + 1) + 2 + H)

/-- The bank of `RelevantW` (registers `0, …, C.r + 159`). -/
def gS (C : VoronoiCode O) : Fin (C.r + 160) → Fin (C.r + 180) := Fin.castLE (by omega)
/-- The bank of `NormsW` (registers `0, …, 124`). -/
def gN (C : VoronoiCode O) : Fin 125 → Fin (C.r + 180) := Fin.castLE (by omega)
/-- The bank of `SelectW` (registers `0, …, 93`). -/
def gP (C : VoronoiCode O) : Fin 94 → Fin (C.r + 180) := Fin.castLE (by omega)
/-- The bank of `ZeroVecW` (registers `0, …, 9`). -/
def gZ (C : VoronoiCode O) : Fin 10 → Fin (C.r + 180) := Fin.castLE (by omega)
/-- The bank of `Form` (registers `0, …, 112`). -/
def gF (C : VoronoiCode O) : Fin 113 → Fin (C.r + 180) := Fin.castLE (by omega)
/-- Input: the address of the Gram matrix `G` (preserved). -/
def pg (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 160, by omega⟩
/-- Input: the address of the list `B` (preserved). -/
def pb (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 161, by omega⟩
/-- The radix (preserved). -/
def beta (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 162, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 163, by omega⟩
/-- The frontier. -/
def frontier (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 164, by omega⟩
/-- Output: the address of the list of relevant vectors. -/
def pL (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 165, by omega⟩
/-- The address of the array of norm pointers. -/
def pN (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 166, by omega⟩
/-- Output: the address of the shortest shell. -/
def resS (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 167, by omega⟩
/-- The address of the zero vector. -/
def pZ (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 168, by omega⟩
/-- Output: the address of the squared minimum. -/
def resQ (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 169, by omega⟩
/-- Constant one. -/
def one (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 170, by omega⟩
/-- Constant two. -/
def two (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 171, by omega⟩
/-- Constant zero. -/
def zero (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 172, by omega⟩
/-- The number of vectors of the shell. -/
def cnt (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 173, by omega⟩
/-- The address of the vector whose norm is the squared minimum. -/
def pu (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 174, by omega⟩
/-- Scratch. -/
def t (C : VoronoiCode O) : Fin (C.r + 180) := ⟨C.r + 175, by omega⟩

/-- The bank of `RelevantW` is injective. -/
theorem gS_injective (C : VoronoiCode O) : (gS C).Injective := Fin.castLE_injective _
/-- The bank of `NormsW` is injective. -/
theorem gN_injective (C : VoronoiCode O) : (gN C).Injective := Fin.castLE_injective _
/-- The bank of `SelectW` is injective. -/
theorem gP_injective (C : VoronoiCode O) : (gP C).Injective := Fin.castLE_injective _
/-- The bank of `ZeroVecW` is injective. -/
theorem gZ_injective (C : VoronoiCode O) : (gZ C).Injective := Fin.castLE_injective _
/-- The bank of `Form` is injective. -/
theorem gF_injective (C : VoronoiCode O) : (gF C).Injective := Fin.castLE_injective _

/-- The vector whose norm is the squared minimum: the first vector of the shell if there is one
(`0 < cnt`), else the zero vector at `pZ`. -/
def pick (C : VoronoiCode O) : Code .standard (C.r + 180) :=
  .branch (.lt (zero C) (cnt C))
    (.seq (.op (.const (two C) 2)) <| .seq (.op (.bin .add (t C) (resS C) (two C))) <|
      .op (.load (pu C) (t C)))
    (.op (.copy (pu C) (pZ C)))

/-- `pick`: `pu` points to the first vector of the shell, or to the zero vector. -/
theorem pick_exec (C : VoronoiCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 180))
    {c₀ ps pz : ℕ} (hzero : x.regs (zero C) = 0) (hcnt : x.regs (cnt C) = c₀)
    (hres : x.regs (resS C) = ps) (hpz : x.regs (pZ C) = pz) (hfit : Fits w (ps + 2)) :
    ∃ y, ExecWithin w (pick C) x y 4 ∧ y.mem = x.mem ∧
      y.regs (pu C) = (if 0 < c₀ then x.mem (ps + 2) else pz) ∧
      ∀ q : Fin (C.r + 180), q ≠ pu C → q ≠ t C → q ≠ two C → y.regs q = x.regs q := by
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold pick
  by_cases hc : 0 < c₀
  · wram_exec [hzero, hcnt, hres]
    refine ⟨by wram_simp, by wram_simp; rw [ite_eq_left hc], fun q h₁ h₂ h₃ => ?_⟩
    wram_simp
  · wram_exec [hzero, hcnt, hpz]
    refine ⟨by wram_simp, by wram_simp; rw [ite_eq_right hc], fun q h₁ h₂ h₃ => ?_⟩
    wram_simp

/-- **The shortest shell and the squared minimum** (Lemma 2, `relevantF`, `shortestShellF`,
`shellOf`, `sqMinF`): the relevant vectors (`RelevantW`), their `G`-norms (`NormsW`), the
vectors of least norm (`SelectW`), the zero vector (`ZeroVecW`), the first vector of the shell or
the zero vector (`pick`), and its `G`-norm (`Form`). -/
def program (C : VoronoiCode O) : Code .standard (C.r + 180) :=
  .seq (.op (.copy (gS C (RelevantW.pg C)) (pg C))) <|
  .seq (.op (.copy (gS C (RelevantW.pb C)) (pb C))) <|
  .seq (.op (.copy (gS C (RelevantW.beta C)) (beta C))) <|
  .seq (.op (.copy (gS C (RelevantW.half C)) (half C))) <|
  .seq (.op (.copy (gS C (RelevantW.frontier C)) (frontier C))) <|
  .seq ((RelevantW.program C).rename (gS C)) <|
  .seq (.op (.copy (pL C) (gS C (RelevantW.res C)))) <|
  .seq (.op (.copy (frontier C) (gS C (RelevantW.frontier C)))) <|
  .seq (.op (.copy (gN C NormsW.pg) (pg C))) <|
  .seq (.op (.copy (gN C NormsW.pl) (pL C))) <|
  .seq (.op (.copy (gN C NormsW.beta) (beta C))) <|
  .seq (.op (.copy (gN C NormsW.half) (half C))) <|
  .seq (.op (.copy (gN C NormsW.frontier) (frontier C))) <|
  .seq (NormsW.program.rename (gN C)) <|
  .seq (.op (.copy (pN C) (gN C NormsW.res))) <|
  .seq (.op (.copy (frontier C) (gN C NormsW.frontier))) <|
  .seq (.op (.copy (gP C SelectW.pn) (pN C))) <|
  .seq (.op (.copy (gP C SelectW.pl) (pL C))) <|
  .seq (.op (.copy (gP C SelectW.beta) (beta C))) <|
  .seq (.op (.copy (gP C SelectW.frontier) (frontier C))) <|
  .seq (SelectW.program.rename (gP C)) <|
  .seq (.op (.copy (resS C) (gP C SelectW.res))) <|
  .seq (.op (.copy (frontier C) (gP C SelectW.frontier))) <|
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (.bin .add (t C) (pL C) (one C))) <|
  .seq (.op (.load (gZ C ZeroVecW.len) (t C))) <|
  .seq (.op (.copy (gZ C ZeroVecW.frontier) (frontier C))) <|
  .seq (ZeroVecW.program.rename (gZ C)) <|
  .seq (.op (.copy (pZ C) (gZ C ZeroVecW.res))) <|
  .seq (.op (.copy (frontier C) (gZ C ZeroVecW.frontier))) <|
  .seq (.op (.const (zero C) 0)) <|
  .seq (.op (.load (cnt C) (resS C))) <|
  .seq (pick C) <|
  .seq (.op (.copy (gF C Form.pg) (pg C))) <|
  .seq (.op (.copy (gF C Form.px) (pu C))) <|
  .seq (.op (.copy (gF C Form.py) (pu C))) <|
  .seq (.op (.copy (gF C Form.beta) (beta C))) <|
  .seq (.op (.copy (gF C Form.half) (half C))) <|
  .seq (.op (.copy (gF C Form.frontier) (frontier C))) <|
  .seq (Form.program.rename (gF C)) <|
  .seq (.op (.copy (resQ C) (gF C Form.res))) <|
  .op (.copy (frontier C) (gF C Form.frontier))

/-- The instruction bound: that of `RelevantW` (the contract's bound at the actual call
argument plus `RelevantW.polyTime`), and polynomials in the number `K` of relevant vectors,
the dimension `n` and the bound `βR r n H` on the bits of the entries. -/
def time (C : VoronoiCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (H : ℕ) :
    ℕ :=
  RelevantW.time C G B H +
    NormsW.time (relevantF O G B (gramRealize (gramOf G B)).M).length n (βR B.length n H)
      (βR B.length n H) +
    SelectW.time (relevantF O G B (gramRealize (gramOf G B)).M).length
      (Proj.formDigits n (βR B.length n H)) +
    ZeroVecW.time n + Form.time n (βR B.length n H) (βR B.length n H) + 60

/-- The cells allocated at the frontier. -/
def alloc (C : VoronoiCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (H : ℕ) :
    ℕ :=
  RelevantW.alloc C G B H +
    (NormsW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length n (βR B.length n H)
      (βR B.length n H) +
    SelectW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length
      (Proj.formDigits n (βR B.length n H)) +
    ZeroVecW.alloc n + Form.alloc n (βR B.length n H) (βR B.length n H))

/-- The bank of `RelevantW` lies below `C.r + 160`. -/
theorem gS_val (C : VoronoiCode O) (i : Fin (C.r + 160)) : (gS C i : ℕ) < C.r + 160 := i.2
/-- The bank of `NormsW` lies below `125`. -/
theorem gN_val (C : VoronoiCode O) (i : Fin 125) : (gN C i : ℕ) < 125 := i.2
/-- The bank of `SelectW` lies below `94`. -/
theorem gP_val (C : VoronoiCode O) (i : Fin 94) : (gP C i : ℕ) < 94 := i.2
/-- The bank of `ZeroVecW` lies below `10`. -/
theorem gZ_val (C : VoronoiCode O) (i : Fin 10) : (gZ C i : ℕ) < 10 := i.2
/-- The bank of `Form` lies below `113`. -/
theorem gF_val (C : VoronoiCode O) (i : Fin 113) : (gF C i : ℕ) < 113 := i.2

set_option maxHeartbeats 8000000 in
/-- **The shortest shell and the squared minimum on the word RAM** (Lemma 2, `relevantF`,
`shortestShellF`, `shellOf`, `sqMinF`). For the cited program `C` of [MV13] (`VoronoiCode O`), a
positive definite Gram matrix `G` at `pg` (`MatAt`) and a linearly independent list `B` at `pb`
(`VecListAt`), below the frontier `f`, all entries of height at most `H`, the radix in `beta`,
`w / 2` in `half`, and the largest address `f + alloc C G B H` fitting a word, the program leaves
in `pL` the list `relevantF O G B M` of the relevant vectors, `M = (gramRealize (gramOf G B)).M`,
in `resS` the shortest shell `shellOf O G B` (the vectors of least `G`-norm, in the same order),
and in `resQ` the squared minimum `sqMinF O G B`, within `time C G B H` instructions. Memory below
`f`, the radix, `half`, `pg` and `pb` are unchanged. -/
theorem exec (C : VoronoiCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 180)) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)} {H f : ℕ} (hG : G.PosDef)
    (hB : LinearIndependent ℚ B.get) (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hbeta : x.regs (beta C) = radix w)
    (hhalf : x.regs (half C) = w / 2) (hf : x.regs (frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpb : VecListAt w x.mem (x.regs (pb C)) B.get f)
    (hfit : Fits w (f + alloc C G B H)) :
    ∃ y, ExecWithin w (program C) x y (time C G B H) ∧
      VecListAt w y.mem (y.regs (pL C)) (relevantF O G B (gramRealize (gramOf G B)).M).get
        (y.regs (frontier C)) ∧
      VecListAt w y.mem (y.regs (resS C)) (shellOf O G B).get (y.regs (frontier C)) ∧
      RatAt w y.mem (y.regs (resQ C)) (sqMinF O G B) (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C G B H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pb C) = x.regs (pb C) := by
  -- the sizes
  have hLb : ∀ v ∈ relevantF O G B (gramRealize (gramOf G B)).M, ∀ i,
      ratBits (v i) ≤ βR B.length n H := fun v hv i =>
    (ratBits_le_two_mul_ht _).trans (by
      have := ht_relevant_le hG hB hGH hBH O hv i; unfold βR; omega)
  have hLd : ∀ v ∈ relevantF O G B (gramRealize (gramOf G B)).M, ∀ i,
      ratDigits w (v i) ≤ βR B.length n H := fun v hv i =>
    (ratDigits_le_ratBits hw _).trans (hLb v hv i)
  have hGb : ∀ i j, ratBits (G i j) ≤ βR B.length n H := fun i j =>
    (ratBits_le_two_mul_ht _).trans (by have := hGH i j; unfold βR; omega)
  have hGd : ∀ i j, ratDigits w (G i j) ≤ βR B.length n H := fun i j =>
    (ratDigits_le_ratBits hw _).trans (hGb i j)
  have hND : ∀ v ∈ relevantF O G B (gramRealize (gramOf G B)).M,
      ratDigits w (form G v v) ≤ Proj.formDigits n (βR B.length n H) := fun v hv =>
    (Proj.sizes_form hw hGb hGd (hLb v hv) (hLd v hv) (hLb v hv) (hLd v hv)).2
  have hu₀ : ∀ i, ratBits (((shellOf O G B).headD 0) i) ≤ βR B.length n H ∧
      ratDigits w (((shellOf O G B).headD 0) i) ≤ βR B.length n H := by
    intro i
    match hS : shellOf O G B with
    | [] =>
      obtain ⟨h₁, h₂⟩ := Proj.sizes_zero hw
      simp only [List.headD_nil, Pi.zero_apply]
      exact ⟨by rw [h₁]; unfold βR; omega, by rw [h₂]; unfold βR; omega⟩
    | a :: S' =>
      have ha : a ∈ relevantF O G B (gramRealize (gramOf G B)).M := by
        have h₀ : a ∈ shortestShellF O G B (gramRealize (gramOf G B)).M := by
          show a ∈ shellOf O G B
          rw [hS]; exact List.mem_cons_self
        exact (mem_shortestShellF.1 h₀).1
      simp only [List.headD_cons]
      exact ⟨hLb a ha i, hLd a ha i⟩
  -- the registers
  have hpa : alloc C G B H = RelevantW.alloc C G B H +
      (NormsW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length n (βR B.length n H)
        (βR B.length n H) +
      SelectW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length
        (Proj.formDigits n (βR B.length n H)) +
      ZeroVecW.alloc n + Form.alloc n (βR B.length n H) (βR B.length n H)) := rfl
  have hfits : ∀ v, v ≤ f + alloc C G B H → Fits w v := fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfits _ (by omega)
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  rw [hPG] at hpg ⊢
  rw [hPB] at hpb ⊢
  have sS : ∀ (i : Fin (C.r + 160)) (q : Fin (C.r + 180)), C.r + 160 ≤ (q : ℕ) → gS C i ≠ q :=
    fun i q hq h => by have := gS_val C i; rw [h] at this; omega
  have sN : ∀ (i : Fin 125) (q : Fin (C.r + 180)), C.r + 160 ≤ (q : ℕ) → gN C i ≠ q :=
    fun i q hq h => by have := gN_val C i; rw [h] at this; omega
  have sP : ∀ (i : Fin 94) (q : Fin (C.r + 180)), C.r + 160 ≤ (q : ℕ) → gP C i ≠ q :=
    fun i q hq h => by have := gP_val C i; rw [h] at this; omega
  have sZ : ∀ (i : Fin 10) (q : Fin (C.r + 180)), C.r + 160 ≤ (q : ℕ) → gZ C i ≠ q :=
    fun i q hq h => by have := gZ_val C i; rw [h] at this; omega
  have sF : ∀ (i : Fin 113) (q : Fin (C.r + 180)), C.r + 160 ≤ (q : ℕ) → gF C i ≠ q :=
    fun i q hq h => by have := gF_val C i; rw [h] at this; omega
  have v₁ : ((RelevantW.pg C : Fin (C.r + 160)) : ℕ) = C.r + 144 := rfl
  have v₂ : ((RelevantW.pb C : Fin (C.r + 160)) : ℕ) = C.r + 145 := rfl
  have v₃ : ((RelevantW.beta C : Fin (C.r + 160)) : ℕ) = C.r + 146 := rfl
  have v₄ : ((RelevantW.half C : Fin (C.r + 160)) : ℕ) = C.r + 147 := rfl
  have v₅ : ((RelevantW.frontier C : Fin (C.r + 160)) : ℕ) = C.r + 148 := rfl
  have v₆ : ((RelevantW.res C : Fin (C.r + 160)) : ℕ) = C.r + 149 := rfl
  unfold program
  wram_exec [hPG, hPB, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the relevant vectors
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gS C (RelevantW.pg C)) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (gS C (RelevantW.pb C)) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (gS C (RelevantW.beta C)) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (gS C (RelevantW.half C)) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (gS C (RelevantW.frontier C)) = f := by subst hx₁; wram_simp
  wram_call (RelevantW.exec C hw (x₁.comap (gS C)) hG hB hGH hBH a₃ a₄ a₅
    (by show MatAt w x₁.mem (x₁.regs (gS C (RelevantW.pg C))) G f; rw [a₁, em₁]; exact hpg)
    (by show VecListAt w x₁.mem (x₁.regs (gS C (RelevantW.pb C))) B.get f
        rw [a₂, em₁]; exact hpb)
    (hfits _ (by rw [hpa]; omega)))
    renamed (gS_injective C) with y₁ ⟨⟨hVL₁, hF0₁, hF₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PL, hPLr⟩ : ∃ p, y₁.regs (gS C (RelevantW.res C)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (gS C (RelevantW.frontier C)) = F := ⟨_, rfl⟩
  rw [hPLr, hF₁r] at hVL₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (C.r + 180), C.r + 160 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sS j q hq
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have k₁pg : y₁.regs (pg C) = PG := by
    rw [hfr₁ _ (by simp [pg])]; subst hx₁; wram_simp [hPG]
  have k₁pb : y₁.regs (pb C) = PB := by
    rw [hfr₁ _ (by simp [pb])]; subst hx₁; wram_simp [hPB]
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hPLF : PL + 1 + (relevantF O G B (gramRealize (gramOf G B)).M).length < F₁ := hVL₁.1
  wram_exec [hPLr, hF₁r, k₁pg, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the norms
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gN C NormsW.pg) = PG := by subst hx₂; wram_simp
  have b₂ : x₂.regs (gN C NormsW.pl) = PL := by subst hx₂; wram_simp
  have b₃ : x₂.regs (gN C NormsW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (gN C NormsW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (gN C NormsW.frontier) = F₁ := by subst hx₂; wram_simp
  have hG₂ : MatAt w y₁.mem PG G F₁ :=
    RatVec.matAt_mono (hpg.mono_mem fun a ha => hmx₁ a ha) hF0₁
  wram_call (NormsW.exec hw (x₂.comap (gN C)) (G := G)
      (L := relevantF O G B (gramRealize (gramOf G B)).M) (β := βR B.length n H)
      (ℓ := βR B.length n H) b₃ b₄ b₅
      (by show MatAt w x₂.mem (x₂.regs (gN C NormsW.pg)) G F₁; rw [b₁, em₂]; exact hG₂)
      (by show VecListAt w x₂.mem (x₂.regs (gN C NormsW.pl)) _ F₁; rw [b₂, em₂]; exact hVL₁)
      hGb hGd hLb hLd (hfits _ (by rw [hpa]; omega)))
    renamed (gN_injective C) with y₂ ⟨⟨hres₂, hN₂, hF0₂, hF₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F, y₂.regs (gN C NormsW.frontier) = F := ⟨_, rfl⟩
  rw [hF₂r] at hN₂ hF0₂ hF₂
  have hres₂' : y₂.regs (gN C NormsW.res) = F₁ := hres₂
  have hfr₂ : ∀ q : Fin (C.r + 180), C.r + 160 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sN j q hq
  have k₂beta : y₂.regs (beta C) = radix w := by
    rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
  have k₂half : y₂.regs (half C) = w / 2 := by
    rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
  have k₂pg : y₂.regs (pg C) = PG := by
    rw [hfr₂ _ (by simp [pg])]; subst hx₂; wram_simp [k₁pg]
  have k₂pb : y₂.regs (pb C) = PB := by
    rw [hfr₂ _ (by simp [pb])]; subst hx₂; wram_simp [k₁pb]
  have k₂pL : y₂.regs (pL C) = PL := by
    rw [hfr₂ _ (by simp [pL])]; subst hx₂; wram_simp [hPLr]
  have hm₂₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hVL₂ : VecListAt w y₂.mem PL (relevantF O G B (gramRealize (gramOf G B)).M).get F₂ :=
    Proj.vecListAt_mono (hVL₁.mono_mem hm₂₁) (by omega)
  wram_exec [hres₂', hF₂r, k₂pL, k₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  -- 3. the vectors of least norm
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (gP C SelectW.pn) = F₁ := by subst hx₃; wram_simp
  have c₂ : x₃.regs (gP C SelectW.pl) = PL := by subst hx₃; wram_simp
  have c₃ : x₃.regs (gP C SelectW.beta) = radix w := by subst hx₃; wram_simp
  have c₄ : x₃.regs (gP C SelectW.frontier) = F₂ := by subst hx₃; wram_simp
  wram_call (SelectW.exec hw (x₃.comap (gP C)) (nrm := fun v => form G v v)
      (L := relevantF O G B (gramRealize (gramOf G B)).M)
      (D := Proj.formDigits n (βR B.length n H)) c₃ c₄
      (fun t' ht => by
        show RatAt w x₃.mem (x₃.mem (x₃.regs (gP C SelectW.pn) + t')) _ F₂
        rw [c₁, em₃]; exact (hN₂ t' ht).2)
      (by show x₃.regs (gP C SelectW.pn) + _ ≤ F₂; rw [c₁]; omega)
      (by show VecListAt w x₃.mem (x₃.regs (gP C SelectW.pl)) _ F₂; rw [c₂, em₃]; exact hVL₂)
      hND (hfits _ (by rw [hpa]; omega)))
    renamed (gP_injective C) with y₃ ⟨⟨hres₃, hS₃, hF₃, hmem₃, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃r⟩ : ∃ F, y₃.regs (gP C SelectW.frontier) = F := ⟨_, rfl⟩
  rw [hF₃r] at hS₃ hF₃
  have hres₃' : y₃.regs (gP C SelectW.res) = F₂ := hres₃
  have hfr₃ : ∀ q : Fin (C.r + 180), C.r + 160 ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => sP j q hq
  have k₃beta : y₃.regs (beta C) = radix w := by
    rw [hfr₃ _ (by simp [beta])]; subst hx₃; wram_simp [k₂beta]
  have k₃half : y₃.regs (half C) = w / 2 := by
    rw [hfr₃ _ (by simp [half])]; subst hx₃; wram_simp [k₂half]
  have k₃pg : y₃.regs (pg C) = PG := by
    rw [hfr₃ _ (by simp [pg])]; subst hx₃; wram_simp [k₂pg]
  have k₃pb : y₃.regs (pb C) = PB := by
    rw [hfr₃ _ (by simp [pb])]; subst hx₃; wram_simp [k₂pb]
  have k₃pL : y₃.regs (pL C) = PL := by
    rw [hfr₃ _ (by simp [pL])]; subst hx₃; wram_simp [k₂pL]
  have hm₃₂ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have hdim : y₃.mem (PL + 1) = n := by
    rw [hm₃₂ _ (by omega), hm₂₁ _ (by omega)]; exact hVL₁.2.2.1
  have hfPL : Fits w (PL + 1) := hfits _ (by rw [hpa]; omega)
  have hSa : SelectW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length
      (Proj.formDigits n (βR B.length n H)) =
      (relevantF O G B (gramRealize (gramOf G B)).M).length + 2 +
        RatCmp.alloc (2 * Proj.formDigits n (βR B.length n H)) := rfl
  wram_exec [hres₃', hF₃r, k₃pL, hdim]
  refine WP.name fun x₄ hx₄ => ?_
  -- 4. the zero vector
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (gZ C ZeroVecW.len) = n := by subst hx₄; wram_simp
  have d₂ : x₄.regs (gZ C ZeroVecW.frontier) = F₃ := by subst hx₄; wram_simp
  wram_call (ZeroVecW.exec hw (x₄.comap (gZ C)) d₁ d₂ (hfits _ (by rw [hpa]; omega)))
    renamed (gZ_injective C) with y₄ ⟨⟨hres₄, hZ₄, hF₄, hmem₄, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄r⟩ : ∃ F, y₄.regs (gZ C ZeroVecW.frontier) = F := ⟨_, rfl⟩
  rw [hF₄r] at hZ₄ hF₄
  have hres₄' : y₄.regs (gZ C ZeroVecW.res) = F₃ := hres₄
  have hfr₄ : ∀ q : Fin (C.r + 180), C.r + 160 ≤ (q : ℕ) → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => sZ j q hq
  have k₄beta : y₄.regs (beta C) = radix w := by
    rw [hfr₄ _ (by simp [beta])]; subst hx₄; wram_simp [k₃beta]
  have k₄half : y₄.regs (half C) = w / 2 := by
    rw [hfr₄ _ (by simp [half])]; subst hx₄; wram_simp [k₃half]
  have k₄pg : y₄.regs (pg C) = PG := by
    rw [hfr₄ _ (by simp [pg])]; subst hx₄; wram_simp [k₃pg]
  have k₄pb : y₄.regs (pb C) = PB := by
    rw [hfr₄ _ (by simp [pb])]; subst hx₄; wram_simp [k₃pb]
  have k₄pL : y₄.regs (pL C) = PL := by
    rw [hfr₄ _ (by simp [pL])]; subst hx₄; wram_simp [k₃pL]
  have k₄S : y₄.regs (resS C) = F₂ := by
    rw [hfr₄ _ (by simp [resS])]; subst hx₄; wram_simp [hres₃']
  have hm₄₃ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have hcnt : y₄.mem F₂ = ((relevantF O G B (gramRealize (gramOf G B)).M).filter
      (SelectW.selP (fun v => form G v v) (relevantF O G B (gramRealize (gramOf G B)).M))).length :=
    by rw [hm₄₃ _ (by have := hS₃.1; omega)]; exact hS₃.2.1
  wram_exec [hres₄', hF₄r, k₄S, hcnt]
  refine WP.name fun x₅ hx₅ => ?_
  -- 5. the first vector of the shell, or the zero vector
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have e₁ : x₅.regs (zero C) = 0 := by subst hx₅; wram_simp
  have e₂ : x₅.regs (cnt C) = ((relevantF O G B (gramRealize (gramOf G B)).M).filter
      (SelectW.selP (fun v => form G v v) (relevantF O G B (gramRealize (gramOf G B)).M))).length :=
    by subst hx₅; wram_simp
  have e₃ : x₅.regs (resS C) = F₂ := by subst hx₅; wram_simp [k₄S]
  have e₄ : x₅.regs (pZ C) = F₃ := by subst hx₅; wram_simp
  have hfF₂ : Fits w (F₂ + 2) := hfits _ (by rw [hpa]; omega)
  wram_call (pick_exec C hw x₅ e₁ e₂ e₃ e₄ hfF₂) with y₅ ⟨hm₅, hpu₅, hregs₅⟩
  have k₅ : ∀ q : Fin (C.r + 180), q ≠ pu C → q ≠ t C → q ≠ two C → y₅.regs q = x₅.regs q :=
    hregs₅
  have y₅pg : y₅.regs (pg C) = PG := by
    rw [k₅ _ (by simp [pg, pu]) (by simp [pg, t]) (by simp [pg, two])]
    subst hx₅; wram_simp [k₄pg]
  have y₅pb : y₅.regs (pb C) = PB := by
    rw [k₅ _ (by simp [pb, pu]) (by simp [pb, t]) (by simp [pb, two])]
    subst hx₅; wram_simp [k₄pb]
  have y₅beta : y₅.regs (beta C) = radix w := by
    rw [k₅ _ (by simp [beta, pu]) (by simp [beta, t]) (by simp [beta, two])]
    subst hx₅; wram_simp [k₄beta]
  have y₅half : y₅.regs (half C) = w / 2 := by
    rw [k₅ _ (by simp [half, pu]) (by simp [half, t]) (by simp [half, two])]
    subst hx₅; wram_simp [k₄half]
  have y₅fr : y₅.regs (frontier C) = F₄ := by
    rw [k₅ _ (by simp [frontier, pu]) (by simp [frontier, t]) (by simp [frontier, two])]
    subst hx₅; wram_simp
  have y₅pL : y₅.regs (pL C) = PL := by
    rw [k₅ _ (by simp [pL, pu]) (by simp [pL, t]) (by simp [pL, two])]
    subst hx₅; wram_simp [k₄pL]
  have y₅S : y₅.regs (resS C) = F₂ := by
    rw [k₅ _ (by simp [resS, pu]) (by simp [resS, t]) (by simp [resS, two])]; exact e₃
  have hSdef : shellOf O G B = (relevantF O G B (gramRealize (gramOf G B)).M).filter
      (SelectW.selP (fun v => form G v v) (relevantF O G B (gramRealize (gramOf G B)).M)) := rfl
  have hu : VecAt w y₅.mem (y₅.regs (pu C)) ((shellOf O G B).headD 0) F₄ := by
    rw [hpu₅, hm₅, em₅]
    by_cases hc : 0 < ((relevantF O G B (gramRealize (gramOf G B)).M).filter
        (SelectW.selP (fun v => form G v v) (relevantF O G B (gramRealize (gramOf G B)).M))).length
    · rw [ite_eq_left hc]
      have h₀ := hS₃.2.2.2 ⟨0, hc⟩
      simp only [Nat.add_zero] at h₀
      rw [hm₄₃ _ (by have := hS₃.1; omega), hSdef, headD_eq_get 0 hc]
      exact (h₀.mono_mem hm₄₃).mono (by omega)
    · rw [ite_eq_right hc]
      have hnil : (relevantF O G B (gramRealize (gramOf G B)).M).filter
          (SelectW.selP (fun v => form G v v) (relevantF O G B (gramRealize (gramOf G B)).M)) =
          [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hSdef, hnil]
      exact hZ₄
  have hmx₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [hm₅, em₅, hm₄₃ a (by omega), hm₃₂ a (by omega), hm₂₁ a (by omega), hmx₁ a ha]
  have hG₆ : MatAt w y₅.mem PG G F₄ := RatVec.matAt_mono (hpg.mono_mem hmx₅) (by omega)
  wram_exec [y₅pg, y₅beta, y₅half, y₅fr]
  refine WP.name fun x₆ hx₆ => ?_
  -- 6. the squared minimum
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  have f₁ : x₆.regs (gF C Form.pg) = PG := by subst hx₆; wram_simp
  have f₂ : x₆.regs (gF C Form.px) = y₅.regs (pu C) := by subst hx₆; wram_simp
  have f₃ : x₆.regs (gF C Form.py) = y₅.regs (pu C) := by subst hx₆; wram_simp
  have f₄ : x₆.regs (gF C Form.beta) = radix w := by subst hx₆; wram_simp
  have f₅ : x₆.regs (gF C Form.half) = w / 2 := by subst hx₆; wram_simp
  have f₆ : x₆.regs (gF C Form.frontier) = F₄ := by subst hx₆; wram_simp
  wram_call (Form.exec hw (x₆.comap (gF C)) (G := G) (u := (shellOf O G B).headD 0)
      (v := (shellOf O G B).headD 0) (f := F₄) (β := βR B.length n H) (ℓ := βR B.length n H)
      f₄ f₅ f₆
      (by show MatAt w x₆.mem (x₆.regs (gF C Form.pg)) G F₄; rw [f₁, em₆]; exact hG₆)
      (by show VecAt w x₆.mem (x₆.regs (gF C Form.px)) _ F₄; rw [f₂, em₆]; exact hu)
      (by show VecAt w x₆.mem (x₆.regs (gF C Form.py)) _ F₄; rw [f₃, em₆]; exact hu)
      hGb hGd (fun i => (hu₀ i).1) (fun i => (hu₀ i).2) (fun i => (hu₀ i).1)
      (fun i => (hu₀ i).2) (hfits _ (by rw [hpa]; omega)))
    renamed (gF_injective C) with y₆ ⟨⟨hres₆, hQ₆, -, -, hF₆, hmem₆, -, -, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆r⟩ : ∃ F, y₆.regs (gF C Form.frontier) = F := ⟨_, rfl⟩
  rw [hF₆r] at hQ₆ hF₆
  have hres₆' : y₆.regs (gF C Form.res) = F₄ := hres₆
  have hFF₆ : F₄ + 1 < F₆ := hQ₆.1
  have hfr₆ : ∀ q : Fin (C.r + 180), C.r + 160 ≤ (q : ℕ) → y₆.regs q = x₆.regs q :=
    fun q hq => hout₆ q fun j => sF j q hq
  have k₆beta : y₆.regs (beta C) = radix w := by
    rw [hfr₆ _ (by simp [beta])]; subst hx₆; wram_simp [y₅beta]
  have k₆half : y₆.regs (half C) = w / 2 := by
    rw [hfr₆ _ (by simp [half])]; subst hx₆; wram_simp [y₅half]
  have k₆pg : y₆.regs (pg C) = PG := by
    rw [hfr₆ _ (by simp [pg])]; subst hx₆; wram_simp [y₅pg]
  have k₆pb : y₆.regs (pb C) = PB := by
    rw [hfr₆ _ (by simp [pb])]; subst hx₆; wram_simp [y₅pb]
  have k₆pL : y₆.regs (pL C) = PL := by
    rw [hfr₆ _ (by simp [pL])]; subst hx₆; wram_simp [y₅pL]
  have k₆S : y₆.regs (resS C) = F₂ := by
    rw [hfr₆ _ (by simp [resS])]; subst hx₆; wram_simp [y₅S]
  have hm₆₅ : ∀ a < F₄, y₆.mem a = y₅.mem a := fun a ha => by rw [hmem₆ a ha, em₆]
  have hm₆₃ : ∀ a < F₃, y₆.mem a = y₃.mem a := fun a ha => by
    rw [hm₆₅ a (by omega), hm₅, em₅, hm₄₃ a ha]
  wram_exec [hres₆', hF₆r]
  refine ⟨by unfold time; omega, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; rw [hpa]; omega, fun a ha => ?_, by wram_simp [k₆beta],
    by wram_simp [k₆half], by wram_simp [k₆pg], by wram_simp [k₆pb]⟩
  · wram_simp
    rw [k₆pL]
    refine Proj.vecListAt_mono (hVL₂.mono_mem fun a ha => ?_) (by omega)
    rw [hm₆₃ a (by omega), hm₃₂ a ha]
  · wram_simp
    rw [k₆S, hSdef]
    exact Proj.vecListAt_mono (hS₃.mono_mem hm₆₃) (by omega)
  · wram_simp
    exact hQ₆
  · wram_simp
    rw [hm₆₅ a (by omega), hmx₅ a ha]

/-- `ShortestShellW.exec` on renamed registers. -/
theorem exec_rename (C : VoronoiCode O) {rr w : ℕ} (g : Fin (C.r + 180) → Fin rr)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data rr) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B : List (Vec n)} {H f : ℕ} (hG : G.PosDef) (hB : LinearIndependent ℚ B.get)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hpg : MatAt w x.mem (x.regs (g (pg C))) G f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) B.get f) (hfit : Fits w (f + alloc C G B H)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C G B H) ∧
      VecListAt w y.mem (y.regs (g (pL C))) (relevantF O G B (gramRealize (gramOf G B)).M).get
        (y.regs (g (frontier C))) ∧
      VecListAt w y.mem (y.regs (g (resS C))) (shellOf O G B).get (y.regs (g (frontier C))) ∧
      RatAt w y.mem (y.regs (g (resQ C))) (sqMinF O G B) (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C G B H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pb C)) = x.regs (g (pb C)) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hG hB hGH hBH hbeta hhalf hf hpg hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- **The closed-form instruction bound**: the number of relevant vectors replaced by
`2 (2^r - 1)` and the number of columns of the realization by `NB r (HQ n H)`, so that the bound
is the contract's bound at the actual call argument plus an explicit function of `n`,
`r = B.length`, `2^r` and `H`. -/
theorem time_le_bound (C : VoronoiCode O) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (hG : G.PosDef) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    time C G B H ≤ callBound C G B +
      polyTime n B.length (NB B.length (HQ n H)) (2 * (2 ^ B.length - 1)) H +
      NormsW.time (2 * (2 ^ B.length - 1)) n (βR B.length n H) (βR B.length n H) +
      SelectW.time (2 * (2 ^ B.length - 1)) (Proj.formDigits n (βR B.length n H)) +
      ZeroVecW.time n + Form.time n (βR B.length n H) (βR B.length n H) + 60 := by
  have hK : (relevantF O G B (gramRealize (gramOf G B)).M).length ≤ 2 * (2 ^ B.length - 1) := by
    rw [relevantF, List.length_map]; exact length_run_le hG hB O
  have h₁ := RelevantW.time_le_bound C hG hB hGH hBH
  have h₂ : NormsW.time (relevantF O G B (gramRealize (gramOf G B)).M).length n
      (βR B.length n H) (βR B.length n H) ≤
      NormsW.time (2 * (2 ^ B.length - 1)) n (βR B.length n H) (βR B.length n H) := by
    unfold NormsW.time; gcongr
  have h₃ : SelectW.time (relevantF O G B (gramRealize (gramOf G B)).M).length
      (Proj.formDigits n (βR B.length n H)) ≤
      SelectW.time (2 * (2 ^ B.length - 1)) (Proj.formDigits n (βR B.length n H)) := by
    unfold SelectW.time SelectW.outerTime; gcongr
  unfold time; omega

/-- **The closed-form allocation bound**, as `time_le_bound`. -/
theorem alloc_le_bound (C : VoronoiCode O) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (hG : G.PosDef) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    alloc C G B H ≤ callBound C G B +
      polyAlloc n B.length (NB B.length (HQ n H)) (2 * (2 ^ B.length - 1)) H +
      (NormsW.alloc (2 * (2 ^ B.length - 1)) n (βR B.length n H) (βR B.length n H) +
      SelectW.alloc (2 * (2 ^ B.length - 1)) (Proj.formDigits n (βR B.length n H)) +
      ZeroVecW.alloc n + Form.alloc n (βR B.length n H) (βR B.length n H)) := by
  have hK : (relevantF O G B (gramRealize (gramOf G B)).M).length ≤ 2 * (2 ^ B.length - 1) := by
    rw [relevantF, List.length_map]; exact length_run_le hG hB O
  have h₁ := RelevantW.alloc_le_bound C hG hB hGH hBH
  have h₂ : NormsW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length n
      (βR B.length n H) (βR B.length n H) ≤
      NormsW.alloc (2 * (2 ^ B.length - 1)) n (βR B.length n H) (βR B.length n H) := by
    unfold NormsW.alloc; gcongr
  have h₃ : SelectW.alloc (relevantF O G B (gramRealize (gramOf G B)).M).length
      (Proj.formDigits n (βR B.length n H)) ≤
      SelectW.alloc (2 * (2 ^ B.length - 1)) (Proj.formDigits n (βR B.length n H)) := by
    unfold SelectW.alloc; omega
  unfold alloc; omega

end ShortestShellW

end SingleExponentialLIP.WordRAM
