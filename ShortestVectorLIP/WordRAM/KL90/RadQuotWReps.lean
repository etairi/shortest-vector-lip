import ShortestVectorLIP.WordRAM.KL90.SocleWCodes
import ShortestVectorLIP.WordRAM.KL90.RadImagesCode
import ShortestVectorLIP.Algorithm.KL90.RadQuotSpec

/-!
# [KL90] stage W9 on the word RAM: Level-F facts and records of RadQ

RadQ (`Algorithm/KL90/RadQuot.lean`: P16(i) of [KL90] for an arbitrary normal subgroup `K`) runs on
the generic word-RAM driver `WordRAM/Machine/GDriver.lean` as the coroutine `radCo O sf`. This file
proves the Level-F facts the word-RAM programs need and fixes the memory representations of the
requests, answers and suspended states of `radCo`. No result of the paper is proved here.

## Level F

* `radQ_kernelGens_nil_left`: `kernelGens O [] T = []` (the pointwise stabilizer chain of the empty
  generator list has no generators).
* **`radQuot_nil`**: `radQuot O sf [] gK = []` in every degree. An empty `PermListAt` records no
  degree, so the top-level program answers `[]` at once when `G` has no generators, and reads the
  degree from the first generator of `G` otherwise.
* `radQ_tableF_singleton`: the conjugates of a list by one element (`TableW` in mode `0` with `X = [c]`).
* `radQ_find?_range_succ`: the search over `0, …, j` from the search over `0, …, j - 1` (the find loop
  of `factIdx`).

## Representations (for the generic driver)

* requests `RadReqAt`: the record `[→S, →K]` of two generator lists (`PermListAt`);
* answers: `PermListAt` (`solReqRep D`); the environment: one cell holding the degree `D`
  (`solEnvRep D`);
* suspended states `RadStateAt`: the record `[→S, →T, →C, →Cπ]`;
* `radRep D : GCoRep (L × L) L` for `L = List (Perm (Fin D))`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F: empty generator lists -/

section Empty

variable (O : MembershipOracle) {n m : ℕ}

/-- No Schreier generators for the empty generator list. -/
theorem radQ_schreierGens_nil_left (L : List (Fin n × SLP)) :
    PermGroup.schreierGens ([] : List (Equiv.Perm (Fin n))) L = [] := by
  simp [PermGroup.schreierGens]

/-- A stabilizer chain without generators stays without generators. -/
theorem radQ_gens_foldl_pstabStep_nil :
    ∀ (βs : List (Fin n)) (st : PermGroup.ChainState n), st.gens = [] →
      (βs.foldl (PermGroup.pstabStep O) st).gens = []
  | [], _, h => h
  | β :: βs, st, h => by
    rw [List.foldl_cons]
    refine radQ_gens_foldl_pstabStep_nil βs _ ?_
    have hp : st.perms = [] := by rw [PermGroup.ChainState.perms, h, List.map_nil]
    unfold PermGroup.pstabStep
    rw [hp, PermGroup.schreier, radQ_schreierGens_nil_left]
    rfl

/-- **`kernelGens` of the empty generator list** is empty. -/
theorem radQ_kernelGens_nil_left (T : List (Equiv.Perm (Fin m))) :
    kernelGens O ([] : List (Equiv.Perm (Fin n))) T = [] := by
  have h : pairGens ([] : List (Equiv.Perm (Fin n))) T = [] := by
    simp [pairGens]
  rw [kernelGens, homStab, h, PermGroup.pstab]
  have h2 : (PermGroup.pstabChain O ([] : List (Equiv.Perm (Fin (n + m))))
      ((List.finRange m).map (Fin.natAdd n))).gens = [] :=
    radQ_gens_foldl_pstabStep_nil O _ _ rfl
  simp only [h2, List.map_nil]

/-- `slpMap` from the empty generator list sends everything to `1`. -/
theorem radQ_slpMap_nil_nil (x : Equiv.Perm (Fin n)) :
    slpMap O ([] : List (Equiv.Perm (Fin n))) ([] : List (Equiv.Perm (Fin n))) x = 1 := by
  unfold slpMap
  cases h : O.run [] x with
  | none => rfl
  | some p =>
    have he := O.eval_run [] x p h
    have hm : x ∈ Subgroup.closure {y | y ∈ ([] : List (Equiv.Perm (Fin n)))} := by
      by_contra hc
      rw [← O.run_eq_none] at hc
      rw [hc] at h
      cases h
    have h1 : x = 1 := by
      have : Subgroup.closure {y | y ∈ ([] : List (Equiv.Perm (Fin n)))} = ⊥ := by
        simp
      rw [this, Subgroup.mem_bot] at hm
      exact hm
    show SLP.eval [] p = 1
    rw [he, h1]

/-- The radical chain of the empty generator list is empty. -/
theorem radQ_radImages_nil : radImages O ([] : List (Equiv.Perm (Fin n))) = [] :=
  List.eq_nil_of_length_eq_zero (length_radImages (O := O) [])

variable (sf : SocleFactorsFn)

/-- One level of RadQ on a group without generators returns `[]`. -/
theorem radQStep_nil (f : List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n)) →
    List (Equiv.Perm (Fin n))) (K : List (Equiv.Perm (Fin n))) :
    radQStep O sf f ([], K) = [] := by
  have ht : trivB (radPsiK O ([] : List (Equiv.Perm (Fin n))) K) = true := by
    unfold trivB radPsiK
    rw [radQ_radImages_nil, List.all_eq_true]
    intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    rw [radQ_slpMap_nil_nil]
    exact decide_eq_true rfl
  unfold radQStep
  rw [ite_eq_left ht]
  exact radQ_kernelGens_nil_left O _

/-- **RadQ on a group without generators** returns `[]`, for every `K`: the answer of
`QuotientSolvableRadicalOracle` does not depend on the (unrecorded) degree. -/
theorem radQuot_nil (gK : List (Equiv.Perm (Fin n))) :
    radQuot O sf ([] : List (Equiv.Perm (Fin n))) gK = [] := by
  unfold radQuot radQ
  rw [GMachine.fuelRec_succ, List.map_nil, radQStep_nil, preimageGens, List.map_nil,
    List.nil_append, radQ_kernelGens_nil_left]

end Empty

/-! ### Level F: conjugates and searches -/

section Search

variable {n : ℕ}

/-- **The conjugates of a list by one element** are the table of mode `0` on `[c]`. -/
theorem radQ_tableF_singleton (c : Equiv.Perm (Fin n)) (L : List (Equiv.Perm (Fin n))) :
    tableF 0 [c] L = L.map fun t => c * t * c⁻¹ := by
  simp [tableF]

/-- **The search over `0, …, j`** from the search over `0, …, j - 1`. -/
theorem radQ_find?_range_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).find? p = ((List.range j).find? p).or (if p j then some j else none) := by
  rw [List.range_succ, List.find?_append]
  cases (List.range j).find? p with
  | some a => rfl
  | none =>
    by_cases h : p j
    · simp [h]
    · simp [h]

end Search

/-! ### Representations -/

section Reps

variable (D : ℕ)

/-- **A request of RadQ** at `p`: the record `[→S, →K]` of two generator lists, all below `f`. -/
def RadReqAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ)
    (r : List (Equiv.Perm (Fin D)) × List (Equiv.Perm (Fin D))) (f : ℕ) : Prop :=
  p + 1 < f ∧ PermListAt w m (m p) r.1 f ∧ PermListAt w m (m (p + 1)) r.2 f

/-- **A suspended state of RadQ** at `p`: the record `[→S, →T, →C, →Cπ]`, all below `f`. -/
def RadStateAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (st : RadState D) (f : ℕ) : Prop :=
  p + 3 < f ∧ PermListAt w m (m p) st.S f ∧ PermListAt w m (m (p + 1)) st.T f ∧
    PermListAt w m (m (p + 2)) st.C f ∧ PermListAt w m (m (p + 3)) st.Cπ f

/-- Requests as a memory representation. -/
def radReqRep : MemRep (List (Equiv.Perm (Fin D)) × List (Equiv.Perm (Fin D))) where
  At w m p r f := RadReqAt D w m p r f
  mono_mem h hm := ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.1.mono_mem hm,
    by rw [hm _ h.1]; exact h.2.2.mono_mem hm⟩
  mono h hf := ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.mono hf⟩

/-- Suspended states as a memory representation. -/
def radStateRep : MemRep (RadState D) where
  At w m p st f := RadStateAt D w m p st f
  mono_mem h hm := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, by rw [hm _ (by omega)]; exact h1.mono_mem hm,
      by rw [hm _ (by omega)]; exact h2.mono_mem hm, by rw [hm _ (by omega)]; exact h3.mono_mem hm,
      by rw [hm _ h0]; exact h4.mono_mem hm⟩
  mono h hf := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨by omega, h1.mono hf, h2.mono hf, h3.mono hf, h4.mono hf⟩

/-- **The representations of RadQ** for the generic driver: requests `[→S, →K]`, answers
`PermListAt`, the environment one cell holding `D`. -/
def radRep : GCoRep (List (Equiv.Perm (Fin D)) × List (Equiv.Perm (Fin D)))
    (List (Equiv.Perm (Fin D))) :=
  ⟨radReqRep D, solReqRep D, solEnvRep D⟩

end Reps

end ShortestVectorLIP.WordRAM.KL90W
