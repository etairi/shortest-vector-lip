import ShortestVectorLIP.Algorithm.KL90.RadicalChain
import ShortestVectorLIP.Algorithm.CitedOracles

/-!
# [KL90] stage F3: P16(i) and P6(i) against the oracle specifications

The results of `Algorithm/KL90/RadicalChain.lean`, stated with the predicates of
`Algorithm/CitedOracles.lean` (after the R′ restrictions of stage F0):

* `isSolvableRadicalMod_radicalGens`: `⟨radicalGens O gG⟩` is the solvable radical of `⟨gG⟩`
  (`IsSolvableRadicalMod ⊥`);
* `radicalGens_spec_bot`: the specification of `QuotientSolvableRadicalOracle` on the inputs with
  `⟨gK⟩ = ⊥`, the inputs of the paper's Lemma 9 ("Compute `R` by problem P16(i) of [KL90]",
  with `K = 1`). The specification for every `K` (stage S4) is not proved here;
* `centralizerModRad_oracle_spec` and `kl90CentralizerOracle`: **a `QuotientCentralizerOracle`**
  ([KL90, P6(i)] under the R′ hypothesis that `K` is the solvable radical of `G`), computable from
  any membership oracle `O`.
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

variable (O : MembershipOracle) {n : ℕ}

/-- **P16(i) for `K = 1`**: `⟨radicalGens O gG⟩` is the solvable radical of `⟨gG⟩`. -/
theorem isSolvableRadicalMod_radicalGens (gG : List (Perm (Fin n))) :
    IsSolvableRadicalMod ⊥ (closureList gG) (closureList (radicalGens O gG)) := by
  obtain ⟨h1, h2, h3, h4⟩ := radicalGens_spec (O := O) gG
  exact ⟨bot_le, ⟨h1, h2⟩, (isSolvableMod_bot_iff _).2 h3,
    fun M _ hM hMs => h4 M hM.1 hM.2 ((isSolvableMod_bot_iff M).1 hMs)⟩

/-- **The specification of `QuotientSolvableRadicalOracle` for `⟨gK⟩ = ⊥`** (the paper's input in
Lemma 9), met by `radicalGens O gG`. -/
theorem radicalGens_spec_bot (gG gK : List (Perm (Fin n))) (hK : closureList gK = ⊥) :
    IsSolvableRadicalMod (closureList gK) (closureList gG)
      (preimageClosure (radicalGens O gG) gK) := by
  rw [preimageClosure, hK, sup_bot_eq]
  exact isSolvableRadicalMod_radicalGens O gG

/-- **The specification of `QuotientCentralizerOracle`** ([KL90, P6(i)], R′: `K` the solvable
radical of `G`), met by `centralizerModRad O gG gA gB`. -/
theorem centralizerModRad_oracle_spec (gG gK gA gB : List (Perm (Fin n)))
    (_hK : NormalIn (closureList gK) (closureList gG)) (hA : closureList gA ≤ closureList gG)
    (hB : closureList gB ≤ closureList gG)
    (hn : Normalizes (preimageClosure gA gK) (preimageClosure gB gK))
    (hrad : IsSolvableRadicalMod ⊥ (closureList gG) (closureList gK)) (x : Perm (Fin n)) :
    x ∈ preimageClosure (centralizerModRad O gG gA gB) gK ↔
      x ∈ preimageClosure gA gK ∧ CentralizesMod (closureList gK) x (preimageClosure gB gK) := by
  obtain ⟨-, ⟨hKG, hKn⟩, hKs, hKmax⟩ := hrad
  exact centralizerModRad_spec hKG hKn ((isSolvableMod_bot_iff _).1 hKs)
    (fun M hM hMn hMs => hKmax M bot_le ⟨hM, hMn⟩ ((isSolvableMod_bot_iff M).2 hMs)) hA hB hn x

/-- **A `QuotientCentralizerOracle` from any membership oracle** (P6(i) implemented for
`K = Rad G`; the generators of `K` are not read). -/
def kl90CentralizerOracle : QuotientCentralizerOracle where
  run := fun gG _ gA gB => centralizerModRad O gG gA gB
  spec := fun gG gK gA gB hK hA hB hn hrad x =>
    centralizerModRad_oracle_spec O gG gK gA gB hK hA hB hn hrad x

end ShortestVectorLIP.Algorithm.KL90
