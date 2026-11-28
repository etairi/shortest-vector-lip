import SingleExponentialLIP.WordRAM.Linear.HalvingTools3
import SingleExponentialLIP.WordRAM.Linear.HalvingTools2
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer
import SingleExponentialLIP.WordRAM.Groups.RemoveRadical
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter3

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 4: orbit stabilizers by index encoding

Lemma 16 of the paper computes its subgroups as stabilizers of points in proved bounded orbits:
`stabF M gens act r x₀` of `Algorithm/HalvingTools.lean` runs the orbit search `actOrbit` of
`Algorithm/PairStabilizer.lean` in the group `⟨gens⟩ ⊆ GL_d(ℤ)`, takes its Schreier generators
`actSchreier`, and compresses them with `matPrune`. The orbit search on the word RAM
(`PairStabW.ActOrbitW`, with its Schreier phase `schExec`) runs over *permutation* generators. This
file runs it on an **index encoding** of the matrix generators: the generator with index `i < n`
becomes the transposition `(0 i)` of `Fin n` (`encGens n`), and a permutation `σ` acts on points as
the matrix generator with index `σ 0` (`encAct`; the identity when there is no such generator).
The search only ever applies generators of the list, so the encoded search lists and Schreier
programs are those of `stabF` (`ActAlike`, `actOrbit_alike`, `map_snd_actSchreier_alike`,
`stabF_fst_enc`, `stabF_snd_enc`), and the values of `stabF` are the programs evaluated on the
matrices. No numbered statement of the paper is proved here.

## Level F

* `ActAlike act act' S S'`: generator lists of the same length whose generators with the same index
  act alike; the rounds, orbit lists and productive rounds coincide, and so do the programs of the
  Schreier generators (`actOrbit_alike`, `actProductive_alike`, `map_snd_actSchreier_alike`).
* `encGens`, `encAct`, `actAlike_enc`; `stabF_fst_enc`, `stabF_snd_enc`; the hypotheses of the
  word-RAM search from those of `stabF_spec` (`fuel_enc`, `closed_enc`); program lengths
  (`progLen_orbit_enc`, `progLen_schreier_enc`, `length_schreier_enc`).
* **Uniform orbit heights** (Eq. (20) of Lemma 8 through `IntBoundW.natAbs_entry_le_of_isQIsometry`):
  every point of the orbit of a list of matrices under conjugation by `Q`-isometries has entries of
  at most `conjBits d (conjBits d β)` bits (`ratBits_conjAct_orbit`, `ratBits_conjAct_isometry`),
  and every point of the orbit of a list of vectors at most `4 β d + 3` bits
  (`ratBits_vecAct_orbit`, `ratBits_vecAct_isometry`).

## Programs

Every program depends only on the cited codes (`ActCode`, `EqvCode`, `MembershipCode`), never on
instance data; costs follow the length `ℓ` of the orbit list, never `orbitFuel`.

* `EncGensW` (11 registers): the permutations `encGens n` (`PermListAt`);
  `time n = n (6 n + 14) + 11`, `alloc n = 1 + n + n (n + 1)`.
* `EvalProgsW` (115 registers; `SLPEvalGLW`): the values `progs.map (SLP.eval S)` (`GLListAt`) of
  programs stored at a stride, the pointer cells pre-filled with the sentinel.
* `StabSearchW` (`52 + bk Ca Ce + 10` registers): `EncGensW`, `ActOrbitW.program`, `schPhase`:
  the encoded orbit list (`ActListAt`) and its Schreier generators (`PermProgListAt`).
* `StabValsW` (`C.r + 127` registers): the orbit and Schreier programs evaluated on the
  generators (`EvalProgsW`), the latter pruned (`MatPruneW`).
* `StabFW` (`bank Ca Ce C + 11` registers): `StabSearchW` then `StabValsW`; with the encoded action
  of `stabF` these are `(stabF …).1` and `(stabF …).2` (the conjugation instance is `StabConjW` in
  `WordRAM/Linear/HalvingTools5.lean`).
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

/-! ### Level F: searches with generators acting alike -/

section Alike

variable {Γ Γ' X : Type*} [Group Γ] [Group Γ']

/-- Two generator lists **act alike** on the points: they have the same length, and the generators
with the same index act in the same way. -/
structure ActAlike (act : Γ → X → X) (act' : Γ' → X → X) (S : List Γ) (S' : List Γ') : Prop where
  /-- The same length. -/
  len : S'.length = S.length
  /-- The generators with the same index act alike. -/
  act : ∀ i < S.length, ∀ x, act' (S'.getD i 1) x = act (S.getD i 1) x

variable {act : Γ → X → X} {act' : Γ' → X → X} {r : X → X → Bool} {S : List Γ} {S' : List Γ'}

/-- The tasks of a round only depend on the number of generators. -/
theorem actTasks_alike (h : ActAlike act act' S S') (L : List (X × SLP)) :
    actTasks S' L = actTasks S L := by
  unfold actTasks
  rw [h.len]

/-- **A round is the same.** -/
theorem actRound_alike (h : ActAlike act act' S S') (L : List (X × SLP)) :
    actRound act' r S' L = actRound act r S L := by
  unfold actRound
  rw [actTasks_alike h]
  refine List.foldl_ext _ _ _ fun acc t ht => ?_
  have ht2 : t.2 < S.length := (mem_actTasks.1 ht).2
  unfold actStep
  rw [h.act _ ht2]

/-- **The rounds are the same.** -/
theorem actIter_alike (h : ActAlike act act' S S') :
    ∀ (n : ℕ) (L : List (X × SLP)), actIter act' r S' n L = actIter act r S n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [actIter]
    rw [actRound_alike h L, actIter_alike h n]

/-- **The orbit lists are the same.** -/
theorem actOrbit_alike (h : ActAlike act act' S S') (x₀ : X) (fuel : ℕ) :
    actOrbit act' r S' x₀ fuel = actOrbit act r S x₀ fuel :=
  actIter_alike h fuel _

/-- The lists after `j` rounds are the same. -/
theorem actRounds_alike (h : ActAlike act act' S S') (L₀ : List (X × SLP)) (j : ℕ) :
    PairStabW.actRounds act' r S' L₀ j = PairStabW.actRounds act r S L₀ j := by
  unfold PairStabW.actRounds
  rw [show actRound act' r S' = actRound act r S from funext (actRound_alike h)]

/-- The productive rounds are the same. -/
theorem actProductive_alike (h : ActAlike act act' S S') (L₀ : List (X × SLP)) (j : ℕ) :
    PairStabW.ActProductive act' r S' L₀ j ↔ PairStabW.ActProductive act r S L₀ j := by
  unfold PairStabW.ActProductive
  simp only [actRounds_alike h]

/-- The program of a Schreier generator is the same. -/
theorem actSchreierProg_alike (h : ActAlike act act' S S') (L : List (X × SLP)) (e : X × SLP)
    {i : ℕ} (hi : i < S.length) :
    actSchreierProg act' r S' L e i = actSchreierProg act r S L e i := by
  unfold actSchreierProg
  rw [h.act _ hi]

/-- **The programs of the Schreier generators are the same.** -/
theorem map_snd_actSchreierOf_alike (h : ActAlike act act' S S') (L : List (X × SLP)) :
    (actSchreierOf act' r S' L).map Prod.snd = (actSchreierOf act r S L).map Prod.snd := by
  unfold actSchreierOf
  rw [List.map_flatMap, List.map_flatMap, h.len]
  refine List.flatMap_congr fun e _ => ?_
  simp only [List.map_map, Function.comp_def]
  refine List.map_congr_left fun i hi => ?_
  exact actSchreierProg_alike h L e (List.mem_range.1 hi)

/-- **The programs of the Schreier generators of the orbit are the same.** -/
theorem map_snd_actSchreier_alike (h : ActAlike act act' S S') (x₀ : X) (fuel : ℕ) :
    (actSchreier act' r S' x₀ fuel).map Prod.snd =
      (actSchreier act r S x₀ fuel).map Prod.snd := by
  unfold actSchreier
  rw [actOrbit_alike h, map_snd_actSchreierOf_alike h]

/-- **The length of a Schreier program** over a list whose programs have at most `P`
instructions. -/
theorem length_actSchreierProg_le {L : List (X × SLP)} {P : ℕ} (hL : ∀ q ∈ L, q.2.length ≤ P)
    {e : X × SLP} (he : e ∈ L) (i : ℕ) :
    (actSchreierProg act r S L e i).length ≤ 2 * P + 4 := by
  unfold actSchreierProg
  simp only [SLP.length_mul, SLP.length_inv, SLP.length_gen]
  have h1 : (actRep r L (act (S.getD i 1) e.1)).length ≤ P := by
    unfold actRep actFind
    cases hf : L.find? (fun z => r (act (S.getD i 1) e.1) z.1) with
    | none => simp
    | some q => simpa using hL q (List.mem_of_find?_eq_some hf)
  have h2 := hL e he
  omega

/-- The programs of the Schreier generators have at most `2 P + 4` instructions. -/
theorem length_actSchreierOf_le {L : List (X × SLP)} {P : ℕ} (hL : ∀ q ∈ L, q.2.length ≤ P) :
    ∀ y ∈ actSchreierOf act r S L, y.2.length ≤ 2 * P + 4 := by
  intro y hy
  obtain ⟨e, he, i, -, rfl⟩ := mem_actSchreierOf.1 hy
  exact length_actSchreierProg_le hL he i

/-- The number of Schreier generators. -/
theorem length_actSchreierOf (L : List (X × SLP)) :
    (actSchreierOf act r S L).length = L.length * S.length := by
  unfold actSchreierOf
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]

end Alike

/-! ### Level F: the index encoding -/

section Enc

/-- **The index encoding** of `n` generators: the transpositions `(0 i)` of `Fin n` (the first one
is the identity). -/
def encGens (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  List.ofFn fun i : Fin n => Equiv.swap ⟨0, i.pos⟩ i

/-- The number of encoded generators. -/
@[simp] theorem length_encGens (n : ℕ) : (encGens n).length = n := by
  simp [encGens]

/-- The encoded generator with index `i`. -/
theorem getElem_encGens {n i : ℕ} (hi : i < (encGens n).length) :
    (encGens n)[i] = Equiv.swap ⟨0, by simp at hi; omega⟩ ⟨i, by simpa using hi⟩ := by
  simp [encGens]

/-- The index encoded by a permutation: its value at `0` (and `0` for `N = 0`). -/
def encIdx {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  if h : 0 < N then (σ ⟨0, h⟩ : ℕ) else 0

/-- **The encoded action**: a permutation acts as the generator with index `σ 0`, and as the
identity when `N = 0` or there is no such generator. -/
def encAct {G X : Type*} (gens : List G) (act : G → X → X) {N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : X) : X :=
  if h : 0 < N ∧ encIdx σ < gens.length then act gens[encIdx σ] x else x

/-- The index of an encoded generator. -/
theorem encIdx_encGens {n i : ℕ} (hi : i < (encGens n).length) : encIdx (encGens n)[i] = i := by
  have hn : 0 < n := by simp at hi; omega
  rw [getElem_encGens hi]
  simp [encIdx, hn, Equiv.swap_apply_left]

variable {w : ℕ} {X : Type*}

/-- **The encoded generators act as the matrix generators.** -/
theorem actAlike_enc (gens : List (GL (Fin w) ℤ)) (act : GL (Fin w) ℤ → X → X) :
    ActAlike (subAct gens act) (encAct gens act (N := gens.length)) (subGens gens)
      (encGens gens.length) where
  len := by simp [subGens]
  act i hi x := by
    have hi' : i < gens.length := by simpa [subGens] using hi
    have hie : i < (encGens gens.length).length := by simpa using hi'
    rw [List.getD_eq_getElem _ _ hie, List.getD_eq_getElem _ _ hi]
    have h0 : 0 < gens.length := by omega
    simp only [encAct, encIdx_encGens hie, h0, hi', and_self, dite_true, subAct]
    simp [subGens]

/-- **The transversal of `stabF` from the encoded search.** -/
theorem stabF_snd_enc (M : MembershipOracle) (gens : List (GL (Fin w) ℤ))
    (act : GL (Fin w) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    (stabF M gens act r x₀).2 =
      (actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀
        (orbitFuel w)).map fun e => SLP.eval gens e.2 := by
  unfold stabF
  rw [actOrbit_alike (actAlike_enc gens act)]

/-- **The generators of `stabF` from the encoded search**: the programs of the encoded Schreier
generators evaluated on `gens`, compressed by `matPrune`. -/
theorem stabF_fst_enc (M : MembershipOracle) (gens : List (GL (Fin w) ℤ))
    (act : GL (Fin w) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    (stabF M gens act r x₀).1 =
      matPrune M [] (((actSchreier (encAct gens act (N := gens.length)) r (encGens gens.length)
        x₀ (orbitFuel w)).map Prod.snd).map (SLP.eval gens)) := by
  unfold stabF
  rw [map_snd_actSchreier_alike (actAlike_enc gens act), List.map_map]
  show matPrune M [] _ = _
  congr 1
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp_apply]
  rw [← eval_actSchreier _ _ _ _ _ y hy, coe_eval_subGens]

/-- **No more productive rounds than the fuel** for the encoded search, under the hypotheses of
`stabF_spec` (the group `⟨gens⟩` of `Q`-isometries has at most `orbitFuel` elements). -/
theorem fuel_enc {Q : Matrix (Fin w) (Fin w) ℚ} (hQ : Q.PosDef) {gens : List (GL (Fin w) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {act : GL (Fin w) ℤ → X → X} {r : X → X → Bool}
    {rel : X → X → Prop} (hact : ActSpec (subAct gens act) r rel (subGens gens)) (x₀ : X) :
    ∀ j, PairStabW.ActProductive (encAct gens act (N := gens.length)) r (encGens gens.length)
      [(x₀, [])] j → j < orbitFuel w := by
  intro j hj
  obtain ⟨hfin, hcard⟩ := finite_and_card_le hQ hgens
  exact PairStabW.actProductive_lt_of_card hact x₀ hcard j
    ((actProductive_alike (actAlike_enc gens act) _ j).1 hj)

/-- **The encoded orbit list is closed** under the generators, under the hypotheses of
`stabF_spec`. -/
theorem closed_enc {Q : Matrix (Fin w) (Fin w) ℚ} (hQ : Q.PosDef) {gens : List (GL (Fin w) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {act : GL (Fin w) ℤ → X → X} {r : X → X → Bool}
    {rel : X → X → Prop} (hact : ActSpec (subAct gens act) r rel (subGens gens)) (x₀ : X) :
    ∀ e ∈ actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀ (orbitFuel w),
      ∀ (i : ℕ) (hi : i < (encGens gens.length).length),
        ∃ e' ∈ actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀
          (orbitFuel w), r (encAct gens act (encGens gens.length)[i] e.1) e'.1 = true := by
  intro e he i hi
  have hA := actAlike_enc gens act
  obtain ⟨hfin, hcard⟩ := finite_and_card_le hQ hgens
  rw [actOrbit_alike hA] at he ⊢
  have hi' : i < (subGens gens).length := by rw [← hA.len]; exact hi
  obtain ⟨e', he', hr⟩ := PairStabW.actOrbit_closed hact x₀ hcard e he i hi'
  refine ⟨e', he', ?_⟩
  have h := hA.act i hi' e.1
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  rw [h]
  exact hr

/-- **The programs of the encoded orbit list** have at most `2 ℓ` instructions, for `ℓ` the length
of the list, and references within their lengths. -/
theorem progLen_orbit_enc (gens : List (GL (Fin w) ℤ)) (act : GL (Fin w) ℤ → X → X)
    (r : X → X → Bool) (x₀ : X) (fuel : ℕ) :
    ∀ q ∈ actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀ fuel,
      q.2.length ≤ 2 * (actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀
        fuel).length ∧ SLPRefsLe q.2 q.2.length :=
  (PairStabW.actOK_actOrbit (sz := fun _ => 0) (fun _ _ => rfl) x₀ fuel).prog_le_length

/-- **The programs of the encoded Schreier generators** have at most `4 ℓ + 4` instructions. -/
theorem progLen_schreier_enc (gens : List (GL (Fin w) ℤ)) (act : GL (Fin w) ℤ → X → X)
    (r : X → X → Bool) (x₀ : X) (fuel : ℕ) :
    ∀ y ∈ actSchreier (encAct gens act (N := gens.length)) r (encGens gens.length) x₀ fuel,
      y.2.length ≤ 4 * (actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀
        fuel).length + 4 := by
  intro y hy
  have h := length_actSchreierOf_le (act := encAct gens act (N := gens.length)) (r := r)
    (S := encGens gens.length)
    (fun q hq => (progLen_orbit_enc gens act r x₀ fuel q hq).1) y hy
  omega

/-- **The number of encoded Schreier generators**: `ℓ n` for an orbit list of length `ℓ`. -/
theorem length_schreier_enc (gens : List (GL (Fin w) ℤ)) (act : GL (Fin w) ℤ → X → X)
    (r : X → X → Bool) (x₀ : X) (fuel : ℕ) :
    (actSchreier (encAct gens act (N := gens.length)) r (encGens gens.length) x₀ fuel).length =
      (actOrbit (encAct gens act (N := gens.length)) r (encGens gens.length) x₀ fuel).length *
        gens.length := by
  unfold actSchreier
  rw [length_actSchreierOf, length_encGens]

end Enc

/-! ### Level F: uniform orbit heights -/

section Heights

variable {d : ℕ}

/-- The entries of `rm g` for integer entries of absolute value at most `2 ^ b` have at most
`2 (b + 1)` bits. -/
theorem ratBits_rm_le {b : ℕ} {g : GL (Fin d) ℤ} (h : ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (i j : Fin d) : ratBits (rm g i j) ≤ 2 * (b + 1) := by
  have e : rm g i j = ((g.1 i j : ℤ) : ℚ) := rfl
  refine (IsoAlg.ratBits_le_of_two_pow (w := 2) le_rfl (q := rm g i j) ⟨?_, ?_⟩).1
  · rw [e, Rat.num_intCast]; exact h i j
  · rw [e, Rat.den_intCast]; exact Nat.one_le_two_pow

/-- **Uniform heights of the conjugation orbit.** If every element of `⟨gens⟩` has integer entries
of absolute value at most `2 ^ b`, and the matrices of `Xs₀` have entries of at most `β ≥ 2 (b + 1)`
bits, then every matrix of every point `conjAct g Xs₀` of the orbit has entries of at most
`conjBits d (conjBits d β)` bits. -/
theorem ratBits_conjAct_orbit {b β : ℕ} {gens : List (GL (Fin d) ℤ)}
    (hG : ∀ g ∈ closureList gens, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b) {Xs₀ : List (Mat d)}
    (hX₀ : ∀ X ∈ Xs₀, ∀ i j, ratBits (X i j) ≤ β) (hβ : 2 * (b + 1) ≤ β) {g : GL (Fin d) ℤ}
    (hg : g ∈ closureList gens) :
    ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ conjBits d (conjBits d β) := by
  intro X hX i j
  obtain ⟨X₀, hX₀m, rfl⟩ := List.mem_map.1 hX
  exact ratBits_conj_le (w := 2) le_rfl (hX₀ X₀ hX₀m)
    (fun i j => (ratBits_rm_le (hG g hg) i j).trans hβ)
    (fun i j => (ratBits_rm_le (hG g⁻¹ (Subgroup.inv_mem _ hg)) i j).trans hβ) i j

/-- **Uniform heights of the conjugation orbit under `Q`-isometries** (Eq. (20) of Lemma 8, through
`IntBoundW.natAbs_entry_le_of_isQIsometry`): for a positive definite `Q` with numerators and
denominators at most `2 ^ b` and generators that are `Q`-isometries, with
`2 (isoBits d b + 1) ≤ β`. -/
theorem ratBits_conjAct_isometry {b β : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) {gens : List (GL (Fin d) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {Xs₀ : List (Mat d)}
    (hX₀ : ∀ X ∈ Xs₀, ∀ i j, ratBits (X i j) ≤ β) (hβ : 2 * (IntBoundW.isoBits d b + 1) ≤ β)
    {g : GL (Fin d) ℤ} (hg : g ∈ closureList gens) :
    ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ conjBits d (conjBits d β) :=
  ratBits_conjAct_orbit (fun _ hh i j => IntBoundW.natAbs_entry_le_of_isQIsometry hQ hbQ
    (closure_le_aut hgens hh) i j) hX₀ hβ hg

/-- **Uniform heights of the orbit of a list of vectors.** If every element of `⟨gens⟩` has integer
entries of absolute value at most `2 ^ b` and the vectors of `vs₀` have entries of at most
`β ≥ 2 (b + 1)` bits, then every vector of every point `vecAct g vs₀` of the orbit has entries of
at most `4 β d + 3` bits. -/
theorem ratBits_vecAct_orbit {b β : ℕ} {gens : List (GL (Fin d) ℤ)}
    (hG : ∀ g ∈ closureList gens, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b) {vs₀ : List (Vec d)}
    (hv₀ : ∀ v ∈ vs₀, ∀ j, ratBits (v j) ≤ β) (hβ : 2 * (b + 1) ≤ β) {g : GL (Fin d) ℤ}
    (hg : g ∈ closureList gens) :
    ∀ v ∈ vecAct g vs₀, ∀ j, ratBits (v j) ≤ 4 * β * d + 3 := by
  intro v hv j
  obtain ⟨v₀, hv₀m, rfl⟩ := List.mem_map.1 hv
  exact ratBits_rm_mulVec_le (w := 2) le_rfl (fun i j => (ratBits_rm_le (hG g hg) i j).trans hβ)
    (hv₀ v₀ hv₀m) j

/-- **Uniform heights of the orbit of a list of vectors under `Q`-isometries** (Eq. (20)). -/
theorem ratBits_vecAct_isometry {b β : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) {gens : List (GL (Fin d) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {vs₀ : List (Vec d)}
    (hv₀ : ∀ v ∈ vs₀, ∀ j, ratBits (v j) ≤ β) (hβ : 2 * (IntBoundW.isoBits d b + 1) ≤ β)
    {g : GL (Fin d) ℤ} (hg : g ∈ closureList gens) :
    ∀ v ∈ vecAct g vs₀, ∀ j, ratBits (v j) ≤ 4 * β * d + 3 :=
  ratBits_vecAct_orbit (fun _ hh i j => IntBoundW.natAbs_entry_le_of_isQIsometry hQ hbQ
    (closure_le_aut hgens hh) i j) hv₀ hβ hg

end Heights


/-! ### The encoded generators on the word RAM -/

section EncVal

/-- The value of the encoded generator `(0 k)` at the point `i`. -/
def encVal (k i : ℕ) : ℕ := if i = k then 0 else if i = 0 then k else i

/-- **The encoded generators pointwise.** -/
theorem encGens_apply {N k : ℕ} (hk : k < (encGens N).length) (i : Fin N) :
    ((encGens N)[k] i : ℕ) = encVal k i := by
  have hkN : k < N := by simpa using hk
  rw [getElem_encGens hk, Equiv.swap_apply_def]
  unfold encVal
  by_cases h₁ : i = ⟨0, by omega⟩
  · rw [ite_eq_left h₁]
    have hi0 : (i : ℕ) = 0 := by rw [h₁]
    by_cases h₂ : (i : ℕ) = k
    · rw [ite_eq_left h₂]; simp only; omega
    · rw [ite_eq_right h₂, ite_eq_left hi0]
  · rw [ite_eq_right h₁]
    have hi0 : (i : ℕ) ≠ 0 := fun e => h₁ (Fin.ext e)
    by_cases h₂ : i = ⟨k, hkN⟩
    · rw [ite_eq_left h₂]
      have hik : (i : ℕ) = k := by rw [h₂]
      rw [ite_eq_left hik]
    · rw [ite_eq_right h₂]
      have hik : (i : ℕ) ≠ k := fun e => h₂ (Fin.ext e)
      rw [ite_eq_right hik, ite_eq_right hi0]

end EncVal

namespace EncGensW

/-- Input: the number `n` of generators (preserved). -/
abbrev n : Fin 11 := 0
/-- The first free address. -/
abbrev frontier : Fin 11 := 1
/-- Output: the address of the list. -/
abbrev res : Fin 11 := 2
/-- The generator counter. -/
abbrev k : Fin 11 := 3
/-- The point counter. -/
abbrev i : Fin 11 := 4
/-- The address of the current permutation. -/
abbrev p : Fin 11 := 5
/-- The constant `1`. -/
abbrev one : Fin 11 := 6
/-- Scratch. -/
abbrev t : Fin 11 := 7
/-- `res + 1`. -/
abbrev res1 : Fin 11 := 8
/-- `n + 1`. -/
abbrev n1 : Fin 11 := 9
/-- The constant `0`. -/
abbrev zero : Fin 11 := 10

/-- The identity on the current permutation, point by point. -/
def idBody : Code .standard 11 := ram[ t ← p + one; t ← t + i; *t ← i; i ← i + one ]

/-- The identity loop. -/
def idLoop : Code .standard 11 := .loop (.lt i n) idBody

/-- One generator `(0 k)`: its pointer, its degree, the identity, then `0 ↦ k`, `k ↦ 0`. -/
def permBody : Code .standard 11 := ram[
  t ← res1 + k; *t ← p; *p ← n; i ← #0; ⟪idLoop⟫;
  t ← p + one; *t ← k; t ← t + k; *t ← zero; p ← p + n1; k ← k + one ]

/-- The generator loop. -/
def permLoop : Code .standard 11 := .loop (.lt k n) permBody

/-- **The encoded generators** `encGens n`. -/
def program : Code .standard 11 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← n; res1 ← res + one; n1 ← n + one;
  p ← res1 + n; k ← #0; ⟪permLoop⟫; frontier ← p ]

/-- The instruction bound for `n` generators. -/
def time (n : ℕ) : ℕ := n * (6 * n + 14) + 11

/-- The cells used for `n` generators: the list and `n` permutations of degree `n`. -/
def alloc (n : ℕ) : ℕ := 1 + n + n * (n + 1)

/-- The address of the permutation `k`. -/
abbrev blk (f N j : ℕ) : ℕ := f + 1 + N + j * (N + 1)

/-- The invariant of the identity loop after `i₀` points, from the state `y₀`, for the permutation
at `B`. -/
def IInv (y₀ : Data 11) (B : ℕ) (i₀ : ℕ) (y : Data 11) : Prop :=
  (∀ r, r ≠ t → r ≠ i → y.regs r = y₀.regs r) ∧ (∀ j < i₀, y.mem (B + 1 + j) = j) ∧
    ∀ c, (c < B + 1 ∨ B + 1 + i₀ ≤ c) → y.mem c = y₀.mem c

/-- **One point of the identity.** -/
theorem id_step {w : ℕ} {y₀ : Data 11} {B N : ℕ} (hB : y₀.regs p = B) (hone : y₀.regs one = 1)
    (hfit : Fits w (B + 1 + N)) (y : Data 11) (hy : IInv y₀ B (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w idBody y z 4 ∧ IInv y₀ B (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hr, hv, hout⟩ := hy
  have yp : y.regs p = B := by rw [hr p (by decide) (by decide), hB]
  have y1 : y.regs one = 1 := by rw [hr one (by decide) (by decide), hone]
  have f1 : Fits w (B + 1) := hfit.of_le (by omega)
  have f2 : Fits w (B + 1 + i₀) := hfit.of_le (by omega)
  have f3 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  unfold idBody
  wram_exec [yp, y1, hi]
  refine ⟨⟨fun r h₁ h₂ => ?_, fun j hj => ?_, fun c hc => ?_⟩, by wram_simp⟩
  · rw [← hr r h₁ h₂]
    wram_simp [h₁, h₂]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · have hne : B + 1 + j ≠ B + 1 + i₀ := by omega
      wram_simp [hne]
      exact hv j hj'
    · wram_simp
  · have hne : c ≠ B + 1 + i₀ := by omega
    wram_simp [hne]
    exact hout c (by omega)

/-- The invariant of the generator loop after `k₀` generators. -/
def OInv (x : Data 11) (f N : ℕ) (k₀ : ℕ) (y : Data 11) : Prop :=
  y.regs n = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs res = f ∧ y.regs res1 = f + 1 ∧
    y.regs n1 = N + 1 ∧ y.regs p = blk f N k₀ ∧ y.regs frontier = f ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = N ∧
    ∀ j < k₀, y.mem (f + 1 + j) = blk f N j ∧ y.mem (blk f N j) = N ∧
      ∀ i₀ < N, y.mem (blk f N j + 1 + i₀) = encVal j i₀

set_option maxHeartbeats 1000000 in
/-- **One generator.** -/
theorem perm_step {w : ℕ} {x : Data 11} {f N : ℕ} (hfit : Fits w (f + alloc N)) (y : Data 11)
    (hy : OInv x f N (y.regs k) y) (hlt : y.regs k < N) :
    ∃ z, ExecWithin w permBody y z (6 * N + 12) ∧ OInv x f N (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ v, y.regs k = v := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yn, yone, yzero, yres, yres1, yn1, yp, yfr, hmem, hlen, hprev⟩ := hy
  have hal : alloc N = 1 + N + N * (N + 1) := rfl
  have hblk : blk f N k₀ = f + 1 + N + k₀ * (N + 1) := rfl
  have hkb : (k₀ + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ hlt
  have hkb' : (k₀ + 1) * (N + 1) = k₀ * (N + 1) + (N + 1) := by ring
  have f1 : Fits w (f + 1 + k₀) := hfit.of_le (by omega)
  have f2 : Fits w (blk f N k₀ + 1 + N) := hfit.of_le (by omega)
  have f3 : Fits w (blk f N k₀ + 1) := hfit.of_le (by omega)
  have f4 : Fits w (blk f N k₀ + 1 + k₀) := hfit.of_le (by omega)
  have f5 : Fits w (blk f N k₀ + (N + 1)) := hfit.of_le (by omega)
  have f6 : Fits w (k₀ + 1) := hfit.of_le (by omega)
  unfold permBody
  wram_exec [yres1, hk, yp, yn]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁p : y₁.regs p = blk f N k₀ := by subst hy₁; wram_simp [yp]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [yone]
  have y₁n : y₁.regs n = N := by subst hy₁; wram_simp [yn]
  have y₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨hr₂, hv₂, hout₂⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := n)
    (body := idBody) (N := N) (T := 4) (IInv y₁ (blk f N k₀))
    (fun y hy => by rw [hy.1 n (by decide) (by decide), y₁n])
    (fun y hy hlt => id_step y₁p y₁one f2 y hy hlt)
    (by rw [y₁i]; exact Nat.zero_le _)
    (by rw [y₁i]; exact ⟨fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ => rfl⟩)
  rw [y₁i, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have y₂p : y₂.regs p = blk f N k₀ := by rw [hr₂ p (by decide) (by decide), y₁p]
  have y₂one : y₂.regs one = 1 := by rw [hr₂ one (by decide) (by decide), y₁one]
  have y₂k : y₂.regs k = k₀ := by
    rw [hr₂ k (by decide) (by decide)]; subst hy₁; wram_simp [hk]
  have y₂zero : y₂.regs zero = 0 := by
    rw [hr₂ zero (by decide) (by decide)]; subst hy₁; wram_simp [yzero]
  have y₂n1 : y₂.regs n1 = N + 1 := by
    rw [hr₂ n1 (by decide) (by decide)]; subst hy₁; wram_simp [yn1]
  have em₁ : ∀ c, c ≠ blk f N k₀ → c ≠ f + 1 + k₀ → y₁.mem c = y.mem c := by
    intro c h₁ h₂; subst hy₁; wram_simp [h₁, h₂]
  have y₁B : y₁.mem (blk f N k₀) = N := by subst hy₁; wram_simp
  have y₁P : y₁.mem (f + 1 + k₀) = blk f N k₀ := by
    have hne : f + 1 + k₀ ≠ blk f N k₀ := by omega
    subst hy₁; wram_simp [hne]
  wram_exec [y₂p, y₂one, y₂k, y₂zero, y₂n1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, fun j hj => ?_⟩,
    by wram_simp [y₂k]⟩
  · wram_simp; rw [hr₂ n (by decide) (by decide), y₁n]
  · wram_simp [y₂one]
  · wram_simp [y₂zero]
  · wram_simp; rw [hr₂ res (by decide) (by decide)]; subst hy₁; wram_simp [yres]
  · wram_simp; rw [hr₂ res1 (by decide) (by decide)]; subst hy₁; wram_simp [yres1]
  · wram_simp [y₂n1]
  · wram_simp [y₂p]; unfold blk; rw [hkb']; ring
  · wram_simp; rw [hr₂ frontier (by decide) (by decide)]; subst hy₁; wram_simp [yfr]
  · have h₁ : c ≠ blk f N k₀ + 1 + k₀ := by omega
    have h₂ : c ≠ blk f N k₀ + 1 := by omega
    wram_simp [h₁, h₂]
    rw [hout₂ c (Or.inl (by omega)), em₁ c (by omega) (by omega)]
    exact hmem c hc
  · have h₁ : f ≠ blk f N k₀ + 1 + k₀ := by omega
    have h₂ : f ≠ blk f N k₀ + 1 := by omega
    wram_simp [h₁, h₂]
    rw [hout₂ f (Or.inl (by omega)), em₁ f (by omega) (by omega)]
    exact hlen
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · have hjb : (j + 1) * (N + 1) ≤ k₀ * (N + 1) := Nat.mul_le_mul_right _ hj'
      have hjb' : (j + 1) * (N + 1) = j * (N + 1) + (N + 1) := by ring
      have hblkj : blk f N j = f + 1 + N + j * (N + 1) := rfl
      obtain ⟨hp₁, hp₂, hp₃⟩ := hprev j hj'
      refine ⟨?_, ?_, fun i₀ hi₀ => ?_⟩
      · have h₁ : f + 1 + j ≠ blk f N k₀ + 1 + k₀ := by omega
        have h₂ : f + 1 + j ≠ blk f N k₀ + 1 := by omega
        wram_simp [h₁, h₂]
        rw [hout₂ _ (Or.inl (by omega)), em₁ _ (by omega) (by omega)]
        exact hp₁
      · have h₁ : blk f N j ≠ blk f N k₀ + 1 + k₀ := by omega
        have h₂ : blk f N j ≠ blk f N k₀ + 1 := by omega
        wram_simp [h₁, h₂]
        rw [hout₂ _ (Or.inl (by omega)), em₁ _ (by omega) (by omega)]
        exact hp₂
      · have h₁ : blk f N j + 1 + i₀ ≠ blk f N k₀ + 1 + k₀ := by omega
        have h₂ : blk f N j + 1 + i₀ ≠ blk f N k₀ + 1 := by omega
        wram_simp [h₁, h₂]
        rw [hout₂ _ (Or.inl (by omega)), em₁ _ (by omega) (by omega)]
        exact hp₃ i₀ hi₀
    · refine ⟨?_, ?_, fun i₀ hi₀ => ?_⟩
      · have h₁ : f + 1 + j ≠ blk f N j + 1 + j := by omega
        have h₂ : f + 1 + j ≠ blk f N j + 1 := by omega
        wram_simp [h₁, h₂]
        rw [hout₂ _ (Or.inl (by omega))]
        exact y₁P
      · have h₁ : blk f N j ≠ blk f N j + 1 + j := by omega
        have h₂ : blk f N j ≠ blk f N j + 1 := by omega
        wram_simp [h₁, h₂]
        rw [hout₂ _ (Or.inl (by omega))]
        exact y₁B
      · unfold encVal
        by_cases e₁ : i₀ = j
        · subst e₁
          wram_simp
        · have h₁ : blk f N j + 1 + i₀ ≠ blk f N j + 1 + j := by omega
          by_cases e₂ : i₀ = 0
          · subst e₂
            wram_simp [h₁]
            simp [e₁]
          · have h₂ : blk f N j + 1 + i₀ ≠ blk f N j + 1 := by omega
            wram_simp [h₁, h₂]
            rw [hv₂ i₀ hi₀]
            simp [e₁, e₂]

set_option maxHeartbeats 1000000 in
/-- **The encoded generators on the word RAM.** With `n = N` and the frontier `f`, and
`f + alloc N` fitting a word, the program writes the list `encGens N` at `f` (`PermListAt`: the
length, the pointers, and `N` permutations of degree `N`), leaves `f` in `res` and
`f + alloc N` in `frontier`, within `time N = N (6 N + 14) + 11` instructions. Memory below `f` and
the register `n` are unchanged. -/
theorem exec {w : ℕ} (x : Data 11) {N f : ℕ} (hn : x.regs n = N) (hf : x.regs frontier = f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      PermListAt w y.mem f (encGens N) (y.regs frontier) ∧ y.regs frontier = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs n = N := by
  have hal : alloc N = 1 + N + N * (N + 1) := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (N + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1 + N) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hI₁ : OInv x f N (y₁.regs k) y₁ := by
    rw [hy₁k]
    refine ⟨by subst hy₁; wram_simp [hn], by subst hy₁; wram_simp, by subst hy₁; wram_simp,
      by subst hy₁; wram_simp [hf], by subst hy₁; wram_simp [hf], by subst hy₁; wram_simp [hn],
      by subst hy₁; wram_simp [hf, hn]; simp [blk], by subst hy₁; wram_simp [hf], fun c hc => ?_, ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have hne : c ≠ f := by omega
      subst hy₁; wram_simp [hne]
    · subst hy₁; wram_simp [hn]
  obtain ⟨y₂, hy₂, ⟨hn₂, -, -, hres₂, -, -, hp₂, -, hmem₂, hlen₂, hprev₂⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := n) (body := permBody) (N := N)
      (T := 6 * N + 12) (OInv x f N) (fun y hy => hy.1)
      (fun y hy hlt => perm_step hfit y hy hlt) (by rw [hy₁k]; exact Nat.zero_le _) hI₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have hT : time N = N * (6 * N + 14) + 11 := rfl
  have hT' : N * (6 * N + 12 + 2) = N * (6 * N + 14) := by ring
  have hpN : blk f N N = f + 1 + N + N * (N + 1) := rfl
  wram_exec [hp₂]
  refine ⟨by wram_simp [hres₂], ⟨?_, ?_, fun j hj => ?_⟩, by wram_simp [hp₂]; omega,
    fun c hc => by wram_simp; exact hmem₂ c hc, by wram_simp [hn₂]⟩
  · wram_simp [hp₂]; simp only [length_encGens]; omega
  · wram_simp [hlen₂]; simp
  · have hj' : j < N := by simpa using hj
    obtain ⟨hq₁, hq₂, hq₃⟩ := hprev₂ j hj'
    have hjb : (j + 1) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ hj'
    have hjb' : (j + 1) * (N + 1) = j * (N + 1) + (N + 1) := by ring
    have hblkj : blk f N j = f + 1 + N + j * (N + 1) := rfl
    wram_simp [hp₂]
    rw [hq₁]
    refine ⟨by omega, hq₂, fun i₀ => ?_⟩
    rw [hq₃ i₀ i₀.2, encGens_apply hj]

end EncGensW


/-! ### Evaluating a list of programs on matrix generators -/

namespace EvalProgsW

open TupleTransporterW

/-- `SLPEvalGLW.pg` in the bank. -/
abbrev vPg : Fin 115 := 74
/-- `SLPEvalGLW.pp` in the bank. -/
abbrev vPp : Fin 115 := 75
/-- `SLPEvalGLW.dd` in the bank. -/
abbrev vDd : Fin 115 := 76
/-- `SLPEvalGLW.beta` in the bank. -/
abbrev vBeta : Fin 115 := 77
/-- `SLPEvalGLW.frontier` in the bank. -/
abbrev vFr : Fin 115 := 78
/-- `SLPEvalGLW.res` in the bank. -/
abbrev vRes : Fin 115 := 79
/-- Input: the address of the list holding the programs (preserved). -/
abbrev pq : Fin 115 := 98
/-- Input: the stride of the entries (preserved). -/
abbrev st : Fin 115 := 99
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin 115 := 100
/-- Input: the dimension (preserved). -/
abbrev dd : Fin 115 := 101
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 115 := 102
/-- The first free address. -/
abbrev frontier : Fin 115 := 103
/-- Output: the address of the values (`GLListAt`). -/
abbrev res : Fin 115 := 104
/-- The number of programs. -/
abbrev n : Fin 115 := 105
/-- The program counter. -/
abbrev kk : Fin 115 := 106
/-- Scratch. -/
abbrev t : Fin 115 := 107
/-- The constant `1`. -/
abbrev one : Fin 115 := 108
/-- `res + 1`. -/
abbrev res1 : Fin 115 := 109
/-- The address of the cell holding the current program. -/
abbrev ap : Fin 115 := 110
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 115 := 111
/-- The end of the pointer cells. -/
abbrev lim : Fin 115 := 112
/-- The fill pointer. -/
abbrev fl : Fin 115 := 113
/-- Scratch. -/
abbrev u : Fin 115 := 114

/-- One cell of the sentinel fill. -/
def fillBody : Code .standard 115 := ram[ *fl ← vv; fl ← fl + one ]

/-- The sentinel fill. -/
def fillLoop : Code .standard 115 := .loop (.lt fl lim) fillBody

/-- The sentinel, the length cell, the pointer cells filled with the sentinel, and the bank. -/
def setup : Code .standard 115 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one; res ← frontier; n ← *pq; *res ← n; res1 ← res + one; lim ← res1 + n;
  frontier ← lim; fl ← res1; ⟪fillLoop⟫; ap ← pq + one; ap ← ap + one; kk ← #0;
  vPg ← pgl; vDd ← dd; vBeta ← beta ]

/-- One program: its value (`SLPEvalGLW`), the address of the matrix into its pointer cell. -/
def body : Code .standard 115 := ram[
  t ← *ap; vPp ← t; vFr ← frontier;
  ⟪SLPEvalGLW.program.rename (natBank (by norm_num))⟫;
  frontier ← vFr; t ← vRes; t ← *t; u ← res1 + kk; *u ← t; ap ← ap + st; kk ← kk + one ]

/-- The program loop. -/
def loop : Code .standard 115 := .loop (.lt kk n) body

/-- **The values of a list of programs** over matrix generators. -/
def program : Code .standard 115 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound of one program of at most `P` instructions. -/
def bodyTime (d L P : ℕ) : ℕ := SLPEvalGLW.time d L P + 12

/-- The instruction bound for `n` programs of at most `P` instructions. -/
def time (d L P n : ℕ) : ℕ := n * (bodyTime d L P + 2) + 4 * n + 40

/-- The cells used for `n` programs of at most `P` instructions. -/
def alloc (d L P n : ℕ) : ℕ := 1 + n + n * SLPEvalGLW.alloc d L P

/-- `SLPEvalGLW.time` is monotone in the length of the program. -/
theorem slpTime_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SLPEvalGLW.time d L a ≤ SLPEvalGLW.time d L b := by
  unfold SLPEvalGLW.time
  have := Nat.mul_le_mul_right (SLPEvalGLW.bodyTime d L + 2) h
  omega

/-- `SLPEvalGLW.alloc` is monotone in the length of the program. -/
theorem slpAlloc_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SLPEvalGLW.alloc d L a ≤ SLPEvalGLW.alloc d L b := by
  unfold SLPEvalGLW.alloc
  have := Nat.mul_le_mul_right (GLMulW.alloc d L) h
  omega

/-- The invariant of the loop after `k` programs. -/
def Inv (w : ℕ) (x : Data 115) {d : ℕ} (S : List (GL (Fin d) ℤ)) (progs : List SLP)
    (f q s A : ℕ) (k : ℕ) (y : Data 115) : Prop :=
  y.regs pq = q ∧ y.regs st = s ∧ y.regs pgl = x.regs pgl ∧ y.regs dd = d ∧
    y.regs beta = radix w ∧ y.regs res = f ∧ y.regs n = progs.length ∧ y.regs one = 1 ∧
    y.regs res1 = f + 1 ∧ y.regs ap = q + 2 + s * k ∧ y.regs vPg = x.regs pgl ∧
    y.regs vDd = d ∧ y.regs vBeta = radix w ∧
    f + 1 + progs.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + progs.length + k * A ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = progs.length ∧
    (∀ j (hj : j < progs.length), j < k →
      IntMatTableAt w y.mem (y.mem (f + 1 + j)) (SLP.eval S progs[j]).1 (y.regs frontier)) ∧
    ∀ j, k ≤ j → j < progs.length → y.mem (f + 1 + j) = 2 ^ w - 1

set_option maxHeartbeats 4000000 in
/-- **One program.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 115} {d L P f q s : ℕ}
    {S : List (GL (Fin d) ℤ)} {progs : List SLP}
    (hS : GLPairListAt w x.mem (x.regs pgl) S f) (hqn : q + 1 + s * progs.length ≤ f)
    (hP : ∀ k (hk : k < progs.length), q + 2 + s * k < f ∧
      SLPAt x.mem (x.mem (q + 2 + s * k)) progs[k] f ∧ progs[k].length ≤ P)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc d L P progs.length)) (y : Data 115)
    (hy : Inv w x S progs f q s (SLPEvalGLW.alloc d L P) (y.regs kk) y)
    (hlt : y.regs kk < progs.length) :
    ∃ z, ExecWithin w body y z (bodyTime d L P) ∧
      Inv w x S progs f q s (SLPEvalGLW.alloc d L P) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpq, hst, hpgl, hdd, hbeta, hres, hn, hone, hres1, hap, hvpg, hvdd, hvbeta, hlo, hhi,
    hmem, hlen, hrec, hsent⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hrec
  set A := SLPEvalGLW.alloc d L P with hA
  have hal : alloc d L P progs.length = 1 + progs.length + progs.length * A := rfl
  obtain ⟨hqk, hPk, hPl⟩ := hP k hlt
  have hkA : (k + 1) * A ≤ progs.length * A := Nat.mul_le_mul_right _ hlt
  have hkA' : k * A + A = (k + 1) * A := by ring
  have hAk : SLPEvalGLW.alloc d L progs[k].length ≤ A := slpAlloc_mono d L hPl
  have hTk : SLPEvalGLW.time d L progs[k].length ≤ SLPEvalGLW.time d L P := slpTime_mono d L hPl
  have hfF : Fits w (F + SLPEvalGLW.alloc d L progs[k].length) := hfit.of_le (by omega)
  have hffk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hsk : s * (k + 1) ≤ s * progs.length := Nat.mul_le_mul_left _ hlt
  have hsk' : s * (k + 1) = s * k + s := by ring
  have hqs : Fits w (q + 2 + s * k + s) := hfit.of_le (by omega)
  have hyq : y.mem (q + 2 + s * k) = x.mem (q + 2 + s * k) := hmem _ hqk
  have hS' : GLPairListAt w y.mem (x.regs pgl) S F :=
    (hS.mono_mem fun a ha => hmem a ha).mono (by omega)
  have hP' : SLPAt y.mem (x.mem (q + 2 + s * k)) progs[k] F :=
    (hPk.mono_mem fun a ha => hmem a ha).mono (by omega)
  unfold body
  wram_exec [hap, hyq, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 115, 98 ≤ r.val → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ vPp := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ vFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp [h₁, n₁, n₂]
  wram_call (SLPEvalGLW.exec hw (y₁.comap (natBank (k := 98) (n := 115) (by norm_num)))
      (dim := d) (L := L) (S := S) (P := progs[k]) (f := F)
      (by show y₁.regs vFr = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs vDd = d; subst hy₁; wram_simp [hvdd])
      (by show y₁.regs vBeta = radix w; subst hy₁; wram_simp [hvbeta])
      (by
        show GLPairListAt w y₁.mem (y₁.regs vPg) S F
        rw [em₁, show y₁.regs vPg = x.regs pgl by subst hy₁; wram_simp [hvpg]]
        exact hS')
      (by
        show SLPAt y₁.mem (y₁.regs vPp) progs[k] F
        rw [em₁, show y₁.regs vPp = x.mem (q + 2 + s * k) by subst hy₁; wram_simp]
        exact hP')
      hL hfF)
    renamed (natBank_injective _) with y₂ ⟨⟨hR₂, -, hlo₂, hhi₂, hmem₂, hpg₂, -, hdd₂, hbeta₂⟩,
      hout₂⟩
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs vFr = v := ⟨_, rfl⟩
  have hR₂' : GLPairAt w y₂.mem R (SLP.eval S progs[k]) F₂ := by
    rw [← hR, ← hF₂]; exact hR₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + SLPEvalGLW.alloc d L progs[k].length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 115, 98 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res1 : y₂.regs res1 = f + 1 := by
    rw [k₂ res1 (by decide), g₁ res1 (by decide) (by decide), hres1]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide), g₁ kk (by decide) (by decide), hk]
  have y₂ap : y₂.regs ap = q + 2 + s * k := by
    rw [k₂ ap (by decide), g₁ ap (by decide) (by decide), hap]
  have y₂st : y₂.regs st = s := by rw [k₂ st (by decide), g₁ st (by decide) (by decide), hst]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have hsk : y₂.mem (f + 1 + k) = 2 ^ w - 1 := by
    rw [m₂ _ (by omega)]; exact hsent k le_rfl hlt
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have hRm : IntMatTableAt w y₂.mem (y₂.mem R) (SLP.eval S progs[k]).1 F₂ := hR₂'.2.1
  have keep : ∀ {p : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}, IntMatTableAt w y₂.mem p M F₂ →
      IntMatTableAt w (Function.update y₂.mem (f + 1 + k) (y₂.mem R)) p M F₂ := fun h =>
    IntMatTableAt.congr_sent hw fF₂ h fun a ha => by
      rw [Function.update_of_ne (fun e => by subst e; omega)]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), g₁ one (by decide) (by decide), hone]
  have y₂vpg : y₂.regs vPg = x.regs pgl := by
    have h : y₂.regs vPg = y₁.regs vPg := hpg₂
    rw [h]; subst hy₁; wram_simp [hvpg]
  have y₂vdd : y₂.regs vDd = d := hdd₂
  have y₂vbeta : y₂.regs vBeta = radix w := hbeta₂
  wram_exec [hR, hF₂, y₂res1, y₂kk, y₂ap, y₂st, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c hc => ?_, ?_, fun j hj hjk => ?_, fun j hj₁ hj₂ => ?_⟩, by wram_simp [y₂kk]⟩
  · wram_simp; rw [k₂ pq (by decide), g₁ pq (by decide) (by decide), hpq]
  · wram_simp [y₂st]
  · wram_simp; rw [k₂ pgl (by decide), g₁ pgl (by decide) (by decide), hpgl]
  · wram_simp; rw [k₂ dd (by decide), g₁ dd (by decide) (by decide), hdd]
  · wram_simp; rw [k₂ beta (by decide), g₁ beta (by decide) (by decide), hbeta]
  · wram_simp; rw [k₂ res (by decide), g₁ res (by decide) (by decide), hres]
  · wram_simp; rw [k₂ n (by decide), g₁ n (by decide) (by decide), hn]
  · wram_simp [y₂one]
  · wram_simp [y₂res1]
  · wram_simp [y₂ap]; ring
  · wram_simp [y₂vpg]
  · wram_simp [y₂vdd]
  · wram_simp [y₂vbeta]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    rw [m₂ f (by omega)]
    exact hlen
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | hjk'
    · have hne : f + 1 + j ≠ f + 1 + k := by omega
      simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
      rw [m₂ (f + 1 + j) (by omega)]
      refine keep ?_
      exact ((hrec j hj hjk').mono_mem m₂).mono (by omega)
    · subst hjk'
      simp only [Data.write_mem_self]
      exact keep hRm
  · wram_simp
    rw [m₂ (f + 1 + j) (by omega)]
    exact hsent j (by omega) hj₂

set_option maxHeartbeats 2000000 in
/-- **The setup**: the sentinel, the length cell, the pointer cells filled with the sentinel, and
the inputs of the bank. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 115) {d L P f q s : ℕ}
    {S : List (GL (Fin d) ℤ)} {progs : List SLP} (hf : x.regs frontier = f)
    (hd : x.regs dd = d) (hbeta : x.regs beta = radix w) (hq : x.regs pq = q)
    (hs : x.regs st = s) (hqf : q < f) (hlen : x.mem q = progs.length)
    (hfit : Fits w (f + alloc d L P progs.length)) :
    ∃ y, ExecWithin w setup x y (4 * progs.length + 30) ∧
      Inv w x S progs f q s (SLPEvalGLW.alloc d L P) (y.regs kk) y ∧ y.regs kk = 0 := by
  have hal : alloc d L P progs.length =
      1 + progs.length + progs.length * SLPEvalGLW.alloc d L P := rfl
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + alloc d L P progs.length < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ffn : Fits w (f + 1 + progs.length) := hfit.of_le (by omega)
  have fq1 : Fits w (q + 1) := hfit.of_le (by omega)
  have fq2 : Fits w (q + 1 + 1) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hf, hq, hlen]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update x.mem f progs.length := by subst hy₁; rfl
  have hy₁fl : y₁.regs fl = f + 1 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := f + 1 + progs.length) (T := 2)
    (fun c y => f + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = f + 1 + progs.length ∧
      y.regs one = 1 ∧ (∀ e, f + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < f + 1 ∨ c ≤ e) → y.mem e = y₁.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₁.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₁fl]; omega)
    (by
      rw [hy₁fl]
      refine ⟨le_rfl, by subst hy₁; wram_simp, by subst hy₁; wram_simp,
        by subst hy₁; wram_simp, fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₁fl] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have y₂pq : y₂.regs pq = q := by rw [gregs pq (by decide)]; subst hy₁; wram_simp [hq]
  have y₂pgl : y₂.regs pgl = x.regs pgl := by rw [gregs pgl (by decide)]; subst hy₁; wram_simp
  have y₂dd : y₂.regs dd = d := by rw [gregs dd (by decide)]; subst hy₁; wram_simp [hd]
  have y₂beta : y₂.regs beta = radix w := by
    rw [gregs beta (by decide)]; subst hy₁; wram_simp [hbeta]
  wram_exec [y₂pq, g₃, y₂pgl, y₂dd, y₂beta]
  have r₂ : ∀ r : Fin 115, r ≠ fl → y₂.regs r = y₁.regs r := gregs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_,
    fun j _ hj => absurd hj (by wram_simp), fun j _ hj₂ => ?_⟩, by wram_simp⟩
  · wram_simp [y₂pq]
  · wram_simp; rw [r₂ st (by decide)]; subst hy₁; wram_simp [hs]
  · wram_simp [y₂pgl]
  · wram_simp [y₂dd]
  · wram_simp [y₂beta]
  · wram_simp; rw [r₂ res (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp; rw [r₂ n (by decide)]; subst hy₁; wram_simp [hq, hlen]
  · wram_simp [g₃]
  · wram_simp; rw [r₂ res1 (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp; omega
  · wram_simp [y₂pgl]
  · wram_simp [y₂dd]
  · wram_simp [y₂beta]
  · wram_simp; rw [r₂ frontier (by decide)]; subst hy₁; wram_simp [hf]; omega
  · wram_simp; rw [r₂ frontier (by decide)]; subst hy₁; wram_simp [hf]; omega
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₁, Function.update_of_ne (by omega)]
  · wram_simp
    rw [gmem f (Or.inl (by omega)), em₁, Function.update_self]
  · wram_simp
    exact gsent _ (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **The values of a list of programs on the word RAM.** For `w ≥ 2`, the radix in `beta`, the
dimension `d` in `dd`, generators `S` with their inverses at `pgl` (`GLPairListAt`) below the
frontier `f`, and a list at `q` (in `pq`) holding its length `|progs|` in the cell `q` and the
address of the program `progs[k]` (`SLPAt`, at most `P` instructions) in the cell `q + 2 + s k`
(`s` in `st`; `q + 1 + s |progs| ≤ f`), with every element of `⟨S⟩` of entries of at most `L`
digits, the program writes the values `progs.map (SLP.eval S)` at `f` (`GLListAt`), leaves `f` in
`res`, within `time d L P |progs|` instructions (one `SLPEvalGLW` per program). The pointer cells
are filled with the sentinel `2^w - 1` before the first evaluation, so every stored matrix stays
valid (`IntMatTableAt.congr_sent`). Memory below `f` and the registers `pgl`, `dd`, `beta`, `pq`,
`st` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 115) {d L P f q s : ℕ} {S : List (GL (Fin d) ℤ)}
    {progs : List SLP} (hf : x.regs frontier = f) (hd : x.regs dd = d)
    (hbeta : x.regs beta = radix w) (hS : GLPairListAt w x.mem (x.regs pgl) S f)
    (hq : x.regs pq = q) (hs : x.regs st = s) (hqn : q + 1 + s * progs.length ≤ f)
    (hlen : x.mem q = progs.length)
    (hP : ∀ k (hk : k < progs.length), q + 2 + s * k < f ∧
      SLPAt x.mem (x.mem (q + 2 + s * k)) progs[k] f ∧ progs[k].length ≤ P)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc d L P progs.length)) :
    ∃ y, ExecWithin w program x y (time d L P progs.length) ∧ y.regs res = f ∧
      GLListAt w y.mem f (progs.map (SLP.eval S)) (y.regs frontier) ∧
      f + 1 + progs.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d L P progs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pgl = x.regs pgl ∧ y.regs dd = d ∧
      y.regs beta = radix w ∧ y.regs pq = q ∧ y.regs st = s := by
  have hal : alloc d L P progs.length =
      1 + progs.length + progs.length * SLPEvalGLW.alloc d L P := rfl
  obtain ⟨y₁, hy₁, hI₁, hkk₁⟩ := setup_exec (S := S) hw x hf hd hbeta hq hs (by omega) hlen hfit
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, g₅, g₆, -, -, -, -, -, -, -, glo, ghi, gmem, glen, grec, -⟩,
      -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body)
      (Inv w x S progs f q s (SLPEvalGLW.alloc d L P)) (fun y hy => hy.2.2.2.2.2.2.1)
      (body_step hw hS hqn hP hL hfit) (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.of_execWithin hy₂ ?_
  refine ⟨by unfold time; omega, g₆, ⟨by simpa using glo, by simpa using glen,
    fun k hk => ?_⟩, glo, by rw [hal]; omega, gmem, g₃, g₄, g₅, g₁, g₂⟩
  have hk' : k < progs.length := by simpa using hk
  simpa using grec k hk' hk'

end EvalProgsW


/-! ### The encoded orbit search and its Schreier generators -/

namespace StabSearchW

open PairStabW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

section Regs

variable {M : ℕ}

/-- `EncGensW.n` in the bank. -/
abbrev eN : Fin (52 + M + 10) := ⟨0, by omega⟩
/-- `EncGensW.frontier` in the bank. -/
abbrev eFr : Fin (52 + M + 10) := ⟨1, by omega⟩
/-- `EncGensW.res` in the bank. -/
abbrev eRes : Fin (52 + M + 10) := ⟨2, by omega⟩
/-- `ActOrbitW.pS` in the bank. -/
abbrev aPS : Fin (52 + M + 10) := ⟨20, by omega⟩
/-- `ActOrbitW.px0` in the bank. -/
abbrev aPx0 : Fin (52 + M + 10) := ⟨21, by omega⟩
/-- `ActOrbitW.pc` in the bank. -/
abbrev aPc : Fin (52 + M + 10) := ⟨22, by omega⟩
/-- `ActOrbitW.nn` in the bank. -/
abbrev aNn : Fin (52 + M + 10) := ⟨23, by omega⟩
/-- `ActOrbitW.beta` in the bank. -/
abbrev aBeta : Fin (52 + M + 10) := ⟨24, by omega⟩
/-- `ActOrbitW.half` in the bank. -/
abbrev aHalf : Fin (52 + M + 10) := ⟨25, by omega⟩
/-- `ActOrbitW.frontier` in the bank. -/
abbrev aFr : Fin (52 + M + 10) := ⟨26, by omega⟩
/-- `ActOrbitW.res` in the bank. -/
abbrev aRes : Fin (52 + M + 10) := ⟨27, by omega⟩
/-- `ActOrbitW.out` in the bank. -/
abbrev aOut : Fin (52 + M + 10) := ⟨50, by omega⟩
/-- Input: the generators (only their number, in the first cell, is read; preserved). -/
abbrev pgl : Fin (52 + M + 10) := ⟨52 + M, by omega⟩
/-- Input: the initial point (preserved). -/
abbrev px0 : Fin (52 + M + 10) := ⟨52 + M + 1, by omega⟩
/-- Input: the context of the test (preserved). -/
abbrev pc : Fin (52 + M + 10) := ⟨52 + M + 2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (52 + M + 10) := ⟨52 + M + 3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (52 + M + 10) := ⟨52 + M + 4, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (52 + M + 10) := ⟨52 + M + 5, by omega⟩
/-- Output: the orbit list (`ActListAt`). -/
abbrev orb : Fin (52 + M + 10) := ⟨52 + M + 6, by omega⟩
/-- Output: the Schreier generators with their programs (`PermProgListAt`). -/
abbrev sch : Fin (52 + M + 10) := ⟨52 + M + 7, by omega⟩
/-- The number of generators. -/
abbrev n : Fin (52 + M + 10) := ⟨52 + M + 8, by omega⟩
/-- Scratch. -/
abbrev t : Fin (52 + M + 10) := ⟨52 + M + 9, by omega⟩

end Regs

/-- **The encoded orbit search with its Schreier generators**: the encoded generators
(`EncGensW`), the orbit search (`ActOrbitW.program`) and the Schreier phase (`schPhase`) in one
bank, keeping the address of the orbit list. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (52 + ActOrbitW.bk Ca Ce + 10) := ram[
  n ← *pgl; eN ← n; eFr ← frontier;
  ⟪EncGensW.program.rename (natBank (by omega))⟫;
  frontier ← eFr; t ← eRes;
  aPS ← t; aPx0 ← px0; aPc ← pc; aNn ← n; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪(ActOrbitW.program Ca Ce).rename (natBank (by omega))⟫;
  orb ← aRes;
  ⟪(ActOrbitW.schPhase Ca Ce).rename (natBank (by omega))⟫;
  sch ← aOut; frontier ← aFr ]

/-- The instruction bound (`N` generators, context of size `cs`, points of size `s`, an orbit
list of `ℓ` points). -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ : ℕ) : ℕ :=
  EncGensW.time N + ActOrbitW.stabTime Ca Ce N N cs s ℓ + 20

/-- The cells used. -/
def alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ : ℕ) : ℕ :=
  EncGensW.alloc N + ActOrbitW.stabAlloc Ca Ce N N cs s ℓ

set_option maxHeartbeats 4000000 in
/-- **The encoded orbit search on the word RAM.** With the number `N` of generators in the cell at
`pgl`, the initial point `x₀` at `px0` and the context `c` at `pc` below the frontier `f`, no more
productive rounds than `fuel`, and the orbit list closed under the generators (`hcl`), the program
writes the encoded generators `encGens N`, the orbit list `actOrbit act (rel c) (encGens N) x₀ fuel`
(`ActListAt`, at `orb`) and its Schreier generators with their programs (`PermProgListAt`, at
`sch`), within `time … ℓ` instructions for `ℓ` the length of the orbit list (never the fuel). -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + ActOrbitW.bk Ca Ce + 10)) {N f : ℕ} {c : Cx N} {x₀ : X N} {fuel : ℕ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hn : x.mem (x.regs pgl) = N)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfuel : ∀ j, ActProductive act (rel c) (encGens N) [(x₀, [])] j → j < fuel)
    (hcl : ∀ e ∈ actOrbit act (rel c) (encGens N) x₀ fuel, ∀ (i : ℕ)
      (hi : i < (encGens N).length), ∃ e' ∈ actOrbit act (rel c) (encGens N) x₀ fuel,
        rel c (act (encGens N)[i] e.1) e'.1 = true)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀)
      (actOrbit act (rel c) (encGens N) x₀ fuel).length)) :
    ∃ y, ExecWithin w (program Ca Ce) x y (time Ca Ce N (RC.size c) (R.size x₀)
        (actOrbit act (rel c) (encGens N) x₀ fuel).length) ∧
      ActListAt R w y.mem (y.regs orb) (encGens N) (actOrbit act (rel c) (encGens N) x₀ fuel)
        (y.regs frontier) ∧
      PermProgListAt w y.mem (y.regs sch) (actSchreier act (rel c) (encGens N) x₀ fuel)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀)
        (actOrbit act (rel c) (encGens N) x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs px0 = x.regs px0 ∧
      y.regs pc = x.regs pc ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set L := actOrbit act (rel c) (encGens N) x₀ fuel with hLdef
  set ℓ := L.length with hℓ
  have hal : alloc Ca Ce N (RC.size c) (R.size x₀) ℓ = EncGensW.alloc N +
      (ActOrbitW.alloc Ca Ce N (RC.size c) (R.size x₀) ℓ +
        ActOrbitW.schAlloc Ca Ce N (RC.size c) (R.size x₀) (ℓ * N) (2 * ℓ)) := rfl
  have hT : time Ca Ce N (RC.size c) (R.size x₀) ℓ = EncGensW.time N +
      (ActOrbitW.time Ca Ce N N (RC.size c) (R.size x₀) ℓ +
        ActOrbitW.schTime Ca Ce N N (RC.size c) (R.size x₀) ℓ (2 * ℓ)) + 20 := rfl
  have hEA : EncGensW.alloc N = 1 + N + N * (N + 1) := rfl
  unfold program
  wram_exec [hn]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (EncGensW.exec (y₁.comap (natBank (k := 11) (n := 52 + ActOrbitW.bk Ca Ce + 10)
      (by omega))) (N := N) (f := f)
      (by show y₁.regs eN = N; subst hy₁; wram_simp [hn])
      (by show y₁.regs eFr = f; subst hy₁; wram_simp [hf])
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hPL₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs eRes = f := hres₂
  have hfr₂' : y₂.regs eFr = f + EncGensW.alloc N := hfr₂
  have hPL₂' : PermListAt w y₂.mem f (encGens N) (f + EncGensW.alloc N) := by
    rw [← hfr₂']; exact hPL₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have k₂ : ∀ r : Fin (52 + ActOrbitW.bk Ca Ce + 10), 52 + ActOrbitW.bk Ca Ce ≤ r.val →
      y₂.regs r = y₁.regs r := fun r hr => hout₂ r (natBank_ne _ (by omega))
  have y₂n : y₂.regs n = N := by rw [k₂ n (by simp)]; subst hy₁; wram_simp [hn]
  have y₂px0 : y₂.regs px0 = x.regs px0 := by rw [k₂ px0 (by simp)]; subst hy₁; wram_simp
  have y₂pc : y₂.regs pc = x.regs pc := by rw [k₂ pc (by simp)]; subst hy₁; wram_simp
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  set F₂ := f + EncGensW.alloc N with hF₂
  wram_exec [hfr₂', hres₂', y₂n, y₂px0, y₂pc, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hx₀₃ : R.At w y₃.mem (x.regs px0) x₀ F₂ := by
    rw [em₃]; exact R.mono (R.mono_mem hx₀ fun a ha => m₂ a ha) (by omega)
  have hc₃ : RC.At w y₃.mem (x.regs pc) c F₂ := by
    rw [em₃]; exact RC.mono (RC.mono_mem hc fun a ha => m₂ a ha) (by omega)
  have hS₃ : PermListAt w y₃.mem f (encGens N) F₂ := by rw [em₃]; exact hPL₂'
  have hfA : Fits w (F₂ + ActOrbitW.alloc Ca Ce N (RC.size c) (R.size x₀) ℓ) :=
    hfit.of_le (by omega)
  wram_call (ActOrbitW.exec Ca Ce hw (y₃.comap (natBank (k := 52 + ActOrbitW.bk Ca Ce)
      (n := 52 + ActOrbitW.bk Ca Ce + 10) (by omega))) (N := N) (f := F₂) (S := encGens N)
      (c := c) (x₀ := x₀) (fuel := fuel)
      (by show y₃.regs aFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs aNn = N; subst hy₃; wram_simp)
      (by show y₃.regs aBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs aHalf = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs aPS) (encGens N) F₂; subst hy₃; wram_simp; exact hS₃)
      (by show R.At w y₃.mem (y₃.regs aPx0) x₀ F₂; subst hy₃; wram_simp; exact hx₀₃)
      (by show RC.At w y₃.mem (y₃.regs aPc) c F₂; subst hy₃; wram_simp; exact hc₃)
      hfuel hfA)
    renamed (natBank_injective _) with y₄
      ⟨⟨hL₄, hlo₄, hhi₄, hm₄, hpS₄, hpx₄, hpc₄, hnn₄, hbeta₄, hhalf₄⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs aFr = v := ⟨_, rfl⟩
  have hL₄' : ActListAt R w y₄.mem (y₄.regs aRes) (encGens N) L F₄ := by rw [← hF₄]; exact hL₄
  have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + ActOrbitW.alloc Ca Ce N (RC.size c) (R.size x₀) ℓ := by
    rw [← hF₄]; exact hhi₄
  have hm₄' : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have hpS₄' : y₄.regs aPS = f := by
    have h : y₄.regs aPS = y₃.regs aPS := hpS₄
    rw [h]; subst hy₃; wram_simp [hres₂']
  have hpc₄' : y₄.regs aPc = x.regs pc := by
    have h : y₄.regs aPc = y₃.regs aPc := hpc₄
    rw [h]; subst hy₃; wram_simp [y₂pc]
  have hnn₄' : y₄.regs aNn = N := hnn₄
  have hbeta₄' : y₄.regs aBeta = radix w := hbeta₄
  have hhalf₄' : y₄.regs aHalf = w / 2 := hhalf₄
  have k₄ : ∀ r : Fin (52 + ActOrbitW.bk Ca Ce + 10), 52 + ActOrbitW.bk Ca Ce ≤ r.val →
      y₄.regs r = y₃.regs r := fun r hr => hout₄ r (natBank_ne _ hr)
  wram_exec
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hok := PairStabW.actOK_actOrbit (act := act (N := N)) (r := rel c) (S := encGens N)
    (sz := R.size) (fun g p => Ca.size_act g p) x₀ fuel
  have hfS : Fits w (F₄ + ActOrbitW.schAlloc Ca Ce N (RC.size c) (R.size x₀)
      (ℓ * (encGens N).length) (2 * ℓ)) := by
    rw [length_encGens]; exact hfit.of_le (by omega)
  have hS₅ : PermListAt w y₅.mem f (encGens N) F₄ := by
    rw [em₅]; exact (hPL₂'.mono_mem fun a ha => by rw [hm₄' a ha]).mono hlo₄'
  have hc₅ : RC.At w y₅.mem (x.regs pc) c F₄ := by
    rw [em₅]; exact RC.mono (RC.mono_mem hc fun a ha => by rw [hm₄' a (by omega), m₂ a ha])
      (by omega)
  wram_call (ActOrbitW.schExec Ca Ce hw (y₅.comap (natBank (k := 52 + ActOrbitW.bk Ca Ce)
      (n := 52 + ActOrbitW.bk Ca Ce + 10) (by omega))) (N := N) (f := F₄) (S := encGens N)
      (c := c) (L := L) (s₀ := R.size x₀) (P := 2 * ℓ)
      (by show y₅.regs aFr = F₄; subst hy₅; wram_simp [hF₄])
      (by show y₅.regs aNn = N; subst hy₅; wram_simp [hnn₄'])
      (by show y₅.regs aBeta = radix w; subst hy₅; wram_simp [hbeta₄'])
      (by show y₅.regs aHalf = w / 2; subst hy₅; wram_simp [hhalf₄'])
      (by
        show PermListAt w y₅.mem (y₅.regs aPS) (encGens N) F₄
        rw [show y₅.regs aPS = f by subst hy₅; wram_simp [hpS₄']]; exact hS₅)
      (by
        show RC.At w y₅.mem (y₅.regs aPc) c F₄
        rw [show y₅.regs aPc = x.regs pc by subst hy₅; wram_simp [hpc₄']]; exact hc₅)
      (by
        show ActListAt R w y₅.mem (y₅.regs aRes) (encGens N) L F₄
        rw [em₅, show y₅.regs aRes = y₄.regs aRes by subst hy₅; wram_simp]; exact hL₄')
      hok.prog_le_length hok.size hcl hfS)
    renamed (natBank_injective _) with y₆
      ⟨⟨hP₆, hout₆', hhi₆, hm₆, -, -, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs aFr = v := ⟨_, rfl⟩
  have hP₆' : PermProgListAt w y₆.mem (y₆.regs aOut) (actSchreier act (rel c) (encGens N) x₀ fuel)
      F₆ := by rw [← hF₆]; exact hP₆
  have hout₆'' : y₆.regs aOut = F₄ := hout₆'
  have hhi₆' : F₆ ≤ F₄ + ActOrbitW.schAlloc Ca Ce N (RC.size c) (R.size x₀)
      (ℓ * (encGens N).length) (2 * ℓ) := by rw [← hF₆]; exact hhi₆
  have hlo₆ : F₄ ≤ F₆ := by have := hP₆'.1; omega
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have k₆ : ∀ r : Fin (52 + ActOrbitW.bk Ca Ce + 10), 52 + ActOrbitW.bk Ca Ce ≤ r.val →
      y₆.regs r = y₅.regs r := fun r hr => hout₆ r (natBank_ne _ hr)
  have hTT : ActOrbitW.time Ca Ce N (encGens N).length (RC.size c) (R.size x₀)
        (actOrbit act (rel c) (encGens N) x₀ fuel).length +
      ActOrbitW.schTime Ca Ce N (encGens N).length (RC.size c) (R.size x₀) L.length (2 * ℓ) =
      ActOrbitW.time Ca Ce N N (RC.size c) (R.size x₀) ℓ +
        ActOrbitW.schTime Ca Ce N N (RC.size c) (R.size x₀) ℓ (2 * ℓ) := by
    simp only [length_encGens]; rfl
  have hlenE : (encGens N).length = N := length_encGens N
  rw [hlenE] at hhi₆'
  have y₆orb : y₆.regs orb = y₄.regs aRes := by
    rw [k₆ orb (by simp)]; subst hy₅; wram_simp
  wram_exec [hout₆'', hF₆]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [y₆orb]
    exact (hL₄'.mono_mem fun a ha => hm₆' a ha).mono hlo₆
  · wram_simp; rw [hout₆''] at hP₆'; exact hP₆'
  · wram_simp
    rw [hm₆' a (by omega), hm₄' a (by omega), m₂ a ha]
  · wram_simp; rw [k₆ pgl (by simp)]; subst hy₅; wram_simp
    rw [k₄ pgl (by simp)]; subst hy₃; wram_simp; rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₆ px0 (by simp)]; subst hy₅; wram_simp
    rw [k₄ px0 (by simp)]; subst hy₃; wram_simp [y₂px0]
  · wram_simp; rw [k₆ pc (by simp)]; subst hy₅; wram_simp
    rw [k₄ pc (by simp)]; subst hy₃; wram_simp [y₂pc]
  · wram_simp; rw [k₆ beta (by simp)]; subst hy₅; wram_simp
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  · wram_simp; rw [k₆ half (by simp)]; subst hy₅; wram_simp
    rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]

end StabSearchW


/-! ### The values of the orbit and Schreier programs, and the pruning -/

namespace StabValsW

open TupleTransporterW

variable {O : MembershipOracle}

section Regs

variable {C : MembershipCode O}

/-- `EvalProgsW.pq` in the bank. -/
abbrev vPq : Fin (C.r + 127) := ⟨98, by omega⟩
/-- `EvalProgsW.st` in the bank. -/
abbrev vSt : Fin (C.r + 127) := ⟨99, by omega⟩
/-- `EvalProgsW.pgl` in the bank. -/
abbrev vPgl : Fin (C.r + 127) := ⟨100, by omega⟩
/-- `EvalProgsW.dd` in the bank. -/
abbrev vDd : Fin (C.r + 127) := ⟨101, by omega⟩
/-- `EvalProgsW.beta` in the bank. -/
abbrev vBeta : Fin (C.r + 127) := ⟨102, by omega⟩
/-- `EvalProgsW.frontier` in the bank. -/
abbrev vFr : Fin (C.r + 127) := ⟨103, by omega⟩
/-- `EvalProgsW.res` in the bank. -/
abbrev vRes : Fin (C.r + 127) := ⟨104, by omega⟩
/-- `MatPruneW.pl` in the bank. -/
abbrev mPl : Fin (C.r + 127) := ⟨C.r + 58, by omega⟩
/-- `MatPruneW.beta` in the bank. -/
abbrev mBeta : Fin (C.r + 127) := ⟨C.r + 59, by omega⟩
/-- `MatPruneW.half` in the bank. -/
abbrev mHalf : Fin (C.r + 127) := ⟨C.r + 60, by omega⟩
/-- `MatPruneW.frontier` in the bank. -/
abbrev mFr : Fin (C.r + 127) := ⟨C.r + 61, by omega⟩
/-- `MatPruneW.res` in the bank. -/
abbrev mRes : Fin (C.r + 127) := ⟨C.r + 62, by omega⟩
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin (C.r + 127) := ⟨C.r + 115, by omega⟩
/-- Input: the orbit list (programs at stride `3`). -/
abbrev po : Fin (C.r + 127) := ⟨C.r + 116, by omega⟩
/-- Input: the Schreier list (programs at stride `2`). -/
abbrev ps : Fin (C.r + 127) := ⟨C.r + 117, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (C.r + 127) := ⟨C.r + 118, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 127) := ⟨C.r + 119, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 127) := ⟨C.r + 120, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (C.r + 127) := ⟨C.r + 121, by omega⟩
/-- Output: the pruned values of the Schreier programs (`GLListAt`). -/
abbrev res1 : Fin (C.r + 127) := ⟨C.r + 122, by omega⟩
/-- Output: the values of the orbit programs (`GLListAt`). -/
abbrev res2 : Fin (C.r + 127) := ⟨C.r + 123, by omega⟩
/-- The constant `3`. -/
abbrev three : Fin (C.r + 127) := ⟨C.r + 124, by omega⟩
/-- The constant `2`. -/
abbrev two : Fin (C.r + 127) := ⟨C.r + 125, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 127) := ⟨C.r + 126, by omega⟩

end Regs

/-- **The values of `stabF`**: the orbit programs evaluated on the generators (`EvalProgsW`,
stride `3`), the Schreier programs evaluated on the generators (`EvalProgsW`, stride `2`), and
the pruning of the latter (`MatPruneW`). -/
def program (C : MembershipCode O) : Code .standard (C.r + 127) := ram[
  three ← #3; two ← #2;
  vPq ← po; vSt ← three; vPgl ← pgl; vDd ← dd; vBeta ← beta; vFr ← frontier;
  ⟪EvalProgsW.program.rename (natBank (by omega))⟫;
  res2 ← vRes; frontier ← vFr;
  vPq ← ps; vSt ← two; vPgl ← pgl; vDd ← dd; vBeta ← beta; vFr ← frontier;
  ⟪EvalProgsW.program.rename (natBank (by omega))⟫;
  t ← vRes; frontier ← vFr;
  mPl ← t; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪(MatPruneW.program C).rename (natBank (by omega))⟫;
  res1 ← mRes; frontier ← mFr ]

/-- The instruction bound (`n₁` orbit programs of at most `P₁` instructions, `n₂` Schreier
programs of at most `P₂` instructions). -/
def time (C : MembershipCode O) (d L P₁ P₂ n₁ n₂ : ℕ) : ℕ :=
  EvalProgsW.time d L P₁ n₁ + EvalProgsW.time d L P₂ n₂ + MatPruneW.time C n₂ d L + 40

/-- The cells used. -/
def alloc (C : MembershipCode O) (d L P₁ P₂ n₁ n₂ : ℕ) : ℕ :=
  EvalProgsW.alloc d L P₁ n₁ + EvalProgsW.alloc d L P₂ n₂ + MatPruneW.alloc C n₂ d

set_option maxHeartbeats 4000000 in
/-- **The values of `stabF` on the word RAM.** With the generators `S` with their inverses at
`pgl` (`GLPairListAt`), a list at `qo` (in `po`) holding the orbit programs `progs₁` at stride `3`
and a list at `qs` (in `ps`) holding the Schreier programs `progs₂` at stride `2` (as `ActListAt` and
`PermProgListAt` hold them), all below the frontier `f`, and every element of `⟨S⟩` of entries of
at most `L` digits, the program writes `matPrune O [] (progs₂.map (SLP.eval S))` (at `res1`) and
`progs₁.map (SLP.eval S)` (at `res2`), as `GLListAt`, within `time C d L P₁ P₂ |progs₁| |progs₂|`
instructions. Memory below `f` and the registers `pgl`, `dd`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 127)) {d L P₁ P₂ f qo qs : ℕ}
    {S : List (GL (Fin d) ℤ)} {progs₁ progs₂ : List SLP} (hf : x.regs frontier = f)
    (hd : x.regs dd = d) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLPairListAt w x.mem (x.regs pgl) S f)
    (hqo : x.regs po = qo) (hqon : qo + 1 + 3 * progs₁.length ≤ f)
    (hlen₁ : x.mem qo = progs₁.length)
    (hP₁ : ∀ k (hk : k < progs₁.length), qo + 2 + 3 * k < f ∧
      SLPAt x.mem (x.mem (qo + 2 + 3 * k)) progs₁[k] f ∧ progs₁[k].length ≤ P₁)
    (hqs : x.regs ps = qs) (hqsn : qs + 1 + 2 * progs₂.length ≤ f)
    (hlen₂ : x.mem qs = progs₂.length)
    (hP₂ : ∀ k (hk : k < progs₂.length), qs + 2 + 2 * k < f ∧
      SLPAt x.mem (x.mem (qs + 2 + 2 * k)) progs₂[k] f ∧ progs₂[k].length ≤ P₂)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C d L P₁ P₂ progs₁.length progs₂.length)) :
    ∃ y, ExecWithin w (program C) x y (time C d L P₁ P₂ progs₁.length progs₂.length) ∧
      GLListAt w y.mem (y.regs res1) (matPrune O [] (progs₂.map (SLP.eval S))) (y.regs frontier) ∧
      GLListAt w y.mem (y.regs res2) (progs₁.map (SLP.eval S)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C d L P₁ P₂ progs₁.length progs₂.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs dd = d ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc C d L P₁ P₂ progs₁.length progs₂.length =
      EvalProgsW.alloc d L P₁ progs₁.length + EvalProgsW.alloc d L P₂ progs₂.length +
        MatPruneW.alloc C progs₂.length d := rfl
  have hT : time C d L P₁ P₂ progs₁.length progs₂.length =
      EvalProgsW.time d L P₁ progs₁.length + EvalProgsW.time d L P₂ progs₂.length +
        MatPruneW.time C progs₂.length d L + 40 := rfl
  have hA₁ : EvalProgsW.alloc d L P₁ progs₁.length =
      1 + progs₁.length + progs₁.length * SLPEvalGLW.alloc d L P₁ := rfl
  have hA₂ : EvalProgsW.alloc d L P₂ progs₂.length =
      1 + progs₂.length + progs₂.length * SLPEvalGLW.alloc d L P₂ := rfl
  have f3 : Fits w 3 := hfit.of_le (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (EvalProgsW.exec hw (y₁.comap (natBank (k := 115) (n := C.r + 127) (by omega)))
      (d := d) (L := L) (P := P₁) (f := f) (q := qo) (s := 3) (S := S) (progs := progs₁)
      (by show y₁.regs vFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs vDd = d; subst hy₁; wram_simp [hd])
      (by show y₁.regs vBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by
        show GLPairListAt w y₁.mem (y₁.regs vPgl) S f
        rw [em₁, show y₁.regs vPgl = x.regs pgl by subst hy₁; wram_simp]; exact hS)
      (by show y₁.regs vPq = qo; subst hy₁; wram_simp [hqo])
      (by show y₁.regs vSt = 3; subst hy₁; wram_simp)
      hqon (by show y₁.mem qo = progs₁.length; rw [em₁]; exact hlen₁)
      (fun k hk => by simp only [Data.comap_mem, em₁]; exact hP₁ k hk) hL (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs vFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs vRes = f := hres₂
  have hV₂' : GLListAt w y₂.mem f (progs₁.map (SLP.eval S)) F₂ := by rw [← hF₂]; exact hV₂
  have hlo₂' : f + 1 + progs₁.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + EvalProgsW.alloc d L P₁ progs₁.length := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have k₂ : ∀ r : Fin (C.r + 127), C.r + 115 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  have y₂pgl : y₂.regs pgl = x.regs pgl := by rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  have y₂ps : y₂.regs ps = qs := by rw [k₂ ps (by simp)]; subst hy₁; wram_simp [hqs]
  have y₂dd : y₂.regs dd = d := by rw [k₂ dd (by simp)]; subst hy₁; wram_simp [hd]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by simp)]; subst hy₁; wram_simp
  wram_exec [hres₂', hF₂, y₂ps, y₂two, y₂pgl, y₂dd, y₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (EvalProgsW.exec hw (y₃.comap (natBank (k := 115) (n := C.r + 127) (by omega)))
      (d := d) (L := L) (P := P₂) (f := F₂) (q := qs) (s := 2) (S := S) (progs := progs₂)
      (by show y₃.regs vFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs vDd = d; subst hy₃; wram_simp [y₂dd])
      (by show y₃.regs vBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by
        show GLPairListAt w y₃.mem (y₃.regs vPgl) S F₂
        rw [em₃, show y₃.regs vPgl = x.regs pgl by subst hy₃; wram_simp [y₂pgl]]
        exact (hS.mono_mem fun a ha => m₂ a ha).mono (by omega))
      (by show y₃.regs vPq = qs; subst hy₃; wram_simp [y₂ps])
      (by show y₃.regs vSt = 2; subst hy₃; wram_simp)
      (by omega) (by show y₃.mem qs = progs₂.length; rw [em₃, m₂ qs (by omega)]; exact hlen₂)
      (fun k hk => by
        obtain ⟨h₁, h₂, h₃⟩ := hP₂ k hk
        simp only [Data.comap_mem]
        refine ⟨by omega, ?_, h₃⟩
        rw [em₃, m₂ _ h₁]
        exact (h₂.mono_mem fun a ha => m₂ a ha).mono (by omega))
      hL (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hV₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs vFr = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs vRes = F₂ := hres₄
  have hV₄' : GLListAt w y₄.mem F₂ (progs₂.map (SLP.eval S)) F₄ := by rw [← hF₄]; exact hV₄
  have hlo₄' : F₂ + 1 + progs₂.length ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + EvalProgsW.alloc d L P₂ progs₂.length := by rw [← hF₄]; exact hhi₄
  have m₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have k₄ : ∀ r : Fin (C.r + 127), C.r + 115 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r (natBank_ne _ (by omega))
  have y₄beta : y₄.regs beta = radix w := by rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]
  wram_exec [hres₄', hF₄, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hLv : ∀ h ∈ progs₂.map (SLP.eval S), ∀ i j, digitLen w (h.1 i j).natAbs ≤ L := by
    intro h hh i j
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hh
    exact hL _ (SLP.eval_mem_closure S p) i j
  wram_call (MatPruneW.exec C hw (y₅.comap (natBank (k := C.r + 72) (n := C.r + 127)
      (by omega))) (d := d) (S := progs₂.map (SLP.eval S)) (f := F₄) (L := L)
      (by show y₅.regs mBeta = radix w; subst hy₅; wram_simp [y₄beta])
      (by show y₅.regs mHalf = w / 2; subst hy₅; wram_simp [y₄half])
      (by show y₅.regs mFr = F₄; subst hy₅; wram_simp)
      (by
        show GLListAt w y₅.mem (y₅.regs mPl) (progs₂.map (SLP.eval S)) F₄
        rw [em₅, show y₅.regs mPl = F₂ by subst hy₅; wram_simp]; exact hV₄')
      hLv (by simpa using hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hM₆, hlo₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs mFr = v := ⟨_, rfl⟩
  have hres₆' : y₆.regs mRes = F₄ := hres₆
  have hM₆' : GLListAt w y₆.mem F₄ (matPrune O [] (progs₂.map (SLP.eval S))) F₆ := by
    rw [← hF₆]; exact hM₆
  have hlo₆' : F₄ + 1 + (progs₂.map (SLP.eval S)).length ≤ F₆ := by rw [← hF₆]; exact hlo₆
  have hhi₆' : F₆ ≤ F₄ + MatPruneW.alloc C (progs₂.map (SLP.eval S)).length d := by
    rw [← hF₆]; exact hhi₆
  rw [List.length_map] at hlo₆' hhi₆'
  have m₆ : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  have k₆ : ∀ r : Fin (C.r + 127), C.r + 115 ≤ r.val → y₆.regs r = y₅.regs r :=
    fun r hr => hout₆ r (natBank_ne _ (by omega))
  have hTM : MatPruneW.time C (progs₂.map (SLP.eval S)).length d L =
      MatPruneW.time C progs₂.length d L := by rw [List.length_map]
  have y₆res2 : y₆.regs res2 = f := by
    rw [k₆ res2 (by simp)]; subst hy₅; wram_simp
    rw [k₄ res2 (by simp)]; subst hy₃; wram_simp [hres₂']
  wram_exec [hres₆', hF₆, y₆res2]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact hM₆'
  · wram_simp [y₆res2]
    exact ((hV₂'.mono_mem fun a ha => by rw [m₆ a (by omega), m₄ a ha]).mono (by omega))
  · wram_simp; rw [m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  · wram_simp; rw [k₆ pgl (by simp)]; subst hy₅; wram_simp
    rw [k₄ pgl (by simp)]; subst hy₃; wram_simp [y₂pgl]
  · wram_simp; rw [k₆ dd (by simp)]; subst hy₅; wram_simp
    rw [k₄ dd (by simp)]; subst hy₃; wram_simp [y₂dd]
  · wram_simp; rw [k₆ beta (by simp)]; subst hy₅; wram_simp [y₄beta]
  · wram_simp; rw [k₆ half (by simp)]; subst hy₅; wram_simp [y₄half]

end StabValsW


/-! ### The stabilizer of a point by encoded orbit search -/

namespace StabFW

open PairStabW TupleTransporterW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {O : MembershipOracle}

/-- The size of the bank shared by `StabSearchW` and `StabValsW`. -/
def bank (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) : ℕ :=
  max (52 + ActOrbitW.bk Ca Ce + 10) (C.r + 127)

/-- `StabSearchW` fits in the bank. -/
theorem le_bank_search (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) :
    52 + ActOrbitW.bk Ca Ce + 10 ≤ bank Ca Ce C + 11 := by unfold bank; omega

/-- `StabValsW` fits in the bank. -/
theorem le_bank_vals (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) :
    C.r + 127 ≤ bank Ca Ce C + 11 := by unfold bank; omega

section Regs

variable {Ca : ActCode R act} {Ce : EqvCode R RC rel} {C : MembershipCode O}

/-- `StabSearchW.pgl` in the bank. -/
abbrev sPgl : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce, by unfold bank; omega⟩
/-- `StabSearchW.px0` in the bank. -/
abbrev sPx0 : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 1, by unfold bank; omega⟩
/-- `StabSearchW.pc` in the bank. -/
abbrev sPc : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 2, by unfold bank; omega⟩
/-- `StabSearchW.beta` in the bank. -/
abbrev sBeta : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 3, by unfold bank; omega⟩
/-- `StabSearchW.half` in the bank. -/
abbrev sHalf : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 4, by unfold bank; omega⟩
/-- `StabSearchW.frontier` in the bank. -/
abbrev sFr : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 5, by unfold bank; omega⟩
/-- `StabSearchW.orb` in the bank. -/
abbrev sOrb : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 6, by unfold bank; omega⟩
/-- `StabSearchW.sch` in the bank. -/
abbrev sSch : Fin (bank Ca Ce C + 11) := ⟨52 + ActOrbitW.bk Ca Ce + 7, by unfold bank; omega⟩
/-- `StabValsW.pgl` in the bank. -/
abbrev vPgl : Fin (bank Ca Ce C + 11) := ⟨C.r + 115, by unfold bank; omega⟩
/-- `StabValsW.po` in the bank. -/
abbrev vPo : Fin (bank Ca Ce C + 11) := ⟨C.r + 116, by unfold bank; omega⟩
/-- `StabValsW.ps` in the bank. -/
abbrev vPs : Fin (bank Ca Ce C + 11) := ⟨C.r + 117, by unfold bank; omega⟩
/-- `StabValsW.dd` in the bank. -/
abbrev vDd : Fin (bank Ca Ce C + 11) := ⟨C.r + 118, by unfold bank; omega⟩
/-- `StabValsW.beta` in the bank. -/
abbrev vBeta : Fin (bank Ca Ce C + 11) := ⟨C.r + 119, by unfold bank; omega⟩
/-- `StabValsW.half` in the bank. -/
abbrev vHalf : Fin (bank Ca Ce C + 11) := ⟨C.r + 120, by unfold bank; omega⟩
/-- `StabValsW.frontier` in the bank. -/
abbrev vFr : Fin (bank Ca Ce C + 11) := ⟨C.r + 121, by unfold bank; omega⟩
/-- `StabValsW.res1` in the bank. -/
abbrev vRes1 : Fin (bank Ca Ce C + 11) := ⟨C.r + 122, by unfold bank; omega⟩
/-- `StabValsW.res2` in the bank. -/
abbrev vRes2 : Fin (bank Ca Ce C + 11) := ⟨C.r + 123, by unfold bank; omega⟩
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C, by omega⟩
/-- Input: the initial point (preserved). -/
abbrev px0 : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 1, by omega⟩
/-- Input: the context of the test (preserved). -/
abbrev pc : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 2, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 5, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 6, by omega⟩
/-- Output: the generators of the stabilizer (`GLListAt`). -/
abbrev res1 : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 7, by omega⟩
/-- Output: the transversal (`GLListAt`). -/
abbrev res2 : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 8, by omega⟩
/-- Scratch: the orbit list. -/
abbrev t₁ : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 9, by omega⟩
/-- Scratch: the Schreier list. -/
abbrev t₂ : Fin (bank Ca Ce C + 11) := ⟨bank Ca Ce C + 10, by omega⟩

end Regs

/-- **The stabilizer of a point by encoded orbit search** (refines `stabF` through
`stabF_fst_enc`, `stabF_snd_enc`): the encoded search with its Schreier generators
(`StabSearchW`), then the values of the programs and the pruning (`StabValsW`). The program
depends only on the cited codes `Ca`, `Ce`, `C`. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) :
    Code .standard (bank Ca Ce C + 11) := ram[
  sPgl ← pgl; sPx0 ← px0; sPc ← pc; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(StabSearchW.program Ca Ce).rename (natBank (le_bank_search Ca Ce C))⟫;
  t₁ ← sOrb; t₂ ← sSch; frontier ← sFr;
  vPgl ← pgl; vPo ← t₁; vPs ← t₂; vDd ← dd; vBeta ← beta; vHalf ← half; vFr ← frontier;
  ⟪(StabValsW.program C).rename (natBank (le_bank_vals Ca Ce C))⟫;
  res1 ← vRes1; res2 ← vRes2; frontier ← vFr ]

/-- The instruction bound (dimension `d`, digit bound `L`, `n` generators, context of size `cs`,
points of size `s`, an orbit list of `ℓ` points). -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)
    (d L n cs s ℓ : ℕ) : ℕ :=
  StabSearchW.time Ca Ce n cs s ℓ + StabValsW.time C d L (2 * ℓ) (4 * ℓ + 4) ℓ (ℓ * n) + 30

/-- The cells used. -/
def alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)
    (d L n cs s ℓ : ℕ) : ℕ :=
  StabSearchW.alloc Ca Ce n cs s ℓ + StabValsW.alloc C d L (2 * ℓ) (4 * ℓ + 4) ℓ (ℓ * n)

/-- The programs of an orbit list, from `ActListAt`. -/
theorem progs_of_actListAt {w : ℕ} {m : ℕ → ℕ} {q N F : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (X N × SLP)} {P : ℕ} (h : ActListAt R w m q S L F)
    (hP : ∀ e ∈ L, e.2.length ≤ P) :
    q + 1 + 3 * (L.map Prod.snd).length ≤ F ∧ m q = (L.map Prod.snd).length ∧
      ∀ k (hk : k < (L.map Prod.snd).length), q + 2 + 3 * k < F ∧
        SLPAt m (m (q + 2 + 3 * k)) (L.map Prod.snd)[k] F ∧ (L.map Prod.snd)[k].length ≤ P := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by simpa using h₁, by simpa using h₂, fun k hk => ?_⟩
  have hk' : k < L.length := by simpa using hk
  refine ⟨by omega, ?_, ?_⟩
  · simpa using (h₃ k hk').2.1
  · simpa using hP _ (List.getElem_mem hk')

/-- The programs of a list of permutations with programs, from `PermProgListAt`. -/
theorem progs_of_permProgListAt {w : ℕ} {m : ℕ → ℕ} {q N F : ℕ}
    {L : List (Equiv.Perm (Fin N) × SLP)} {P : ℕ} (h : PermProgListAt w m q L F)
    (hP : ∀ e ∈ L, e.2.length ≤ P) :
    q + 1 + 2 * (L.map Prod.snd).length ≤ F ∧ m q = (L.map Prod.snd).length ∧
      ∀ k (hk : k < (L.map Prod.snd).length), q + 2 + 2 * k < F ∧
        SLPAt m (m (q + 2 + 2 * k)) (L.map Prod.snd)[k] F ∧ (L.map Prod.snd)[k].length ≤ P := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by simpa using h₁, by simpa using h₂, fun k hk => ?_⟩
  have hk' : k < L.length := by simpa using hk
  refine ⟨by omega, ?_, ?_⟩
  · simpa using (h₃ k hk').2
  · simpa using hP _ (List.getElem_mem hk')

set_option maxHeartbeats 8000000 in
/-- **The stabilizer of a point by encoded orbit search on the word RAM.** For `w ≥ 2`, the
radix in `beta`, `w / 2` in `half`, the dimension `d` in `dd`, generators `gens` with their inverses
at `pgl` (`GLPairListAt`), the initial point `x₀` at `px0` and the context `c` at `pc` below the
frontier `f`, no more productive rounds than `fuel`, the orbit list closed under the encoded
generators, and every element of `⟨gens⟩` of entries of at most `L` digits, the program writes
the pruned values of the encoded Schreier programs (at `res1`) and the values of the orbit
programs (at `res2`), as `GLListAt`, within `time … ℓ` instructions for `ℓ` the length of the orbit
list (never the fuel). With `act = encAct gens …` these are the two components of `stabF`
(`stabF_fst_enc`, `stabF_snd_enc`; see `StabConjW`). -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (bank Ca Ce C + 11)) {d L f : ℕ} {gens : List (GL (Fin d) ℤ)}
    {c : Cx gens.length} {x₀ : X gens.length} {fuel : ℕ}
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLPairListAt w x.mem (x.regs pgl) gens f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfuel : ∀ j, ActProductive act (rel c) (encGens gens.length) [(x₀, [])] j → j < fuel)
    (hcl : ∀ e ∈ actOrbit act (rel c) (encGens gens.length) x₀ fuel, ∀ (i : ℕ)
      (hi : i < (encGens gens.length).length),
        ∃ e' ∈ actOrbit act (rel c) (encGens gens.length) x₀ fuel,
          rel c (act (encGens gens.length)[i] e.1) e'.1 = true)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc Ca Ce C d L gens.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)) :
    ∃ y, ExecWithin w (program Ca Ce C) x y (time Ca Ce C d L gens.length (RC.size c)
        (R.size x₀) (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length) ∧
      GLListAt w y.mem (y.regs res1) (matPrune O []
        (((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).map
          (SLP.eval gens))) (y.regs frontier) ∧
      GLListAt w y.mem (y.regs res2) ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map
        fun e => SLP.eval gens e.2) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ca Ce C d L gens.length (RC.size c)
        (R.size x₀) (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs px0 = x.regs px0 ∧
      y.regs pc = x.regs pc ∧ y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc Ca Ce C d L gens.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length =
      StabSearchW.alloc Ca Ce gens.length (RC.size c) (R.size x₀)
        (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length +
      StabValsW.alloc C d L (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
        (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
        (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length
        ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).length * gens.length) := rfl
  have hT : time Ca Ce C d L gens.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length =
      StabSearchW.time Ca Ce gens.length (RC.size c) (R.size x₀)
        (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length +
      StabValsW.time C d L (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
        (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
        (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length
        ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).length * gens.length) + 30 := rfl
  have hSf := hS.1
  have hB1 : 52 + ActOrbitW.bk Ca Ce + 10 ≤ bank Ca Ce C := le_max_left _ _
  have hB2 : C.r + 127 ≤ bank Ca Ce C := le_max_right _ _
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (StabSearchW.exec Ca Ce hw (y₁.comap (natBank (le_bank_search Ca Ce C)))
      (N := gens.length) (f := f) (c := c) (x₀ := x₀) (fuel := fuel)
      (by show y₁.regs sFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by
        show y₁.mem (y₁.regs sPgl) = gens.length
        rw [em₁, show y₁.regs sPgl = x.regs pgl by subst hy₁; wram_simp]; exact hS.2.1)
      (by
        show R.At w y₁.mem (y₁.regs sPx0) x₀ f
        rw [em₁, show y₁.regs sPx0 = x.regs px0 by subst hy₁; wram_simp]; exact hx₀)
      (by
        show RC.At w y₁.mem (y₁.regs sPc) c f
        rw [em₁, show y₁.regs sPc = x.regs pc by subst hy₁; wram_simp]; exact hc)
      hfuel hcl (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hO₂, hP₂, hlo₂, hhi₂, hm₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs sFr = v := ⟨_, rfl⟩
  have hO₂' : ActListAt R w y₂.mem (y₂.regs sOrb) (encGens gens.length)
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel) F₂ := by rw [← hF₂]; exact hO₂
  have hP₂' : PermProgListAt w y₂.mem (y₂.regs sSch)
      (actSchreier act (rel c) (encGens gens.length) x₀ fuel) F₂ := by rw [← hF₂]; exact hP₂
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + StabSearchW.alloc Ca Ce gens.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ r : Fin (bank Ca Ce C + 11), bank Ca Ce C ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  have hok := PairStabW.actOK_actOrbit (act := act (N := gens.length)) (r := rel c)
    (S := encGens gens.length) (sz := fun _ => 0) (fun _ _ => rfl) x₀ fuel
  have hPo : ∀ e ∈ actOrbit act (rel c) (encGens gens.length) x₀ fuel,
      e.2.length ≤ 2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length :=
    fun e he => (hok.prog_le_length e he).1
  have hPs : ∀ y ∈ actSchreier act (rel c) (encGens gens.length) x₀ fuel,
      y.2.length ≤ 4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4 := by
    intro y hy
    have := length_actSchreierOf_le (act := act (N := gens.length)) (r := rel c)
      (S := encGens gens.length) hPo y hy
    omega
  obtain ⟨ho₁, ho₂, ho₃⟩ := progs_of_actListAt hO₂' hPo
  obtain ⟨hs₁, hs₂, hs₃⟩ := progs_of_permProgListAt hP₂' hPs
  have hl₁ : ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length =
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length := List.length_map _
  have hl₂ : ((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length =
      (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length * gens.length := by
    rw [List.length_map]
    unfold actSchreier
    rw [length_actSchreierOf, length_encGens]
  have hfV : Fits w (F₂ + StabValsW.alloc C d L
      (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
      (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
      ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length
      ((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length) := by
    rw [hl₁, hl₂]; exact hfit.of_le (by omega)
  have hTV : StabValsW.time C d L
      (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
      (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
      ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length
      ((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length =
      StabValsW.time C d L (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
        (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
        (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length
        ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).length * gens.length) := by
    rw [hl₁, hl₂]
  have hAV : StabValsW.alloc C d L
      (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
      (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
      ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length
      ((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length =
      StabValsW.alloc C d L (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
        (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
        (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length
        ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).length * gens.length) := by
    rw [hl₁, hl₂]
  have y₂pgl : y₂.regs pgl = x.regs pgl := by rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  have y₂dd : y₂.regs dd = d := by rw [k₂ dd (by simp)]; subst hy₁; wram_simp [hd]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  wram_exec [hF₂, y₂pgl, y₂dd, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (StabValsW.exec C hw (y₃.comap (natBank (le_bank_vals Ca Ce C))) (d := d) (L := L)
      (P₁ := 2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
      (P₂ := 4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4) (f := F₂)
      (qo := y₂.regs sOrb) (qs := y₂.regs sSch) (S := gens)
      (progs₁ := (actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd)
      (progs₂ := (actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd)
      (by show y₃.regs vFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs vDd = d; subst hy₃; wram_simp [y₂dd])
      (by show y₃.regs vBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs vHalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by
        show GLPairListAt w y₃.mem (y₃.regs vPgl) gens F₂
        rw [em₃, show y₃.regs vPgl = x.regs pgl by subst hy₃; wram_simp [y₂pgl]]
        exact (hS.mono_mem fun a ha => m₂ a ha).mono hlo₂')
      (by show y₃.regs vPo = y₂.regs sOrb; subst hy₃; wram_simp)
      ho₁ (by show y₃.mem (y₂.regs sOrb) = _; rw [em₃]; exact ho₂)
      (fun k hk => by simp only [Data.comap_mem, em₃]; exact ho₃ k hk)
      (by show y₃.regs vPs = y₂.regs sSch; subst hy₃; wram_simp)
      hs₁ (by show y₃.mem (y₂.regs sSch) = _; rw [em₃]; exact hs₂)
      (fun k hk => by simp only [Data.comap_mem, em₃]; exact hs₃ k hk)
      hL hfV)
    renamed (natBank_injective _) with y₄ ⟨⟨hR1, hR2, hlo₄, hhi₄, hm₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs vFr = v := ⟨_, rfl⟩
  have hR1' : GLListAt w y₄.mem (y₄.regs vRes1) (matPrune O []
      (((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).map
        (SLP.eval gens))) F₄ := by rw [← hF₄]; exact hR1
  have hR2' : GLListAt w y₄.mem (y₄.regs vRes2)
      (((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).map
        (SLP.eval gens)) F₄ := by rw [← hF₄]; exact hR2
  have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + StabValsW.alloc C d L
      (2 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length)
      (4 * (actOrbit act (rel c) (encGens gens.length) x₀ fuel).length + 4)
      ((actOrbit act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length
      ((actSchreier act (rel c) (encGens gens.length) x₀ fuel).map Prod.snd).length := by
    rw [← hF₄]; exact hhi₄
  have m₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have k₄ : ∀ r : Fin (bank Ca Ce C + 11), bank Ca Ce C ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r (natBank_ne _ (by omega))
  wram_exec [hF₄]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · wram_simp; exact hR1'
  · wram_simp; rw [List.map_map] at hR2'; exact hR2'
  · wram_simp; rw [m₄ a (by omega), m₂ a ha]
  · wram_simp; rw [k₄ pgl (by simp)]; subst hy₃; wram_simp [y₂pgl]
  · wram_simp; rw [k₄ px0 (by simp)]; subst hy₃; wram_simp
    rw [k₂ px0 (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₄ pc (by simp)]; subst hy₃; wram_simp
    rw [k₂ pc (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₄ dd (by simp)]; subst hy₃; wram_simp [y₂dd]
  · wram_simp; rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  · wram_simp; rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]

end StabFW

end SingleExponentialLIP.WordRAM.HalvingToolsW
