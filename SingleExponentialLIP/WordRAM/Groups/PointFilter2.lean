import SingleExponentialLIP.WordRAM.Groups.PointFilter

/-!
# Corollary 1 (filtering by point records) on the word RAM, part 2

The two loops of Corollary 1 after Lemma 10 (`Algorithm/PointFilterF.lean`):

* **the transversal loop** `hitsF`: for each `t` of the transversal `T` of `J` in `G`, the
  records `Y_t = t⁻¹ Y₀` (`RecMapW`), the `J`-transporter of `X₀` onto `Y_t` through the canonical
  labeling (`JTransW`), and for a hit `h_t` the product `t h_t` (`GLMulW`), pushed onto a chain of
  appended nodes (`ChainAt`); `HitsW.exec` keeps the number of pairs, the first pair `(v, H)` and
  the chain of the products (Level-F bookkeeping in `HitsF`, bit bounds in `Heights`);
* **the union step** `assembleF` and the output record (`AsmW`): `none` for no pair, otherwise the
  generator list `H ++ [v⁻¹ (t h_t)]` (products by `MatMulW` stored into sentinel-filled cells),
  pruned by strict enlargement (`MatPruneW`, one membership call per element), the representative
  images `C.image v` (`ImageW`) and the record `[1, →images, →gens]` (`ShellCoW.OptRepGensAt`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm TupleTransporterW

/-! ### Level F: the transversal loop step by step -/

namespace HitsF

open Algorithm.CanonTransporter PointFilterF

variable {d m : ℕ}

/-- The pair `(t h_t, generators of J_X)` contributed by `t` to the transversal loop `hitsF`. -/
def hitOf (CL : CanonLabelingOracle) (M : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (X Y : List (Record d))
    (t : GL (Fin d) ℤ) : Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  (jTransporterF CL M Q gens perms X (Y.map (recAct t⁻¹))).map fun p => (t * p.1, p.2)

/-- `hitsF` is `filterMap hitOf`. -/
theorem hitsF_eq (CL : CanonLabelingOracle) (M : MembershipOracle)
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (T : List (GL (Fin d) ℤ)) (X Y : List (Record d)) :
    hitsF CL M Q gens perms T X Y = T.filterMap (hitOf CL M Q gens perms X Y) :=
  rfl

/-- **One more element of the transversal.** -/
theorem hitsF_take_succ (CL : CanonLabelingOracle) (M : MembershipOracle)
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) {T : List (GL (Fin d) ℤ)} (X Y : List (Record d))
    {i : ℕ} (hi : i < T.length) :
    hitsF CL M Q gens perms (T.take (i + 1)) X Y =
      hitsF CL M Q gens perms (T.take i) X Y ++ (hitOf CL M Q gens perms X Y T[i]).toList := by
  rw [hitsF_eq, hitsF_eq, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filterMap_append]
  congr 1

/-- The whole transversal. -/
theorem hitsF_take_length (CL : CanonLabelingOracle) (M : MembershipOracle)
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (T : List (GL (Fin d) ℤ)) (X Y : List (Record d)) :
    hitsF CL M Q gens perms (T.take T.length) X Y = hitsF CL M Q gens perms T X Y := by
  rw [List.take_length]

/-- **The pairs of the transversal loop are isometries**: for a positive definite `Q`, generators
`gens` of `J` and elements of `T` that are `Q`-isometries, and a faithful representation, every
pair `(t h_t, H)` has `t h_t` and the elements of `H` in `aut Q`. -/
theorem mem_aut_of_mem_hitsF (CL : CanonLabelingOracle) (M : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    (hgQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {T : List (GL (Fin d) ℤ)} (hTQ : ∀ t ∈ T, IsQIsometry Q t) (X Y : List (Record d)) :
    ∀ p ∈ hitsF CL M Q gens perms T X Y, p.1 ∈ aut Q ∧ ∀ x ∈ p.2, x ∈ aut Q := by
  intro p hp
  obtain ⟨t, ht, hq⟩ := List.mem_filterMap.1 hp
  obtain ⟨⟨h, H⟩, hj, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨hh, hH, -, -⟩ := (jTransporterF_spec CL M hQ hgQ hρ X (Y.map (recAct t⁻¹))).2 h H hj
  have hle := closure_le_aut hgQ
  exact ⟨mul_mem (hTQ t ht) (hle hh), fun x hx => hle (hH x hx)⟩

/-- The transporter computed for `t` has its representative in `aut Q`. -/
theorem mem_aut_of_jTransporterF (CL : CanonLabelingOracle) (M : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    (hgQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {X Y : List (Record d)} {h : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (hj : jTransporterF CL M Q gens perms X Y = some (h, H)) :
    h ∈ aut Q ∧ ∀ x ∈ H, x ∈ aut Q := by
  obtain ⟨hh, hH, -, -⟩ := (jTransporterF_spec CL M hQ hgQ hρ X Y).2 h H hj
  have hle := closure_le_aut hgQ
  exact ⟨hle hh, fun x hx => hle (hH x hx)⟩

end HitsF

/-! ### Heights -/

namespace Heights

variable {k : ℕ}

/-- Numerators of rationals are bounded by `2 ^ ratBits`. -/
theorem num_le_two_pow_ratBits (q : ℚ) : q.num.natAbs ≤ 2 ^ ratBits q := by
  have h₁ := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q.num.natAbs
  have h₂ : 2 ^ (Nat.log 2 q.num.natAbs + 1) ≤ 2 ^ ratBits q :=
    Nat.pow_le_pow_right (by norm_num) (by unfold ratBits; omega)
  omega

/-- Denominators of rationals are bounded by `2 ^ ratBits`. -/
theorem den_le_two_pow_ratBits (q : ℚ) : q.den ≤ 2 ^ ratBits q := by
  have h₁ := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q.den
  have h₂ : 2 ^ (Nat.log 2 q.den + 1) ≤ 2 ^ ratBits q :=
    Nat.pow_le_pow_right (by norm_num) (by unfold ratBits; omega)
  omega

/-- A bound on `ratBits` gives the bounds `2^b` on numerator and denominator. -/
theorem num_den_le_of_ratBits_le {q : ℚ} {b : ℕ} (h : ratBits q ≤ b) :
    q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b :=
  ⟨(num_le_two_pow_ratBits q).trans (Nat.pow_le_pow_right (by norm_num) h),
    (den_le_two_pow_ratBits q).trans (Nat.pow_le_pow_right (by norm_num) h)⟩

/-- The largest `ratBits` of the entries of a vector. -/
def vecBits (v : Fin k → ℚ) : ℕ := Finset.univ.sup fun i => ratBits (v i)

/-- Each entry of a vector has at most `vecBits` bits. -/
theorem ratBits_le_vecBits (v : Fin k → ℚ) (i : Fin k) : ratBits (v i) ≤ vecBits v :=
  Finset.le_sup (f := fun i => ratBits (v i)) (Finset.mem_univ i)

/-- The largest `ratBits` of the entries of a square rational matrix. -/
def matBits (Q : Matrix (Fin k) (Fin k) ℚ) : ℕ := Finset.univ.sup fun i => vecBits (Q i)

/-- Each entry of a matrix has at most `matBits` bits. -/
theorem ratBits_le_matBits (Q : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) :
    ratBits (Q i j) ≤ matBits Q :=
  (ratBits_le_vecBits (Q i) j).trans (Finset.le_sup (f := fun i => vecBits (Q i))
    (Finset.mem_univ i))

/-- The largest `ratBits` of the entries of a family of vectors. -/
def famBits {n : ℕ} (V : Fin n → Fin k → ℚ) : ℕ := Finset.univ.sup fun i => vecBits (V i)

/-- Each entry of a family of vectors has at most `famBits` bits. -/
theorem ratBits_le_famBits {n : ℕ} (V : Fin n → Fin k → ℚ) (i : Fin n) (j : Fin k) :
    ratBits (V i j) ≤ famBits V :=
  (ratBits_le_vecBits (V i) j).trans (Finset.le_sup (f := fun i => vecBits (V i))
    (Finset.mem_univ i))

/-- The largest `ratBits` of the entries (as rationals) of a square integer matrix. -/
def intMatBits (A : Matrix (Fin k) (Fin k) ℤ) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => ratBits (A i j : ℚ)

/-- Each entry of an integer matrix has at most `intMatBits` bits. -/
theorem ratBits_le_intMatBits (A : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    ratBits (A i j : ℚ) ≤ intMatBits A :=
  (Finset.le_sup (f := fun j => ratBits (A i j : ℚ)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => ratBits (A i j : ℚ))
      (Finset.mem_univ i))

/-- The largest element of a list of naturals (`0` for the empty list). -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

/-- Each element of a list is at most `lmax`. -/
theorem le_lmax {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ lmax l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The largest `ratBits` of the entries of the vectors of a list of records. -/
def recBits (X : List (Record k)) : ℕ := lmax (X.map fun r => lmax (r.2.map vecBits))

/-- Each entry of a vector of a record of `X` has at most `recBits X` bits. -/
theorem ratBits_le_recBits {X : List (Record k)} {r : Record k} (hr : r ∈ X) {v : Fin k → ℚ}
    (hv : v ∈ r.2) (i : Fin k) : ratBits (v i) ≤ recBits X :=
  (ratBits_le_vecBits v i).trans ((le_lmax (List.mem_map_of_mem hv)).trans
    (le_lmax (List.mem_map_of_mem (f := fun r => lmax (r.2.map vecBits)) hr)))

/-- The largest number of vectors of a record of a list. -/
def tupMax (X : List (Record k)) : ℕ := lmax (X.map fun r => r.2.length)

/-- Each record of `X` has at most `tupMax X` vectors. -/
theorem length_le_tupMax {X : List (Record k)} {r : Record k} (hr : r ∈ X) :
    r.2.length ≤ tupMax X :=
  le_lmax (List.mem_map_of_mem (f := fun r => r.2.length) hr)

end Heights

/-! ### Chains of group elements -/

/-- **A chain of elements of `GL_d(ℤ)` with inverses** at `p`: for `g :: l`, the cell `p` points
to a record `GLPairAt` of `g` and the cell `p + 1` to the chain of `l`; the empty chain is
anything. The transversal loop pushes each new product at the head. -/
def ChainAt (w : ℕ) (m : ℕ → ℕ) {d : ℕ} : ℕ → List (GL (Fin d) ℤ) → ℕ → Prop
  | _, [], _ => True
  | p, g :: l, F => p + 1 < F ∧ GLPairAt w m (m p) g F ∧ ChainAt w m (m (p + 1)) l F

/-- **Frame.** A chain below `F` stays valid when memory below `F` is unchanged. -/
theorem ChainAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {d : ℕ} {F : ℕ} :
    ∀ {p : ℕ} {l : List (GL (Fin d) ℤ)}, ChainAt w m p l F → (∀ a < F, m' a = m a) →
      ChainAt w m' p l F
  | _, [], _, _ => trivial
  | p, g :: l, ⟨hp, hg, hl⟩, hm => by
    refine ⟨hp, ?_, ?_⟩
    · rw [hm p (by omega)]; exact hg.mono_mem hm
    · rw [hm (p + 1) hp]; exact ChainAt.mono_mem hl hm

/-- Raising the bound keeps a chain valid. -/
theorem ChainAt.mono {w : ℕ} {m : ℕ → ℕ} {d : ℕ} {F F' : ℕ} (hF : F ≤ F') :
    ∀ {p : ℕ} {l : List (GL (Fin d) ℤ)}, ChainAt w m p l F → ChainAt w m p l F'
  | _, [], _ => trivial
  | _, _ :: _, ⟨hp, hg, hl⟩ => ⟨by omega, hg.mono hF, ChainAt.mono hF hl⟩

/-! ### The transversal loop on the word RAM -/

namespace HitsW

open Algorithm.CanonTransporter PointFilterF HitsF Heights

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {MC : MembershipCode M}
  {CLC : CanonLabelingCode CL}

/-- The address of the rows of `Q` (`VecListAt`; preserved). -/
abbrev pq : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 0, by omega⟩
/-- The address of the identity with its inverse (`GLPairAt`; preserved). -/
abbrev pone : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 1, by omega⟩
/-- The address of the generators of `J` with inverses (`GLPairListAt`; preserved). -/
abbrev ph : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 2, by omega⟩
/-- The address of the generators of `J` (`GLListAt`; preserved). -/
abbrev pl : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 3, by omega⟩
/-- The address of the permutations (`PermListAt`; preserved). -/
abbrev pp : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 4, by omega⟩
/-- The degree `m` (preserved). -/
abbrev mm : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 5, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 6, by omega⟩
/-- The address of the source records `X₀` (preserved). -/
abbrev pX : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 7, by omega⟩
/-- The address of the target records `Y₀` (preserved). -/
abbrev pY : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 8, by omega⟩
/-- The address of the transversal `T` (`GLPairListAt`; preserved). -/
abbrev pT : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 9, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 10, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 11, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 12, by omega⟩
/-- Constant one. -/
abbrev one : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 13, by omega⟩
/-- Constant two. -/
abbrev two : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 14, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 15, by omega⟩
/-- The length of `T`. -/
abbrev nT : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 16, by omega⟩
/-- Output: the number of pairs. -/
abbrev nh : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 17, by omega⟩
/-- Output: the address of the first product `v = t₀ h_{t₀}` (`GLPairAt`). -/
abbrev pv : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 18, by omega⟩
/-- Output: the address of the generators of `J_X` of the first pair (`GLPairListAt`). -/
abbrev pH : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 19, by omega⟩
/-- Output: the chain of the products, the last first (`ChainAt`). -/
abbrev pc : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 20, by omega⟩
/-- The counter. -/
abbrev ii : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 21, by omega⟩
/-- The address of the record of `t` (`GLPairAt`). -/
abbrev tp : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 22, by omega⟩
/-- Scratch. -/
abbrev u : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 23, by omega⟩
/-- The address of the columns of `t⁻¹`. -/
abbrev cols : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 24, by omega⟩
/-- The address of `Y_t = t⁻¹ Y₀`. -/
abbrev yt : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 25, by omega⟩
/-- The flag of `JTransW`. -/
abbrev ok : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 26, by omega⟩
/-- The address of `h_t` (`GLPairAt`). -/
abbrev ra : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 27, by omega⟩
/-- The address of the generators of `J_X` (`GLPairListAt`). -/
abbrev rh : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 28, by omega⟩
/-- The address of `t h_t` (`GLPairAt`). -/
abbrev prod : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 29, by omega⟩
/-- The address of the new chain node. -/
abbrev node : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 30, by omega⟩
/-- Scratch. -/
abbrev s : Fin (128 + JTransW.bk MC CLC + 32) := ⟨128 + JTransW.bk MC CLC + 31, by omega⟩

/-- Bank register `JTransW.beta`. -/
abbrev jBeta : Fin (128 + JTransW.bk MC CLC + 32) := ⟨0, by omega⟩
/-- Bank register `JTransW.half`. -/
abbrev jHalf : Fin (128 + JTransW.bk MC CLC + 32) := ⟨1, by omega⟩
/-- Bank register `JTransW.nn`. -/
abbrev jNn : Fin (128 + JTransW.bk MC CLC + 32) := ⟨2, by omega⟩
/-- Bank register `JTransW.dd`. -/
abbrev jDd : Fin (128 + JTransW.bk MC CLC + 32) := ⟨3, by omega⟩
/-- Bank register `JTransW.pq`. -/
abbrev jPq : Fin (128 + JTransW.bk MC CLC + 32) := ⟨4, by omega⟩
/-- Bank register `JTransW.pone`. -/
abbrev jPone : Fin (128 + JTransW.bk MC CLC + 32) := ⟨5, by omega⟩
/-- Bank register `JTransW.ph`. -/
abbrev jPh : Fin (128 + JTransW.bk MC CLC + 32) := ⟨6, by omega⟩
/-- Bank register `JTransW.pl`. -/
abbrev jPl : Fin (128 + JTransW.bk MC CLC + 32) := ⟨7, by omega⟩
/-- Bank register `JTransW.pp`. -/
abbrev jPp : Fin (128 + JTransW.bk MC CLC + 32) := ⟨8, by omega⟩
/-- Bank register `JTransW.pX`. -/
abbrev jPX : Fin (128 + JTransW.bk MC CLC + 32) := ⟨9, by omega⟩
/-- Bank register `JTransW.pY`. -/
abbrev jPY : Fin (128 + JTransW.bk MC CLC + 32) := ⟨10, by omega⟩
/-- Bank register `JTransW.frontier`. -/
abbrev jFr : Fin (128 + JTransW.bk MC CLC + 32) := ⟨11, by omega⟩
/-- Bank register `JTransW.ok`. -/
abbrev jOk : Fin (128 + JTransW.bk MC CLC + 32) := ⟨12, by omega⟩
/-- Bank register `JTransW.ra`. -/
abbrev jRa : Fin (128 + JTransW.bk MC CLC + 32) := ⟨13, by omega⟩
/-- Bank register `JTransW.rh`. -/
abbrev jRh : Fin (128 + JTransW.bk MC CLC + 32) := ⟨14, by omega⟩
/-- Bank register `ColsOfIntW.pu`. -/
abbrev kPu : Fin (128 + JTransW.bk MC CLC + 32) := ⟨0, by omega⟩
/-- Bank register `ColsOfIntW.frontier`. -/
abbrev kFr : Fin (128 + JTransW.bk MC CLC + 32) := ⟨1, by omega⟩
/-- Bank register `ColsOfIntW.res`. -/
abbrev kRes : Fin (128 + JTransW.bk MC CLC + 32) := ⟨2, by omega⟩
/-- Bank register `RecMapW.pv`. -/
abbrev mPv : Fin (128 + JTransW.bk MC CLC + 32) := ⟨119, by omega⟩
/-- Bank register `RecMapW.py`. -/
abbrev mPy : Fin (128 + JTransW.bk MC CLC + 32) := ⟨120, by omega⟩
/-- Bank register `RecMapW.beta`. -/
abbrev mBeta : Fin (128 + JTransW.bk MC CLC + 32) := ⟨121, by omega⟩
/-- Bank register `RecMapW.half`. -/
abbrev mHalf : Fin (128 + JTransW.bk MC CLC + 32) := ⟨122, by omega⟩
/-- Bank register `RecMapW.frontier`. -/
abbrev mFr : Fin (128 + JTransW.bk MC CLC + 32) := ⟨123, by omega⟩
/-- Bank register `RecMapW.res`. -/
abbrev mRes : Fin (128 + JTransW.bk MC CLC + 32) := ⟨124, by omega⟩
/-- Bank register `GLMulW.pa`. -/
abbrev gPa : Fin (128 + JTransW.bk MC CLC + 32) := ⟨65, by omega⟩
/-- Bank register `GLMulW.pb`. -/
abbrev gPb : Fin (128 + JTransW.bk MC CLC + 32) := ⟨66, by omega⟩
/-- Bank register `GLMulW.beta`. -/
abbrev gBeta : Fin (128 + JTransW.bk MC CLC + 32) := ⟨67, by omega⟩
/-- Bank register `GLMulW.frontier`. -/
abbrev gFr : Fin (128 + JTransW.bk MC CLC + 32) := ⟨68, by omega⟩
/-- Bank register `GLMulW.res`. -/
abbrev gRes : Fin (128 + JTransW.bk MC CLC + 32) := ⟨69, by omega⟩

/-- The bank of `JTransW`. -/
abbrev jbank (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    Fin (128 + JTransW.bk MC CLC) → Fin (128 + JTransW.bk MC CLC + 32) := natBank (by omega)
/-- The bank of `ColsOfIntW`. -/
abbrev kbank (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    Fin 16 → Fin (128 + JTransW.bk MC CLC + 32) := natBank (by omega)
/-- The bank of `RecMapW`. -/
abbrev mbank (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    Fin 136 → Fin (128 + JTransW.bk MC CLC + 32) := natBank (by omega)
/-- The bank of `GLMulW`. -/
abbrev gbank (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    Fin 74 → Fin (128 + JTransW.bk MC CLC + 32) := natBank (by omega)

/-- The bank is large: `JTransW` has at least `402` bank registers. -/
theorem bk_ge (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : 402 ≤ JTransW.bk MC CLC := by
  unfold JTransW.bk; omega

/-- **A pair**: the product `t h_t` (`GLMulW`), the chain node `[→t h_t, →previous]`, and at the
first pair the representative `v` and the generators of `J_X`. -/
def hit (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : Code .standard (128 + JTransW.bk MC CLC + 32) :=
  ram[
  gPa ← tp; gPb ← ra; gBeta ← beta; gFr ← frontier; ⟪GLMulW.program.rename (gbank MC CLC)⟫;
  prod ← gRes; frontier ← gFr;
  node ← frontier; *node ← prod; s ← node + one; *s ← pc; pc ← node; frontier ← node + two;
  if nh = zero then [ pv ← prod; pH ← rh ] else [ s ← #0 ];
  nh ← nh + one ]

/-- The part of an iteration before `JTransW`: the columns of `t⁻¹` (`ColsOfIntW`), the records
`Y_t = t⁻¹ Y₀` (`RecMapW`), and the arguments of `JTransW`. -/
def pre (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : Code .standard (128 + JTransW.bk MC CLC + 32) :=
  ram[
  u ← pT + one; u ← u + ii; tp ← *u; u ← tp + one; u ← *u;
  kPu ← u; kFr ← frontier; ⟪ColsOfIntW.program.rename (kbank MC CLC)⟫; cols ← kRes;
  frontier ← kFr;
  mPv ← cols; mPy ← pY; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪RecMapW.program.rename (mbank MC CLC)⟫; yt ← mRes; frontier ← mFr;
  jBeta ← beta; jHalf ← half; jNn ← mm; jDd ← dd; jPq ← pq; jPone ← pone; jPh ← ph; jPl ← pl;
  jPp ← pp; jPX ← pX; jPY ← yt; jFr ← frontier ]

/-- The part of an iteration after `JTransW`: on success, the pair (`hit`). -/
def post (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : Code .standard (128 + JTransW.bk MC CLC + 32) :=
  ram[
  frontier ← jFr; ok ← jOk; ra ← jRa; rh ← jRh;
  if ok = one then [ ⟪hit MC CLC⟫ ] else [ s ← #0 ];
  ii ← ii + one ]

/-- One element `t` of the transversal: `J_{X→Y_t}` for `Y_t = t⁻¹ Y₀` and, if it is nonempty,
the pair `(t h_t, generators of J_X)`. -/
def body (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : Code .standard (128 + JTransW.bk MC CLC + 32) :=
  ram[ ⟪pre MC CLC⟫; ⟪(JTransW.program MC CLC).rename (jbank MC CLC)⟫; ⟪post MC CLC⟫ ]

/-- All elements of the transversal. -/
def loop (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : Code .standard (128 + JTransW.bk MC CLC + 32) :=
  .loop (.lt ii nT) (body MC CLC)

/-- The constants and the empty list of pairs. -/
def setup (MC : MembershipCode M) (CLC : CanonLabelingCode CL) : Code .standard (128 + JTransW.bk MC CLC + 32) :=
  ram[ one ← #1; two ← #2; zero ← #0; nT ← *pT; nh ← #0; ii ← #0 ]

/-- **The transversal loop** `hitsF`. -/
def program (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    Code .standard (128 + JTransW.bk MC CLC + 32) :=
  ram[ ⟪setup MC CLC⟫; ⟪loop MC CLC⟫ ]

/-! #### Costs -/

/-- The height parameter of `JTransW` for `t`: the entries of `Q`, `X₀` and `Y_t = t⁻¹ Y₀`. -/
def bT {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (X Y : List (Record d)) (t : GL (Fin d) ℤ) : ℕ :=
  max (matBits Q) (recBits (X ++ Y.map (recAct t⁻¹)))

/-- The tuple-length parameter of `JTransW` for `t`. -/
def kT {d : ℕ} (X Y : List (Record d)) (t : GL (Fin d) ℤ) : ℕ :=
  tupMax (X ++ Y.map (recAct t⁻¹))

/-- The height parameter of `RecMapW` for `t`: the entries of `t⁻¹` and of `Y₀`. -/
def βT {d : ℕ} (Y : List (Record d)) (t : GL (Fin d) ℤ) : ℕ :=
  max (intMatBits t⁻¹.1) (recBits Y)

/-- The digit bound of the elements of `aut Q` (`VecTransporterW.isoL` at the entries of `Q`). -/
def isoD {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ := VecTransporterW.isoL d (matBits Q)

/-- **The cost of one element `t`** (instructions and cells): `ColsOfIntW`, `RecMapW`, `JTransW`
(at the heights of `t`), `GLMulW`, and constants. -/
def iterCost (MC : MembershipCode M) (CLC : CanonLabelingCode CL) {d : ℕ} (m s np : ℕ)
    (Q : Matrix (Fin d) (Fin d) ℚ) (X Y : List (Record d)) (t : GL (Fin d) ℤ) : ℕ :=
  ColsOfIntW.time d + ColsOfIntW.alloc d +
    RecMapW.time d (βT Y t) Y.length (tupMax Y) + RecMapW.alloc d (βT Y t) Y.length (tupMax Y) +
    JTransW.time MC CLC d (bT Q X Y t) (kT X Y t) m s np X.length (Y.map (recAct t⁻¹)).length +
    JTransW.alloc MC CLC d (bT Q X Y t) (kT X Y t) m s np X.length (Y.map (recAct t⁻¹)).length +
    GLMulW.time d (isoD Q) + GLMulW.alloc d (isoD Q) + 100

/-- The largest cost over the transversal. -/
def iterMax (MC : MembershipCode M) (CLC : CanonLabelingCode CL) {d : ℕ} (m s np : ℕ)
    (Q : Matrix (Fin d) (Fin d) ℚ) (T : List (GL (Fin d) ℤ)) (X Y : List (Record d)) : ℕ :=
  lmax (T.map (iterCost MC CLC m s np Q X Y))

/-- **The instruction bound** of the transversal loop. -/
def time (MC : MembershipCode M) (CLC : CanonLabelingCode CL) {d : ℕ} (m s np : ℕ)
    (Q : Matrix (Fin d) (Fin d) ℚ) (T : List (GL (Fin d) ℤ)) (X Y : List (Record d)) : ℕ :=
  T.length * (iterMax MC CLC m s np Q T X Y + 2) + 10

/-- **The cells allocated** by the transversal loop. -/
def alloc (MC : MembershipCode M) (CLC : CanonLabelingCode CL) {d : ℕ} (m s np : ℕ)
    (Q : Matrix (Fin d) (Fin d) ℚ) (T : List (GL (Fin d) ℤ)) (X Y : List (Record d)) : ℕ :=
  T.length * iterMax MC CLC m s np Q T X Y


/-! #### A pair -/

set_option maxHeartbeats 4000000 in
/-- **A pair**: from records of `t` (at `tp`) and `h` (at `ra`) below the frontier `F`, the
program pushes `t h` (`GLMulW`, at `F`) onto the chain at `pc`, sets `pv` to it and `pH` to `rh`
if no pair was recorded (`nh = 0`), and increments `nh`. -/
theorem hit_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (128 + JTransW.bk MC CLC + 32)) {d F L k : ℕ}
    {t h : GL (Fin d) ℤ} (hbeta : y.regs beta = radix w) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (htwo : y.regs two = 2) (hzero : y.regs zero = 0)
    (hnh : y.regs nh = k) (ht : GLPairAt w y.mem (y.regs tp) t F)
    (hh : GLPairAt w y.mem (y.regs ra) h F) (hLt : ∀ r c, digitLen w (t.1 r c).natAbs ≤ L)
    (hLt' : ∀ r c, digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hLh : ∀ r c, digitLen w (h.1 r c).natAbs ≤ L)
    (hLh' : ∀ r c, digitLen w (h⁻¹.1 r c).natAbs ≤ L)
    (hk : Fits w (k + 1)) (hfit : Fits w (F + GLMulW.alloc d L + 2)) :
    ∃ z, ExecWithin w (hit MC CLC) y z (GLMulW.time d L + 20) ∧ z.regs nh = k + 1 ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + GLMulW.alloc d L + 2 ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      (∀ l : List (GL (Fin d) ℤ), ChainAt w y.mem (y.regs pc) l F →
        ChainAt w z.mem (z.regs pc) ((t * h) :: l) (z.regs frontier)) ∧
      (k = 0 → GLPairAt w z.mem (z.regs pv) (t * h) (z.regs frontier) ∧ z.regs pH = y.regs rh) ∧
      (k ≠ 0 → z.regs pv = y.regs pv ∧ z.regs pH = y.regs pH) ∧
      ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val → r ≠ prod → r ≠ frontier → r ≠ node →
        r ≠ s → r ≠ pc → r ≠ pv → r ≠ pH → r ≠ nh → z.regs r = y.regs r := by
  have hal : GLMulW.alloc d L = 2 + 2 * MatMulW.alloc d L L := rfl
  unfold hit
  wram_exec [hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ gPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gPb := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁; wram_simp
  wram_call (GLMulW.exec hw (y₁.comap (gbank MC CLC)) (dim := d) (L := L) (f := F) (g := t) (h := h)
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs gFr = F; subst hy₁; wram_simp [hF])
      (by show GLPairAt w y₁.mem (y₁.regs gPa) t F
          rw [em₁]; subst hy₁; wram_simp; exact ht)
      (by show GLPairAt w y₁.mem (y₁.regs gPb) h F
          rw [em₁]; subst hy₁; wram_simp; exact hh)
      hLt hLt' hLh hLh' (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hfoot₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs gRes = F := hres₂
  have hlo₂' : F + 2 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + GLMulW.alloc d L := by rw [← hF₂]; exact hhi₂
  have hfoot₂' : ∀ m' : ℕ → ℕ, (∀ c, F ≤ c → c < F₂ → m' c = y₂.mem c) →
      GLPairAt w m' F (t * h) F₂ := by rw [← hF₂]; exact hfoot₂
  have k₂ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val → y₂.regs r = y.regs r := fun r hr => by
    rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), hone]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by simp), htwo]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp), hzero]
  have y₂nh : y₂.regs nh = k := by rw [k₂ nh (by simp), hnh]
  have fF₂1 : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have fF₂2 : Fits w (F₂ + 2) := hfit.of_le (by omega)
  obtain ⟨PC, hPC⟩ : ∃ v, y₂.regs pc = v := ⟨_, rfl⟩
  have hPCy : y.regs pc = PC := by rw [← hPC, k₂ pc (by simp)]
  have hRH : y₂.regs rh = y.regs rh := k₂ rh (by simp)
  have hPV : y₂.regs pv = y.regs pv := k₂ pv (by simp)
  have hPH : y₂.regs pH = y.regs pH := k₂ pH (by simp)
  have hchain : ∀ l : List (GL (Fin d) ℤ), ChainAt w y.mem (y.regs pc) l F →
      ChainAt w (Function.update (Function.update y₂.mem F₂ F) (F₂ + 1) PC) PC l (F₂ + 2) := by
    intro l hl
    rw [hPCy] at hl
    refine ChainAt.mono (by omega) (ChainAt.mono_mem hl fun c hc => ?_)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m₂ c hc]
  have hprod : GLPairAt w (Function.update (Function.update y₂.mem F₂ F) (F₂ + 1) PC) F (t * h)
      (F₂ + 2) :=
    (hfoot₂' _ fun c h₁ h₂ => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono (by omega)
  have hregs : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      y₂.regs r = y.regs r := k₂
  by_cases hk0 : k = 0
  · subst hk0
    wram_exec [hres₂', hF₂, y₂one, y₂two, y₂zero, y₂nh, hPC]
    refine ⟨by wram_simp, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [m₂ c hc], fun l hl => ?_, fun _ => ?_,
      fun h0 => absurd rfl h0, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
    · wram_simp
      refine ⟨by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact hprod
      · rw [Function.update_self]
        exact hchain l hl
    · wram_simp
      exact ⟨hprod, hRH⟩
    · wram_simp
      exact hregs r hr
  · wram_exec [hres₂', hF₂, y₂one, y₂two, y₂zero, y₂nh, hPC, hk0]
    refine ⟨by wram_simp, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [m₂ c hc], fun l hl => ?_, fun h0 => absurd h0 hk0,
      fun _ => ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
    · wram_simp
      refine ⟨by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact hprod
      · rw [Function.update_self]
        exact hchain l hl
    · wram_simp
      exact ⟨hPV, hPH⟩
    · wram_simp
      exact hregs r hr


/-! #### The part before `JTransW` -/

/-- `Y_t` as records mapped by the columns of `t⁻¹`. -/
theorem map_mapRec_cols {d : ℕ} (t : GL (Fin d) ℤ) (Y : List (Record d)) :
    Y.map (RecMapW.mapRec fun i l : Fin d => ((t⁻¹.1 l i : ℤ) : ℚ)) = Y.map (recAct t⁻¹) :=
  List.map_congr_left fun r _ => RecMapW.mapRec_cols t⁻¹ r

set_option maxHeartbeats 4000000 in
/-- **The part before `JTransW`** for `t = T[i]`: the record of `t` (at `tp`), the columns of `t⁻¹`
(`ColsOfIntW`), the records `Y_t = t⁻¹ Y₀` (`RecMapW`), and the arguments of `JTransW`. -/
theorem pre_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (128 + JTransW.bk MC CLC + 32)) {d F i : ℕ}
    {T : List (GL (Fin d) ℤ)} {Y : List (Record d)} (hi : i < T.length)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hii : y.regs ii = i)
    (hT : GLPairListAt w y.mem (y.regs pT) T F)
    (hY : ShellCoW.RecordListAt w y.mem (y.regs pY) Y F)
    (hfit : Fits w (F + ColsOfIntW.alloc d + RecMapW.alloc d (βT Y T[i]) Y.length (tupMax Y))) :
    ∃ z, ExecWithin w (pre MC CLC) y z
        (ColsOfIntW.time d + RecMapW.time d (βT Y T[i]) Y.length (tupMax Y) + 40) ∧
      GLPairAt w z.mem (z.regs tp) T[i] (z.regs frontier) ∧
      ShellCoW.RecordListAt w z.mem (z.regs jPY) (Y.map (recAct T[i]⁻¹)) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + ColsOfIntW.alloc d + RecMapW.alloc d (βT Y T[i]) Y.length (tupMax Y) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      z.regs jBeta = radix w ∧ z.regs jHalf = w / 2 ∧ z.regs jNn = y.regs mm ∧
      z.regs jDd = y.regs dd ∧ z.regs jPq = y.regs pq ∧ z.regs jPone = y.regs pone ∧
      z.regs jPh = y.regs ph ∧ z.regs jPl = y.regs pl ∧ z.regs jPp = y.regs pp ∧
      z.regs jPX = y.regs pX ∧ z.regs jFr = z.regs frontier ∧
      ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val → r ≠ tp →
        r ≠ u → r ≠ cols → r ≠ yt → r ≠ frontier → z.regs r = y.regs r := by
  obtain ⟨PT, hPT⟩ : ∃ p, y.regs pT = p := ⟨_, rfl⟩
  rw [hPT] at hT
  obtain ⟨hTf, hTn, hTr⟩ := hT
  have hTi := hTr i hi
  obtain ⟨TP, hTP⟩ : ∃ p, y.mem (PT + 1 + i) = p := ⟨_, rfl⟩
  rw [hTP] at hTi
  obtain ⟨hTP1, hTm, hTinv⟩ := hTi
  obtain ⟨TI, hTI⟩ : ∃ p, y.mem (TP + 1) = p := ⟨_, rfl⟩
  rw [hTI] at hTinv
  have fP1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have fP1i : Fits w (PT + 1 + i) := hfit.of_le (by omega)
  have fTP1 : Fits w (TP + 1) := hfit.of_le (by omega)
  have hA₁ : Fits w (F + ColsOfIntW.alloc d) := hfit.of_le (by omega)
  unfold pre
  wram_exec [hPT, hone, hii, hTP, hTI, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r ≠ tp → r ≠ u → y₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ kPu := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 0; omega)
    have n₂ : r ≠ kFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 1; omega)
    subst hy₁; wram_simp
  have y₁tp : y₁.regs tp = TP := by subst hy₁; wram_simp
  wram_call (ColsOfIntW.exec hw (y₁.comap (kbank MC CLC)) (d := d) (M := T[i]⁻¹.1) (f := F)
      (by show y₁.regs kFr = F; subst hy₁; wram_simp [hF])
      (by show IntMatTableAt w y₁.mem (y₁.regs kPu) T[i]⁻¹.1 F
          rw [em₁]; subst hy₁; wram_simp; exact hTinv)
      hA₁)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs kRes = F := hres₂
  have hfr₂' : y₂.regs kFr = F + ColsOfIntW.alloc d := hfr₂
  have hV₂' : VecListAt w y₂.mem F (fun i' l : Fin d => ((T[i]⁻¹.1 l i' : ℤ) : ℚ))
      (F + ColsOfIntW.alloc d) := by rw [← hfr₂']; exact hV₂
  have k₂ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      y₂.regs r = y₁.regs r := fun r hr => hout₂ r (natBank_ne _ (by omega))
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂pY : y₂.regs pY = y.regs pY := by
    rw [k₂ pY (by simp), g₁ pY (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp), g₁ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp), g₁ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hhalf]
  wram_exec [hres₂', hfr₂', y₂pY, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r ≠ cols → r ≠ frontier → y₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ mPv := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 119; omega)
    have n₂ : r ≠ mPy := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 120; omega)
    have n₃ : r ≠ mBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 121; omega)
    have n₄ : r ≠ mHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 122; omega)
    have n₅ : r ≠ mFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 123; omega)
    subst hy₃; wram_simp
  have hYF : ShellCoW.RecordListAt w y₃.mem (y₃.regs mPy) Y (F + ColsOfIntW.alloc d) := by
    rw [em₃, show y₃.regs mPy = y.regs pY by subst hy₃; wram_simp [y₂pY]]
    exact (hY.mono_mem fun c hc => m₂ c hc).mono (by omega)
  have hVb : ∀ (k j : Fin d), ratBits ((fun i' l : Fin d => ((T[i]⁻¹.1 l i' : ℤ) : ℚ)) k j) ≤
      βT Y T[i] := fun k j => (ratBits_le_intMatBits T[i]⁻¹.1 j k).trans (le_max_left _ _)
  have hYb : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ βT Y T[i] := fun r hr v hv k =>
    (ratBits_le_recBits hr hv k).trans (le_max_right _ _)
  wram_call (RecMapW.exec hw (y₃.comap (mbank MC CLC)) (d := d) (f := F + ColsOfIntW.alloc d)
      (β := βT Y T[i]) (K := tupMax Y)
      (V := fun i' l : Fin d => ((T[i]⁻¹.1 l i' : ℤ) : ℚ)) (Y := Y)
      (by show y₃.regs mBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs mHalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by show y₃.regs mFr = F + ColsOfIntW.alloc d; subst hy₃; wram_simp [hfr₂'])
      (by show VecListAt w y₃.mem (y₃.regs mPv) _ (F + ColsOfIntW.alloc d)
          rw [em₃, show y₃.regs mPv = F by subst hy₃; wram_simp [hres₂']]; exact hV₂')
      hYF hVb hYb (fun r hr => length_le_tupMax hr) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hYt₄, hlo₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs mFr = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs mRes = F + ColsOfIntW.alloc d := hres₄
  have hYt₄' : ShellCoW.RecordListAt w y₄.mem (F + ColsOfIntW.alloc d) (Y.map (recAct T[i]⁻¹))
      F₄ := by rw [← hF₄, ← map_mapRec_cols]; exact hYt₄
  have hlo₄' : F + ColsOfIntW.alloc d ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F + ColsOfIntW.alloc d + RecMapW.alloc d (βT Y T[i]) Y.length (tupMax Y) := by
    rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      y₄.regs r = y₃.regs r := fun r hr => hout₄ r (natBank_ne _ (by have := bk_ge MC CLC; omega))
  have m₄ : ∀ c < F, y₄.mem c = y.mem c := fun c hc => by
    rw [hmem₄ c (by omega), em₃, m₂ c hc]
  have kk : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r ≠ tp → r ≠ u → r ≠ cols → r ≠ frontier → y₄.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ => by
    rw [k₄ r hr, g₃ r hr h₃ h₄, k₂ r hr, g₁ r hr h₁ h₂]
  have y₄tp : y₄.regs tp = TP := by
    rw [k₄ tp (by simp), g₃ tp (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), k₂ tp (by simp), y₁tp]
  wram_exec [hres₄', hF₄]
  have hTP0 : GLPairAt w y.mem TP T[i] F := ⟨hTP1, hTm, by rw [hTI]; exact hTinv⟩
  have hTPF : GLPairAt w y₄.mem TP T[i] F₄ :=
    (hTP0.mono_mem fun c hc => m₄ c hc).mono (by omega)
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact m₄ c hc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp; rw [y₄tp]; exact hTPF
  · wram_simp; exact hYt₄'
  · wram_simp; rw [kk beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hbeta]
  · wram_simp; rw [kk half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hhalf]
  · wram_simp; rw [kk mm (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk dd (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk pq (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk pone (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk ph (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk pl (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk pp (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · wram_simp; rw [kk pX (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  · have n₁ : r ≠ jBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 0; omega)
    have n₂ : r ≠ jHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 1; omega)
    have n₃ : r ≠ jNn := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 2; omega)
    have n₄ : r ≠ jDd := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 3; omega)
    have n₅ : r ≠ jPq := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 4; omega)
    have n₆ : r ≠ jPone := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 5; omega)
    have n₇ : r ≠ jPh := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 6; omega)
    have n₈ : r ≠ jPl := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 7; omega)
    have n₉ : r ≠ jPp := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 8; omega)
    have n₁₀ : r ≠ jPX := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 9; omega)
    have n₁₁ : r ≠ jPY := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 10; omega)
    have n₁₂ : r ≠ jFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 11; omega)
    wram_simp
    exact kk r hr h₁ h₂ h₃ h₅


/-! #### The loop -/

/-- The records of `ShellCoW` are those of `CanonTransW` (the same bodies). -/
theorem canonRecordListAt {w : ℕ} {m : ℕ → ℕ} {p d f : ℕ} {L : List (Record d)}
    (h : ShellCoW.RecordListAt w m p L f) : CanonTransW.RecordListAt w m p L f := h

/-- The invariant of the transversal loop after `i` elements, with `A` cells per element. -/
def HInv (w : ℕ) (x : Data (128 + JTransW.bk MC CLC + 32)) {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (T : List (GL (Fin d) ℤ)) (X Y : List (Record d))
    (f A : ℕ) (i : ℕ) (y : Data (128 + JTransW.bk MC CLC + 32)) : Prop :=
  (∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r.val < 128 + JTransW.bk MC CLC + 12 → y.regs r = x.regs r) ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs nT = T.length ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + i * A ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.regs nh = (hitsF CL M Q gens perms (T.take i) X Y).length ∧
    (∀ p H rest, hitsF CL M Q gens perms (T.take i) X Y = (p, H) :: rest →
      GLPairAt w y.mem (y.regs pv) p (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs pH) H (y.regs frontier)) ∧
    ChainAt w y.mem (y.regs pc) ((hitsF CL M Q gens perms (T.take i) X Y).reverse.map Prod.fst)
      (y.regs frontier)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **One element of the transversal.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data (128 + JTransW.bk MC CLC + 32)} {d m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens T : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    {X Y : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hQ : VecListAt w x.mem (x.regs pq) Q f) (hone : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens f) (hgl : GLListAt w x.mem (x.regs pl) gens f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hm : x.regs mm = m) (hd : x.regs dd = d)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs pX) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs pY) Y f)
    (hT : GLPairListAt w x.mem (x.regs pT) T f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (hTQ : ∀ t ∈ T, IsQIsometry Q t)
    (hfit : Fits w (f + alloc MC CLC m gens.length perms.length Q T X Y))
    (y : Data (128 + JTransW.bk MC CLC + 32))
    (hy : HInv (CL := CL) (M := M) w x Q gens perms T X Y f
      (iterMax MC CLC m gens.length perms.length Q T X Y) (y.regs ii) y)
    (hlt : y.regs ii < T.length) :
    ∃ z, ExecWithin w (body MC CLC) y z (iterMax MC CLC m gens.length perms.length Q T X Y) ∧
      HInv (CL := CL) (M := M) w x Q gens perms T X Y f
        (iterMax MC CLC m gens.length perms.length Q T X Y) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_in, g_one, g_two, g_zero, g_nT, hfF, hFA, hmem, hnh, hfirst, hchain⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hfF hFA hfirst hchain
  set A := iterMax MC CLC m gens.length perms.length Q T X Y with hA
  have hcost : iterCost MC CLC m gens.length perms.length Q X Y T[i] ≤ A :=
    le_lmax (List.mem_map_of_mem (List.getElem_mem hlt))
  have hal : alloc MC CLC m gens.length perms.length Q T X Y = T.length * A := rfl
  have hiA : (i + 1) * A ≤ T.length * A := Nat.mul_le_mul_right _ hlt
  have hiA' : i * A + A = (i + 1) * A := by ring
  have hFend : F + A ≤ f + T.length * A := by omega
  have hbk := bk_ge MC CLC
  -- the inputs in `y`
  have y_in : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r.val < 128 + JTransW.bk MC CLC + 12 → y.regs r = x.regs r := g_in
  have yb : y.regs beta = radix w := by rw [y_in beta (by simp) (by simp), hbeta]
  have yh : y.regs half = w / 2 := by rw [y_in half (by simp) (by simp), hhalf]
  have hTy : GLPairListAt w y.mem (y.regs pT) T F := by
    rw [y_in pT (by simp) (by simp)]; exact (hT.mono_mem hmem).mono hfF
  have hYy : ShellCoW.RecordListAt w y.mem (y.regs pY) Y F := by
    rw [y_in pY (by simp) (by simp)]; exact (hY.mono_mem hmem).mono hfF
  have hc₁ : ColsOfIntW.alloc d + RecMapW.alloc d (βT Y T[i]) Y.length (tupMax Y) ≤ A := by
    unfold iterCost at hcost; omega
  unfold body
  wram_exec
  wram_call (pre_exec (MC := MC) (CLC := CLC) hw y hlt yb yh hF g_one hi hTy hYy
      (hfit.of_le (by omega)))
    with y₁ ⟨htp₁, hYt₁, hlo₁, hhi₁, hmem₁, hjb, hjh, hjn, hjd, hjq, hjo, hjph, hjpl, hjpp, hjpx,
      hjfr, hregs₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at htp₁ hYt₁ hlo₁ hhi₁ hjfr
  have m₁x : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c (by omega), hmem c hc]
  have hfF₁ : f ≤ F₁ := by omega
  have hbQ : ∀ i' j', (Q i' j').num.natAbs ≤ 2 ^ bT Q X Y T[i] ∧
      (Q i' j').den ≤ 2 ^ bT Q X Y T[i] := fun i' j' =>
    num_den_le_of_ratBits_le ((ratBits_le_matBits Q i' j').trans (le_max_left _ _))
  have hbR : ∀ r ∈ X ++ Y.map (recAct T[i]⁻¹), ∀ v ∈ r.2, ∀ c,
      (v c).num.natAbs ≤ 2 ^ bT Q X Y T[i] ∧ (v c).den ≤ 2 ^ bT Q X Y T[i] := fun r hr v hv c =>
    num_den_le_of_ratBits_le ((ratBits_le_recBits hr hv c).trans (le_max_right _ _))
  have hKR : ∀ r ∈ X ++ Y.map (recAct T[i]⁻¹), r.2.length ≤ kT X Y T[i] := fun r hr =>
    length_le_tupMax hr
  have hc₂ : ColsOfIntW.alloc d + RecMapW.alloc d (βT Y T[i]) Y.length (tupMax Y) +
      JTransW.alloc MC CLC d (bT Q X Y T[i]) (kT X Y T[i]) m gens.length perms.length X.length
        (Y.map (recAct T[i]⁻¹)).length + GLMulW.alloc d (isoD Q) + 2 ≤ A := by
    unfold iterCost at hcost; omega
  refine WP.seq ?_
  wram_call (JTransW.exec MC CLC hw (y₁.comap (jbank MC CLC)) (d := d) (b := bT Q X Y T[i])
      (K := kT X Y T[i]) (m := m) (f := F₁) (Q := Q) (gens := gens) (perms := perms) (X := X)
      (Y := Y.map (recAct T[i]⁻¹))
      (by show y₁.regs jBeta = radix w; exact hjb)
      (by show y₁.regs jHalf = w / 2; exact hjh)
      (by show y₁.regs jFr = F₁; exact hjfr)
      (by show VecListAt w y₁.mem (y₁.regs jPq) Q F₁
          rw [hjq, y_in pq (by simp) (by simp)]
          exact Proj.vecListAt_mono (hQ.mono_mem m₁x) hfF₁)
      (by show GLPairAt w y₁.mem (y₁.regs jPone) (1 : GL (Fin d) ℤ) F₁
          rw [hjo, y_in pone (by simp) (by simp)]
          exact (hone.mono_mem m₁x).mono hfF₁)
      (by show GLPairListAt w y₁.mem (y₁.regs jPh) gens F₁
          rw [hjph, y_in ph (by simp) (by simp)]
          exact (hgp.mono_mem m₁x).mono hfF₁)
      (by show GLListAt w y₁.mem (y₁.regs jPl) gens F₁
          rw [hjpl, y_in pl (by simp) (by simp)]
          exact (hgl.mono_mem m₁x).mono hfF₁)
      (by show PermListAt w y₁.mem (y₁.regs jPp) perms F₁
          rw [hjpp, y_in pp (by simp) (by simp)]
          exact (hperms.mono_mem m₁x).mono hfF₁)
      (by show y₁.regs jNn = m; rw [hjn, y_in mm (by simp) (by simp), hm])
      (by show y₁.regs jDd = d; rw [hjd, y_in dd (by simp) (by simp), hd])
      (by show CanonTransW.RecordListAt w y₁.mem (y₁.regs jPX) X F₁
          rw [hjpx, y_in pX (by simp) (by simp)]
          exact canonRecordListAt ((hX.mono_mem m₁x).mono hfF₁))
      (by show CanonTransW.RecordListAt w y₁.mem (y₁.regs jPY) _ F₁
          exact canonRecordListAt hYt₁)
      hQpd hgQ hbQ hbR hKR (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs jFr = v := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + JTransW.alloc MC CLC d (bT Q X Y T[i]) (kT X Y T[i]) m gens.length
      perms.length X.length (Y.map (recAct T[i]⁻¹)).length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      y₂.regs r = y₁.regs r := fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc]
  have kk₂ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r ≠ tp → r ≠ u → r ≠ cols → r ≠ yt → r ≠ frontier → y₂.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ h₄ h₅ => by rw [k₂ r hr, hregs₁ r hr h₁ h₂ h₃ h₄ h₅]
  have own : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
      r.val < 128 + JTransW.bk MC CLC + 12 → y₂.regs r = x.regs r := fun r hr h₁ => by
    rw [kk₂ r hr (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), g_in r hr h₁]
  have y₂one : y₂.regs one = 1 := by
    rw [kk₂ one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), g_one]
  have y₂two : y₂.regs two = 2 := by
    rw [kk₂ two (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), g_two]
  have y₂zero : y₂.regs zero = 0 := by
    rw [kk₂ zero (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), g_zero]
  have y₂nT : y₂.regs nT = T.length := by
    rw [kk₂ nT (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), g_nT]
  have y₂nh : y₂.regs nh = (hitsF CL M Q gens perms (T.take i) X Y).length := by
    rw [kk₂ nh (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hnh]
  have y₂pv : y₂.regs pv = y.regs pv := kk₂ pv (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have y₂pH : y₂.regs pH = y.regs pH := kk₂ pH (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have y₂pc : y₂.regs pc = y.regs pc := kk₂ pc (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have y₂ii : y₂.regs ii = i := by
    rw [kk₂ ii (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hi]
  have y₂tp : y₂.regs tp = y₁.regs tp := k₂ tp (by simp)
  have fi1 : Fits w (i + 1) := hfit.of_le (by have := hT.1; omega)
  have hstep := hitsF_take_succ CL M Q gens perms X Y hlt
  have htime : ColsOfIntW.time d + RecMapW.time d (βT Y T[i]) Y.length (tupMax Y) + 40 +
      JTransW.time MC CLC d (bT Q X Y T[i]) (kT X Y T[i]) m gens.length perms.length X.length
        (Y.map (recAct T[i]⁻¹)).length + (GLMulW.time d (isoD Q) + 20) + 12 ≤ A := by
    unfold iterCost at hcost; omega
  unfold post
  rcases hj : jTransporterF CL M Q gens perms X (Y.map (recAct T[i]⁻¹)) with _ | ⟨h, H⟩
  · simp only [hj] at hres₂
    have hok₂ : y₂.regs jOk = 0 := hres₂
    have hnone : hitOf CL M Q gens perms X Y T[i] = none := by simp [hitOf, hj]
    have hh : hitsF CL M Q gens perms (T.take (i + 1)) X Y =
        hitsF CL M Q gens perms (T.take i) X Y := by rw [hstep, hnone]; simp
    wram_exec [hF₂, hok₂, y₂one, y₂ii]
    refine ⟨⟨fun r hr h₁ => ?_, by wram_simp [y₂one], by wram_simp [y₂two], by wram_simp [y₂zero],
      by wram_simp [y₂nT], by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [m₂ c (by omega), hmem c hc], ?_, fun p H' rest hpr => ?_, ?_⟩,
      by wram_simp⟩
    · have n₁ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ s := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ ii := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact own r hr h₁
    · wram_simp; rw [hh, y₂nh]
    · rw [hh] at hpr
      obtain ⟨h₁, h₂⟩ := hfirst p H' rest hpr
      wram_simp
      rw [y₂pv, y₂pH]
      exact ⟨(h₁.mono_mem m₂).mono (by omega), (h₂.mono_mem m₂).mono (by omega)⟩
    · wram_simp
      rw [hh, y₂pc]
      exact ChainAt.mono (by omega) (ChainAt.mono_mem hchain m₂)
  · simp only [hj] at hres₂
    obtain ⟨hok₂, hra₂, hrh₂⟩ := hres₂
    have hok₂' : y₂.regs jOk = 1 := hok₂
    have hra₂' : GLPairAt w y₂.mem (y₂.regs jRa) h F₂ := by rw [← hF₂]; exact hra₂
    have hrh₂' : GLPairListAt w y₂.mem (y₂.regs jRh) H F₂ := by rw [← hF₂]; exact hrh₂
    have hsome : hitOf CL M Q gens perms X Y T[i] = some (T[i] * h, H) := by simp [hitOf, hj]
    have hh : hitsF CL M Q gens perms (T.take (i + 1)) X Y =
        hitsF CL M Q gens perms (T.take i) X Y ++ [(T[i] * h, H)] := by rw [hstep, hsome]; rfl
    obtain ⟨hhaut, -⟩ := mem_aut_of_jTransporterF CL M hQpd hgQ hρ hj
    have hTaut : T[i] ∈ aut Q := hTQ _ (List.getElem_mem hlt)
    have hbQ' : ∀ i' j', (Q i' j').num.natAbs ≤ 2 ^ matBits Q ∧ (Q i' j').den ≤ 2 ^ matBits Q :=
      fun i' j' => num_den_le_of_ratBits_le (ratBits_le_matBits Q i' j')
    have hL : ∀ g ∈ aut Q, ∀ r c, digitLen w (g.1 r c).natAbs ≤ isoD Q := fun g hg r c =>
      VecTransporterW.digitLen_le_isoL hw hQpd hbQ' g hg r c
    have hklen : (hitsF CL M Q gens perms (T.take i) X Y).length ≤ i := by
      rw [hitsF_eq]
      exact (List.length_filterMap_le _ _).trans (by simp)
    have fk1 : Fits w ((hitsF CL M Q gens perms (T.take i) X Y).length + 1) :=
      hfit.of_le (by have := hT.1; omega)
    have htpF₂ : GLPairAt w y₂.mem (y₂.regs tp) T[i] F₂ := by
      rw [y₂tp]
      exact (htp₁.mono_mem fun c hc => hmem₂ c hc).mono hlo₂'
    wram_exec [hF₂, hok₂', y₂one]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have r₃ : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), r ≠ frontier → r ≠ ok → r ≠ ra →
        r ≠ rh → y₃.regs r = y₂.regs r := fun r h₁ h₂ h₃ h₄ => by subst hy₃; wram_simp
    wram_call (hit_exec (MC := MC) (CLC := CLC) hw y₃ (F := F₂) (L := isoD Q)
        (k := (hitsF CL M Q gens perms (T.take i) X Y).length) (t := T[i]) (h := h)
        (by rw [r₃ beta (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), own beta (by simp) (by simp), hbeta])
        (by subst hy₃; wram_simp)
        (by rw [r₃ one (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), y₂one])
        (by rw [r₃ two (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), y₂two])
        (by rw [r₃ zero (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), y₂zero])
        (by rw [r₃ nh (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), y₂nh])
        (by rw [em₃, r₃ tp (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact htpF₂)
        (by rw [em₃, show y₃.regs ra = y₂.regs jRa by subst hy₃; wram_simp]; exact hra₂')
        (hL _ hTaut) (hL _ (inv_mem hTaut)) (hL _ hhaut) (hL _ (inv_mem hhaut)) fk1
        (hfit.of_le (by omega)))
      with y₄ ⟨hnh₄, hlo₄, hhi₄, hmem₄, hchain₄, hfirst₄, hkeep₄, hregs₄⟩
    have m₄ : ∀ c < F, y₄.mem c = y.mem c := fun c hc => by
      rw [hmem₄ c (by omega), em₃, m₂ c hc]
    have y₄ii : y₄.regs ii = i := by
      rw [hregs₄ ii (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        r₃ ii (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), y₂ii]
    have y₄one : y₄.regs one = 1 := by
      rw [hregs₄ one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        r₃ one (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]), y₂one]
    have keep4 : ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
        r ≠ prod → r ≠ frontier → r ≠ node → r ≠ s → r ≠ pc → r ≠ pv → r ≠ pH → r ≠ nh →
        r ≠ ok → r ≠ ra → r ≠ rh → y₄.regs r = y₂.regs r :=
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => by
        rw [hregs₄ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, r₃ r h₂ h₉ h₁₀ h₁₁]
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
    rw [hF₄] at hlo₄ hhi₄ hchain₄ hfirst₄
    wram_exec [y₄ii, y₄one]
    refine ⟨⟨fun r hr h₁ => ?_, ?_, ?_, ?_, ?_, by wram_simp; rw [hF₄]; omega,
      by wram_simp; rw [hF₄]; omega,
      fun c hc => by wram_simp; rw [m₄ c (by omega), hmem c hc], ?_, fun p H' rest hpr => ?_, ?_⟩,
      by wram_simp⟩
    · have n₆ : r ≠ ii := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [keep4 r hr (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
      exact own r hr h₁
    · wram_simp; exact y₄one
    · wram_simp
      rw [keep4 two (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂two]
    · wram_simp
      rw [keep4 zero (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂zero]
    · wram_simp
      rw [keep4 nT (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂nT]
    · wram_simp
      rw [hh, List.length_append, hnh₄]
      rfl
    · wram_simp
      rw [hF₄]
      rcases hcase : hitsF CL M Q gens perms (T.take i) X Y with _ | ⟨⟨p₀, H₀⟩, rest₀⟩
      · rw [hh, hcase] at hpr
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hpr
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hpr
        obtain ⟨hpv, hpH⟩ := hfirst₄ (by rw [hcase]; rfl)
        refine ⟨hpv, ?_⟩
        rw [hpH, show y₃.regs rh = y₂.regs jRh by subst hy₃; wram_simp]
        exact (hrh₂'.mono_mem fun c hc => by rw [hmem₄ c hc, em₃]).mono hlo₄
      · rw [hh, hcase] at hpr
        simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hpr
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hpr
        have hne : (hitsF CL M Q gens perms (T.take i) X Y).length ≠ 0 := by rw [hcase]; simp
        obtain ⟨hpv, hpH⟩ := hkeep₄ hne
        obtain ⟨h₁, h₂⟩ := hfirst _ _ rest₀ hcase
        rw [hpv, hpH, r₃ pv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          r₃ pH (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), y₂pv, y₂pH]
        exact ⟨(h₁.mono_mem m₄).mono (by omega), (h₂.mono_mem m₄).mono (by omega)⟩
    · wram_simp
      rw [hF₄, hh, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
      refine hchain₄ _ ?_
      rw [em₃, r₃ pc (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), y₂pc]
      exact ChainAt.mono (by omega) (ChainAt.mono_mem hchain m₂)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The transversal loop on the word RAM** (refines `hitsF CL M Q gens perms T X Y`). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, below the frontier `f`: the rows of a positive
definite `Q` (`pq`), the identity (`pone`), the generators `gens` of `J` (`Q`-isometries; with
inverses at `ph`, as matrices at `pl`), their images `perms` of degree `m` (`pp`, `mm`) under a
faithful representation, the dimension `d` (`dd`), coordinate records `X`, `Y` (`pX`, `pY`), and a
list `T` of `Q`-isometries with inverses (`pT`), with `f + alloc …` fitting a word, the program
leaves in `nh` the number of pairs `(t h_t, H)` of `hitsF`, the first pair at `pv` (`GLPairAt`) and
`pH` (`GLPairListAt`), and all products `t h_t` in the chain at `pc` (`ChainAt`, the last first),
within `time …` instructions: for each `t ∈ T` the columns of `t⁻¹` (`ColsOfIntW`),
`Y_t = t⁻¹ Y` (`RecMapW`), `J_{X→Y_t}` (`JTransW`, two [SW19] calls), and on success `t h_t`
(`GLMulW`) and a chain node (all appended at the frontier). Memory below `f` and the registers
`pq, …, half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (128 + JTransW.bk MC CLC + 32)) {d m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens T : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    {X Y : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens f) (hgl : GLListAt w x.mem (x.regs pl) gens f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hm : x.regs mm = m) (hd : x.regs dd = d)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs pX) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs pY) Y f)
    (hT : GLPairListAt w x.mem (x.regs pT) T f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (hTQ : ∀ t ∈ T, IsQIsometry Q t)
    (hfit : Fits w (f + alloc MC CLC m gens.length perms.length Q T X Y)) :
    ∃ y, ExecWithin w (program MC CLC) x y (time MC CLC m gens.length perms.length Q T X Y) ∧
      y.regs nh = (hitsF CL M Q gens perms T X Y).length ∧
      (∀ p H rest, hitsF CL M Q gens perms T X Y = (p, H) :: rest →
        GLPairAt w y.mem (y.regs pv) p (y.regs frontier) ∧
        GLPairListAt w y.mem (y.regs pH) H (y.regs frontier)) ∧
      ChainAt w y.mem (y.regs pc) ((hitsF CL M Q gens perms T X Y).reverse.map Prod.fst)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc MC CLC m gens.length perms.length Q T X Y ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
        r.val < 128 + JTransW.bk MC CLC + 12 → y.regs r = x.regs r := by
  have hal : alloc MC CLC m gens.length perms.length Q T X Y =
      T.length * iterMax MC CLC m gens.length perms.length Q T X Y := rfl
  have hTn : x.mem (x.regs pT) = T.length := hT.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program setup
  wram_exec [hTn]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁ii : x₁.regs ii = 0 := by subst hx₁; wram_simp
  have hI₁ : HInv (CL := CL) (M := M) w x Q gens perms T X Y f
      (iterMax MC CLC m gens.length perms.length Q T X Y) (x₁.regs ii) x₁ := by
    rw [hx₁ii]
    refine ⟨fun r hr h₁ => ?_, by subst hx₁; wram_simp, by subst hx₁; wram_simp,
      by subst hx₁; wram_simp, by subst hx₁; wram_simp, ?_, ?_, fun c _ => by subst hx₁; rfl,
      ?_, fun p H rest hpr => ?_, ?_⟩
    · have n₁ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ two := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ nT := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ nh := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ ii := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁; wram_simp
    · subst hx₁; wram_simp [hf]; omega
    · subst hx₁; wram_simp [hf]; omega
    · subst hx₁; wram_simp; simp [hitsF]
    · simp [hitsF] at hpr
    · simp [hitsF, ChainAt]
  obtain ⟨y, hy, hIy, -⟩ := ExecWithin.loop_count (index := ii) (limit := nT) (N := T.length)
    (body := body MC CLC) (HInv (CL := CL) (M := M) w x Q gens perms T X Y f
      (iterMax MC CLC m gens.length perms.length Q T X Y))
    (fun y hy => hy.2.2.2.2.1)
    (body_step hw hbeta hhalf hQ hone hgp hgl hperms hm hd hX hY hT hQpd hgQ hρ hTQ hfit)
    (by rw [hx₁ii]; omega) hI₁
  rw [hx₁ii, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨g_in, -, -, -, -, hfF, hFA, hmem, hnh, hfirst, hchain⟩ := hIy
  rw [hitsF_take_length] at hnh hfirst hchain
  exact ⟨by unfold time; omega, hnh, hfirst, hchain, hfF, by rw [hal]; exact hFA, hmem, g_in⟩

/-- **The transversal loop on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (gr : Fin (128 + JTransW.bk MC CLC + 32) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {d m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens T : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    {X Y : List (Record d)}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (hone : GLPairAt w x.mem (x.regs (gr pone)) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs (gr ph)) gens f)
    (hgl : GLListAt w x.mem (x.regs (gr pl)) gens f)
    (hperms : PermListAt w x.mem (x.regs (gr pp)) perms f) (hm : x.regs (gr mm) = m)
    (hd : x.regs (gr dd) = d) (hX : ShellCoW.RecordListAt w x.mem (x.regs (gr pX)) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs (gr pY)) Y f)
    (hT : GLPairListAt w x.mem (x.regs (gr pT)) T f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (hTQ : ∀ t ∈ T, IsQIsometry Q t)
    (hfit : Fits w (f + alloc MC CLC m gens.length perms.length Q T X Y)) :
    ∃ y, ExecWithin w ((program MC CLC).rename gr) x y
        (time MC CLC m gens.length perms.length Q T X Y) ∧
      y.regs (gr nh) = (hitsF CL M Q gens perms T X Y).length ∧
      (∀ p H rest, hitsF CL M Q gens perms T X Y = (p, H) :: rest →
        GLPairAt w y.mem (y.regs (gr pv)) p (y.regs (gr frontier)) ∧
        GLPairListAt w y.mem (y.regs (gr pH)) H (y.regs (gr frontier))) ∧
      ChainAt w y.mem (y.regs (gr pc)) ((hitsF CL M Q gens perms T X Y).reverse.map Prod.fst)
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc MC CLC m gens.length perms.length Q T X Y ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (128 + JTransW.bk MC CLC + 32), 128 + JTransW.bk MC CLC ≤ r.val →
        r.val < 128 + JTransW.bk MC CLC + 12 → y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec hw (x.comap gr) hbeta hhalf hf hQ hone hgp hgl hperms hm hd hX hY hT hQpd hgQ hρ hTQ
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end HitsW

end PointFilterW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm TupleTransporterW

/-! ### The union step on the word RAM: `assembleF` and the output -/

namespace AsmW

open PointFilterF Heights

variable {M : MembershipOracle} {MC : MembershipCode M}

/-- Input: the number of pairs. -/
abbrev nh : Fin (MC.r + 160) := ⟨MC.r + 128 + 0, by omega⟩
/-- Input: the address of the first product `v` (`GLPairAt`). -/
abbrev pv : Fin (MC.r + 160) := ⟨MC.r + 128 + 1, by omega⟩
/-- Input: the address of the generators `H` of `J_X` (`GLPairListAt`). -/
abbrev pH : Fin (MC.r + 160) := ⟨MC.r + 128 + 2, by omega⟩
/-- Input: the chain of the products (`ChainAt`, the last first). -/
abbrev pc : Fin (MC.r + 160) := ⟨MC.r + 128 + 3, by omega⟩
/-- Input: the address of the coset `C` (`CosetAt`). -/
abbrev pC : Fin (MC.r + 160) := ⟨MC.r + 128 + 4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (MC.r + 160) := ⟨MC.r + 128 + 5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (MC.r + 160) := ⟨MC.r + 128 + 6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (MC.r + 160) := ⟨MC.r + 128 + 7, by omega⟩
/-- Output: the address of the result (`OptRepGensAt`). -/
abbrev res : Fin (MC.r + 160) := ⟨MC.r + 128 + 8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (MC.r + 160) := ⟨MC.r + 128 + 9, by omega⟩
/-- Constant two. -/
abbrev two : Fin (MC.r + 160) := ⟨MC.r + 128 + 10, by omega⟩
/-- Constant three. -/
abbrev three : Fin (MC.r + 160) := ⟨MC.r + 128 + 11, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (MC.r + 160) := ⟨MC.r + 128 + 12, by omega⟩
/-- The length of `H`. -/
abbrev nH : Fin (MC.r + 160) := ⟨MC.r + 128 + 13, by omega⟩
/-- The length of the generator list `H ++ v⁻¹ (t h_t)`. -/
abbrev tot : Fin (MC.r + 160) := ⟨MC.r + 128 + 14, by omega⟩
/-- The address of the generator list (`GLListAt`). -/
abbrev arr : Fin (MC.r + 160) := ⟨MC.r + 128 + 15, by omega⟩
/-- The counter. -/
abbrev kk : Fin (MC.r + 160) := ⟨MC.r + 128 + 16, by omega⟩
/-- The current chain node. -/
abbrev node : Fin (MC.r + 160) := ⟨MC.r + 128 + 17, by omega⟩
/-- The table of `v⁻¹`. -/
abbrev vi : Fin (MC.r + 160) := ⟨MC.r + 128 + 18, by omega⟩
/-- The table of the current product `t h_t`. -/
abbrev prd : Fin (MC.r + 160) := ⟨MC.r + 128 + 19, by omega⟩
/-- Scratch. -/
abbrev u : Fin (MC.r + 160) := ⟨MC.r + 128 + 20, by omega⟩
/-- The address of the pruned generators. -/
abbrev gs : Fin (MC.r + 160) := ⟨MC.r + 128 + 21, by omega⟩
/-- The address of the representative images. -/
abbrev img : Fin (MC.r + 160) := ⟨MC.r + 128 + 22, by omega⟩
/-- The table of `v`. -/
abbrev vm : Fin (MC.r + 160) := ⟨MC.r + 128 + 23, by omega⟩
/-- Scratch. -/
abbrev t : Fin (MC.r + 160) := ⟨MC.r + 128 + 24, by omega⟩
/-- Scratch. -/
abbrev s : Fin (MC.r + 160) := ⟨MC.r + 128 + 25, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (MC.r + 160) := ⟨MC.r + 128 + 26, by omega⟩

/-- Bank register `MatMulW.pa`. -/
abbrev aPa : Fin (MC.r + 160) := ⟨48, by omega⟩
/-- Bank register `MatMulW.pb`. -/
abbrev aPb : Fin (MC.r + 160) := ⟨49, by omega⟩
/-- Bank register `MatMulW.beta`. -/
abbrev aBeta : Fin (MC.r + 160) := ⟨50, by omega⟩
/-- Bank register `MatMulW.frontier`. -/
abbrev aFr : Fin (MC.r + 160) := ⟨51, by omega⟩
/-- Bank register `MatMulW.res`. -/
abbrev aRes : Fin (MC.r + 160) := ⟨52, by omega⟩
/-- Bank register `MatPruneW.pl`. -/
abbrev qPl : Fin (MC.r + 160) := ⟨MC.r + 58, by omega⟩
/-- Bank register `MatPruneW.beta`. -/
abbrev qBeta : Fin (MC.r + 160) := ⟨MC.r + 59, by omega⟩
/-- Bank register `MatPruneW.half`. -/
abbrev qHalf : Fin (MC.r + 160) := ⟨MC.r + 60, by omega⟩
/-- Bank register `MatPruneW.frontier`. -/
abbrev qFr : Fin (MC.r + 160) := ⟨MC.r + 61, by omega⟩
/-- Bank register `MatPruneW.res`. -/
abbrev qRes : Fin (MC.r + 160) := ⟨MC.r + 62, by omega⟩
/-- Bank register `ImageW.pc`. -/
abbrev iPc : Fin (MC.r + 160) := ⟨119, by omega⟩
/-- Bank register `ImageW.pg`. -/
abbrev iPg : Fin (MC.r + 160) := ⟨120, by omega⟩
/-- Bank register `ImageW.beta`. -/
abbrev iBeta : Fin (MC.r + 160) := ⟨121, by omega⟩
/-- Bank register `ImageW.half`. -/
abbrev iHalf : Fin (MC.r + 160) := ⟨122, by omega⟩
/-- Bank register `ImageW.frontier`. -/
abbrev iFr : Fin (MC.r + 160) := ⟨123, by omega⟩
/-- Bank register `ImageW.res`. -/
abbrev iRes : Fin (MC.r + 160) := ⟨124, by omega⟩
/-- Bank register `SentW.fl`. -/
abbrev eFl : Fin (MC.r + 160) := ⟨0, by omega⟩
/-- Bank register `SentW.lim`. -/
abbrev eLim : Fin (MC.r + 160) := ⟨1, by omega⟩
/-- Bank register `SentW.vv`. -/
abbrev eVv : Fin (MC.r + 160) := ⟨2, by omega⟩
/-- Bank register `SentW.one`. -/
abbrev eOne : Fin (MC.r + 160) := ⟨3, by omega⟩

/-- The bank of `MatMulW`. -/
abbrev abank (MC : MembershipCode M) : Fin 65 → Fin (MC.r + 160) := natBank (by omega)
/-- The bank of `MatPruneW`. -/
abbrev qbank (MC : MembershipCode M) : Fin (MC.r + 72) → Fin (MC.r + 160) := natBank (by omega)
/-- The bank of `ImageW`. -/
abbrev ibank (MC : MembershipCode M) : Fin 127 → Fin (MC.r + 160) := natBank (by omega)
/-- The bank of `SentW`. -/
abbrev ebank (MC : MembershipCode M) : Fin 4 → Fin (MC.r + 160) := natBank (by omega)

/-- No pair: the result `[0, _]`. -/
def noneOut (MC : MembershipCode M) : Code .standard (MC.r + 160) :=
  ram[ res ← frontier; *res ← zero; frontier ← res + two ]

/-- Copy the pointer to the matrix of `H[k]` into the cell `arr + 1 + k`. -/
def copyBody (MC : MembershipCode M) : Code .standard (MC.r + 160) := ram[
  t ← pH + one; t ← t + kk; t ← *t; t ← *t; u ← arr + one; u ← u + kk; *u ← t; kk ← kk + one ]

/-- The generators `H`. -/
def copyLoop (MC : MembershipCode M) : Code .standard (MC.r + 160) := .loop (.lt kk nH) (copyBody MC)

/-- The product `v⁻¹ (t h_t)` for the chain node `k` (the pair `nh - 1 - k`), its pointer in the
cell `arr + 1 + nH + (nh - 1 - k)`, and the next node. -/
def prodBody (MC : MembershipCode M) : Code .standard (MC.r + 160) := ram[
  prd ← *node; prd ← *prd;
  aPa ← vi; aPb ← prd; aBeta ← beta; aFr ← frontier; ⟪MatMulW.program.rename (abank MC)⟫;
  frontier ← aFr; s ← aRes;
  u ← nh - one; u ← u - kk; u ← u + nH; u ← u + arr; u ← u + one; *u ← s;
  node ← node + one; node ← *node; kk ← kk + one ]

/-- All products. -/
def prodLoop (MC : MembershipCode M) : Code .standard (MC.r + 160) := .loop (.lt kk nh) (prodBody MC)

/-- The list `[|H| + nh, …]` at the frontier, the pointers of `H`, and the product cells filled
with the sentinel. -/
def part1 (MC : MembershipCode M) : Code .standard (MC.r + 160) := ram[
  nH ← *pH; tot ← nH + nh;
  arr ← frontier; *arr ← tot; u ← arr + one; frontier ← u + tot;
  kk ← #0; ⟪copyLoop MC⟫;
  t ← arr + one; t ← t + nH; eFl ← t; eLim ← frontier; eVv ← vv; eOne ← one;
  ⟪SentW.program.rename (ebank MC)⟫ ]

/-- Pruning (`MatPruneW`), the images `C.image v` (`ImageW`), and the result `[1, →images, →gens]`. -/
def part3 (MC : MembershipCode M) : Code .standard (MC.r + 160) := ram[
  qPl ← arr; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(MatPruneW.program MC).rename (qbank MC)⟫;
  gs ← qRes; frontier ← qFr;
  vm ← *pv; iPc ← pC; iPg ← vm; iBeta ← beta; iHalf ← half; iFr ← frontier;
  ⟪ImageW.program.rename (ibank MC)⟫;
  img ← iRes; frontier ← iFr;
  res ← frontier; *res ← one; t ← res + one; *t ← img; t ← t + one; *t ← gs;
  frontier ← res + three ]

/-- At least one pair: the generator list, the products, then pruning and the result. -/
def someOut (MC : MembershipCode M) : Code .standard (MC.r + 160) := ram[
  ⟪part1 MC⟫; vi ← pv + one; vi ← *vi; node ← pc; kk ← #0; ⟪prodLoop MC⟫; ⟪part3 MC⟫ ]

/-- **The union step** `assembleF M hits` and the output `(C.image v, gens)` (`OptRepGensAt`). -/
def program (MC : MembershipCode M) : Code .standard (MC.r + 160) := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0; t ← width%; t ← t - one; vv ← one <<< t;
  vv ← vv - one; vv ← vv + vv; vv ← vv + one;
  if nh = zero then [ ⟪noneOut MC⟫ ] else [ ⟪someOut MC⟫ ] ]


/-! #### No pair -/

/-- **No pair**: the result `[0, _]` at the frontier. -/
theorem noneOut_exec {w : ℕ} (x : Data (MC.r + 160)) {F : ℕ} (hF : x.regs frontier = F)
    (hzero : x.regs zero = 0) (htwo : x.regs two = 2) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (noneOut MC) x y 3 ∧ y.regs res = F ∧ y.mem F = 0 ∧
      y.regs frontier = F + 2 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (MC.r + 160), r ≠ res → r ≠ frontier → y.regs r = x.regs r := by
  unfold noneOut
  wram_exec [hF, hzero, htwo]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun c hc => by wram_simp,
    fun r h₁ h₂ => by wram_simp⟩

/-! #### The pointers of `H` -/

/-- The registers written by the copying loop. -/
def copyRegs : List (Fin (MC.r + 160)) := [t, u, kk]

/-- The invariant of the copying loop after `k` pointers, for the list at `A`, `H` at `PH` and
the memory `M₀` at the start. -/
def CopyInv (A PH : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data (MC.r + 160)) (k : ℕ) (y : Data (MC.r + 160)) :
    Prop :=
  (∀ q : Fin (MC.r + 160), q ∉ copyRegs (MC := MC) → y.regs q = x₀.regs q) ∧
    (∀ c, (c < A + 1 ∨ A + 1 + k ≤ c) → y.mem c = M₀ c) ∧
    ∀ k' < k, y.mem (A + 1 + k') = M₀ (M₀ (PH + 1 + k'))

private theorem copy_step {w A PH nHv : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data (MC.r + 160)}
    (hx₀arr : x₀.regs arr = A) (hx₀pH : x₀.regs pH = PH) (hx₀one : x₀.regs one = 1)
    (hx₀nH : x₀.regs nH = nHv) (hPH : PH + nHv < A) (hptrs : ∀ k' < nHv, M₀ (PH + 1 + k') < A)
    (hfit : Fits w (A + 1 + nHv))
    (y : Data (MC.r + 160)) (hy : CopyInv A PH M₀ x₀ (y.regs kk) y) (hk : y.regs kk < nHv) :
    ∃ z, ExecWithin w (copyBody MC) y z 8 ∧ CopyInv A PH M₀ x₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hfz, hyM, hdone⟩ := hy
  obtain ⟨k, hkv⟩ : ∃ v, y.regs kk = v := ⟨_, rfl⟩
  rw [hkv] at hk hdone ⊢
  have yarr : y.regs arr = A := (hfz arr (by simp [copyRegs, Fin.ext_iff])).trans hx₀arr
  have ypH : y.regs pH = PH := (hfz pH (by simp [copyRegs, Fin.ext_iff])).trans hx₀pH
  have yone : y.regs one = 1 := (hfz one (by simp [copyRegs, Fin.ext_iff])).trans hx₀one
  have f₁ : Fits w (PH + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (PH + 1 + k) := hfit.of_le (by omega)
  have f₃ : Fits w (A + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (A + 1 + k) := hfit.of_le (by omega)
  have f₅ : Fits w (k + 1) := hfit.of_le (by omega)
  have r₁ : y.mem (PH + 1 + k) = M₀ (PH + 1 + k) := hyM _ (Or.inl (by omega))
  obtain ⟨P₁, hP₁⟩ : ∃ v, M₀ (PH + 1 + k) = v := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ v, y.mem P₁ = v := ⟨_, rfl⟩
  unfold copyBody
  wram_exec [ypH, yone, hkv, r₁, hP₁, hP₂, yarr]
  refine ⟨⟨fun q hq => ?_, fun c hc => ?_, fun k' hk' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃⟩ := hq'
    wram_simp
    exact hfz q hq
  · have : A + 1 + k ≠ c := by omega
    wram_simp
    exact hyM c (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | rfl
    · have : A + 1 + k ≠ A + 1 + k' := by omega
      wram_simp
      exact hdone k' hk''
    · wram_simp
      rw [← hP₂, ← hP₁, hyM _ (Or.inl (by have := hptrs _ hk; omega))]

/-- **The pointers of `H`.** -/
private theorem copyLoop_exec {w : ℕ} (x : Data (MC.r + 160)) {A PH nHv : ℕ}
    (hk0 : x.regs kk = 0) (harr : x.regs arr = A) (hpH : x.regs pH = PH) (hone : x.regs one = 1)
    (hnH : x.regs nH = nHv) (hPH : PH + nHv < A) (hptrs : ∀ k' < nHv, x.mem (PH + 1 + k') < A)
    (hfit : Fits w (A + 1 + nHv)) :
    ∃ y, ExecWithin w (copyLoop MC) x y (nHv * 10 + 2) ∧ CopyInv A PH x.mem x nHv y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := nH)
    (N := nHv) (T := 8) (body := copyBody MC) (x := x)
    (fun k y => CopyInv A PH x.mem x k y)
    (fun y hy => (hy.1 nH (by simp [copyRegs, Fin.ext_iff])).trans hnH)
    (fun y hy hk => copy_step harr hpH hone hnH hPH hptrs hfit y hy hk)
    (by omega) (by rw [hk0]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩)
  rw [hk0, Nat.sub_zero] at hy
  exact ⟨y, hy, hyI⟩


set_option maxHeartbeats 4000000 in
/-- **The generator list**: `[|H| + nh, →H[0], …, →H[|H|-1], sentinels]` at the frontier `F`. -/
theorem part1_exec {w : ℕ} (x : Data (MC.r + 160)) {d F nhv : ℕ} {H : List (GL (Fin d) ℤ)}
    (hF : x.regs frontier = F) (hnh : x.regs nh = nhv) (hone : x.regs one = 1)
    (hvv : x.regs vv = 2 ^ w - 1) (hH : GLPairListAt w x.mem (x.regs pH) H F)
    (hfit : Fits w (F + 1 + H.length + nhv)) :
    ∃ y, ExecWithin w (part1 MC) x y (H.length * 10 + nhv * 4 + 30) ∧
      y.regs arr = F ∧ y.regs nH = H.length ∧ y.regs frontier = F + 1 + (H.length + nhv) ∧
      y.mem F = H.length + nhv ∧
      (∀ k < H.length, y.mem (F + 1 + k) = x.mem (x.mem (x.regs pH + 1 + k))) ∧
      (∀ j < nhv, y.mem (F + 1 + H.length + j) = 2 ^ w - 1) ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → r ≠ nH → r ≠ tot → r ≠ arr → r ≠ u →
        r ≠ frontier → r ≠ kk → r ≠ t → y.regs r = x.regs r := by
  obtain ⟨PH, hPH⟩ : ∃ p, x.regs pH = p := ⟨_, rfl⟩
  have hH' := hH
  rw [hPH] at hH'
  obtain ⟨hHf, hHn, hHr⟩ := hH'
  have hptrs : ∀ k' < H.length, x.mem (PH + 1 + k') < F := fun k' hk' => by
    have := (hHr k' hk').1; omega
  have f₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (F + 1 + (H.length + nhv)) := hfit.of_le (by omega)
  have f₃ : Fits w (H.length + nhv) := hfit.of_le (by omega)
  have f₄ : Fits w (F + 1 + H.length) := hfit.of_le (by omega)
  unfold part1
  wram_exec [hPH, hHn, hnh, hF, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : ∀ c, c ≠ F → x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have m₁F : x₁.mem F = H.length + nhv := by subst hx₁; wram_simp
  have x₁kk : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have x₁arr : x₁.regs arr = F := by subst hx₁; wram_simp
  have x₁pH : x₁.regs pH = PH := by subst hx₁; wram_simp [hPH]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [hone]
  have x₁nH : x₁.regs nH = H.length := by subst hx₁; wram_simp
  wram_call (copyLoop_exec x₁ x₁kk x₁arr x₁pH x₁one x₁nH (by omega)
      (fun k' hk' => by rw [m₁ _ (by omega)]; exact hptrs k' hk') (hfit.of_le (by omega)))
    with x₂ ⟨hfz₂, hM₂, hdone₂⟩
  have k₂ : ∀ q : Fin (MC.r + 160), q ∉ copyRegs (MC := MC) → x₂.regs q = x₁.regs q := hfz₂
  have x₂arr : x₂.regs arr = F := by rw [k₂ arr (by simp [copyRegs, Fin.ext_iff]), x₁arr]
  have x₂nH : x₂.regs nH = H.length := by rw [k₂ nH (by simp [copyRegs, Fin.ext_iff]), x₁nH]
  have x₂one : x₂.regs one = 1 := by rw [k₂ one (by simp [copyRegs, Fin.ext_iff]), x₁one]
  have x₂vv : x₂.regs vv = 2 ^ w - 1 := by
    rw [k₂ vv (by simp [copyRegs, Fin.ext_iff])]; subst hx₁; wram_simp [hvv]
  have x₂fr : x₂.regs frontier = F + 1 + (H.length + nhv) := by
    rw [k₂ frontier (by simp [copyRegs, Fin.ext_iff])]; subst hx₁; wram_simp
  wram_exec [x₂arr, x₂nH, x₂one, x₂vv, x₂fr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  wram_call (SentW.exec_rename (ebank MC) (natBank_injective _) x₃ (A := F + 1 + H.length)
      (B := F + 1 + (H.length + nhv)) (v := 2 ^ w - 1)
      (by show x₃.regs eFl = F + 1 + H.length; subst hx₃; wram_simp)
      (by show x₃.regs eLim = F + 1 + (H.length + nhv); subst hx₃; wram_simp)
      (by omega) (by show x₃.regs eVv = 2 ^ w - 1; subst hx₃; wram_simp)
      (by show x₃.regs eOne = 1; subst hx₃; wram_simp) f₂)
    with x₄ ⟨hfill₄, hout₄, -, -, -, -, hframe₄⟩
  have k₄ : ∀ r : Fin (MC.r + 160), 4 ≤ r.val → x₄.regs r = x₃.regs r :=
    fun r hr => hframe₄ r (natBank_ne _ hr)
  have m₄ : ∀ c, (c < F + 1 + H.length ∨ F + 1 + (H.length + nhv) ≤ c) → x₄.mem c = x₂.mem c :=
    fun c hc => by rw [hout₄ c hc, em₃]
  refine ⟨by omega, ?_, ?_, ?_, ?_, fun k hk => ?_, fun j hj => ?_, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · rw [k₄ arr (by simp)]; subst hx₃; wram_simp [x₂arr]
  · rw [k₄ nH (by simp)]; subst hx₃; wram_simp [x₂nH]
  · rw [k₄ frontier (by simp)]; subst hx₃; wram_simp [x₂fr]
  · rw [m₄ F (Or.inl (by omega)), hM₂ F (Or.inl (by omega)), m₁F]
  · rw [m₄ _ (Or.inl (by omega)), hdone₂ k hk, m₁ (PH + 1 + k) (by omega),
      m₁ (x.mem (PH + 1 + k)) (by have := hptrs k hk; omega), hPH]
  · exact hfill₄ _ (by omega) (by omega)
  · rw [m₄ c (Or.inl (by omega)), hM₂ c (Or.inl (by omega)), m₁ c (by omega)]
  · have n₁ : r ≠ eFl := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 0; omega)
    have n₂ : r ≠ eLim := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 1; omega)
    have n₃ : r ≠ eVv := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 2; omega)
    have n₄ : r ≠ eOne := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 3; omega)
    rw [k₄ r (by omega)]
    have e₃ : x₃.regs r = x₂.regs r := by subst hx₃; wram_simp
    rw [e₃, k₂ r (by
      simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₇, h₄, h₆⟩)]
    subst hx₁; wram_simp


/-! #### The products `v⁻¹ (t h_t)` -/

/-- The invariant of the loop over the products after `k` chain nodes: the products `Ps` (the
first components of the pairs, so that the chain holds `Ps.reverse`), the list at `F` with `nHv`
pointers of `H`, the products from `F₀` with `MA` cells each. -/
def ProdInv (w : ℕ) (x₀ : Data (MC.r + 160)) {d : ℕ} (v : GL (Fin d) ℤ)
    (Ps : List (GL (Fin d) ℤ)) (F nHv F₀ MA : ℕ) (k : ℕ) (y : Data (MC.r + 160)) : Prop :=
  (∀ q : Fin (MC.r + 160), MC.r + 128 ≤ q.val → q ≠ node → q ≠ kk → q ≠ prd → q ≠ s → q ≠ u →
      q ≠ frontier → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * MA ∧
    (∀ c < F + 1 + nHv, y.mem c = x₀.mem c) ∧
    ChainAt w y.mem (y.regs node) (Ps.reverse.drop k) F ∧
    ∀ (j : ℕ) (hj : j < Ps.length),
      (Ps.length - k ≤ j →
        IntMatTableAt w y.mem (y.mem (F + 1 + nHv + j)) (v⁻¹ * Ps[j]).1 (y.regs frontier)) ∧
      (j < Ps.length - k → y.mem (F + 1 + nHv + j) = 2 ^ w - 1)

set_option maxHeartbeats 4000000 in
/-- **One product.** -/
private theorem prod_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data (MC.r + 160)} {d : ℕ}
    {v : GL (Fin d) ℤ} {Ps : List (GL (Fin d) ℤ)} {F nHv L : ℕ}
    (hx₀beta : x₀.regs beta = radix w) (hx₀one : x₀.regs one = 1)
    (hx₀nh : x₀.regs nh = Ps.length) (hx₀nH : x₀.regs nH = nHv) (hx₀arr : x₀.regs arr = F)
    (hvi : IntMatTableAt w x₀.mem (x₀.regs vi) v⁻¹.1 F)
    (hLv : ∀ r c, digitLen w (v⁻¹.1 r c).natAbs ≤ L)
    (hLP : ∀ p ∈ Ps, ∀ r c, digitLen w (p.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + 1 + nHv + Ps.length + Ps.length * MatMulW.alloc d L L))
    (y : Data (MC.r + 160))
    (hy : ProdInv w x₀ v Ps F nHv (F + 1 + nHv + Ps.length) (MatMulW.alloc d L L) (y.regs kk) y)
    (hlt : y.regs kk < Ps.length) :
    ∃ z, ExecWithin w (prodBody MC) y z (MatMulW.time d L L + 20) ∧
      ProdInv w x₀ v Ps F nHv (F + 1 + nHv + Ps.length) (MatMulW.alloc d L L) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_in, hF₀, hFr, hmem, hch, hcells⟩ := hy
  obtain ⟨Fr, hFrv⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hFrv] at hF₀ hFr hcells
  set nhv := Ps.length with hnhv
  have hkA : (k + 1) * MatMulW.alloc d L L ≤ nhv * MatMulW.alloc d L L :=
    Nat.mul_le_mul_right _ hlt
  have hkA' : k * MatMulW.alloc d L L + MatMulW.alloc d L L = (k + 1) * MatMulW.alloc d L L := by
    ring
  -- the chain node
  have hrev : Ps.reverse.drop k = Ps.reverse[k]'(by rw [List.length_reverse]; exact hlt) ::
      Ps.reverse.drop (k + 1) := List.drop_eq_getElem_cons _
  rw [hrev] at hch
  obtain ⟨hn1, hpair, htail⟩ := hch
  obtain ⟨N, hN⟩ : ∃ v, y.regs node = v := ⟨_, rfl⟩
  rw [hN] at hn1 hpair htail
  have hj₀ : nhv - 1 - k < nhv := by omega
  have hPk : Ps.reverse[k]'(by rw [List.length_reverse]; exact hlt) = Ps[nhv - 1 - k] := by
    rw [List.getElem_reverse]
  rw [hPk] at hpair
  obtain ⟨hpF, hpM, -⟩ := hpair
  obtain ⟨PR, hPR⟩ : ∃ v, y.mem (y.mem N) = v := ⟨_, rfl⟩
  rw [hPR] at hpM
  have yb : y.regs beta = radix w := by
    rw [g_in beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hx₀beta]
  have yvi : y.regs vi = x₀.regs vi := g_in vi (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])
  have hviF : IntMatTableAt w y.mem (x₀.regs vi) v⁻¹.1 Fr :=
    (hvi.mono_mem fun c hc => hmem c (by omega)).mono (by omega)
  have hFS : Fits w (Fr + MatMulW.alloc d L L) := hfit.of_le (by omega)
  unfold prodBody
  wram_exec [hN, hPR, yvi, yb, hFrv]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ q : Fin (MC.r + 160), MC.r + 128 ≤ q.val → q ≠ prd → y₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ aPa := Fin.ne_of_val_ne (by show (q : ℕ) ≠ 48; omega)
    have n₂ : q ≠ aPb := Fin.ne_of_val_ne (by show (q : ℕ) ≠ 49; omega)
    have n₃ : q ≠ aBeta := Fin.ne_of_val_ne (by show (q : ℕ) ≠ 50; omega)
    have n₄ : q ≠ aFr := Fin.ne_of_val_ne (by show (q : ℕ) ≠ 51; omega)
    subst hy₁; wram_simp
  wram_call (MatMulW.exec hw (y₁.comap (abank MC)) (dim := d) (L₁ := L) (L₂ := L) (f := Fr)
      (A := v⁻¹.1) (B := (Ps[nhv - 1 - k]).1)
      (by show y₁.regs aBeta = radix w; subst hy₁; wram_simp [yb])
      (by show y₁.regs aFr = Fr; subst hy₁; wram_simp [hFrv])
      (by show IntMatTableAt w y₁.mem (y₁.regs aPa) v⁻¹.1 Fr
          rw [em₁]; subst hy₁; wram_simp [yvi]; exact hviF)
      (by show IntMatTableAt w y₁.mem (y₁.regs aPb) (Ps[nhv - 1 - k]).1 Fr
          rw [em₁]; subst hy₁; wram_simp; exact hpM.mono (by omega))
      hLv (hLP _ (List.getElem_mem hj₀)) hFS)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hfoot₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs aFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs aRes = Fr := hres₂
  have hhi₂' : F₂ ≤ Fr + MatMulW.alloc d L L := by rw [← hF₂]; exact hhi₂
  have hfoot₂' : ∀ m' : ℕ → ℕ, (∀ c, Fr ≤ c → c < F₂ → m' c = y₂.mem c) →
      IntMatTableAt w m' Fr (v⁻¹.1 * (Ps[nhv - 1 - k]).1) F₂ := by rw [← hF₂]; exact hfoot₂
  have hlo₂ : Fr + 2 ≤ F₂ := by
    exact IntMatTableAt.addr_le (hfoot₂' y₂.mem fun _ _ _ => rfl)
  have k₂ : ∀ q : Fin (MC.r + 160), MC.r + 128 ≤ q.val → q ≠ prd → y₂.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₂ q (natBank_ne _ (by omega)), g₁ q hq h₁]
  have m₂ : ∀ c < Fr, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂nh : y₂.regs nh = nhv := by
    rw [k₂ nh (by simp) (by simp [Fin.ext_iff]), g_in nh (by simp) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hx₀nh]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp) (by simp [Fin.ext_iff]), g_in one (by simp) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hx₀one]
  have y₂nH : y₂.regs nH = nHv := by
    rw [k₂ nH (by simp) (by simp [Fin.ext_iff]), g_in nH (by simp) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hx₀nH]
  have y₂arr : y₂.regs arr = F := by
    rw [k₂ arr (by simp) (by simp [Fin.ext_iff]), g_in arr (by simp) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hx₀arr]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by simp) (by simp [Fin.ext_iff]), hk]
  have y₂node : y₂.regs node = N := by rw [k₂ node (by simp) (by simp [Fin.ext_iff]), hN]
  have hcell : F + 1 + nHv + (nhv - 1 - k) < F + 1 + nHv + nhv := by omega
  have hsent : y₂.mem (F + 1 + nHv + (nhv - 1 - k)) = 2 ^ w - 1 := by
    rw [m₂ _ (by omega)]; exact (hcells _ hj₀).2 (by omega)
  have hnode1 : y₂.mem (N + 1) = y.mem (N + 1) := m₂ _ (by omega)
  have fN1 : Fits w (N + 1) := hfit.of_le (by omega)
  have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have fu₁ : Fits w (nhv - 1 - k + nHv) := hfit.of_le (by omega)
  have fu₂ : Fits w (nhv - 1 - k + nHv + F) := hfit.of_le (by omega)
  have fu₃ : Fits w (nhv - 1 - k + nHv + F + 1) := hfit.of_le (by omega)
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have hpos : nhv - 1 - k + nHv + F + 1 = F + 1 + nHv + (nhv - 1 - k) := by omega
  wram_exec [hF₂, hres₂', y₂nh, y₂one, y₂kk, y₂nH, y₂arr, y₂node, hnode1, hpos]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, ?_, fun j hj => ⟨fun hj₁ => ?_, fun hj₂ => ?_⟩⟩, by wram_simp⟩
  · wram_simp
    rw [k₂ q hq h₃, g_in q hq h₁ h₂ h₃ h₄ h₅ h₆]
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    exact ChainAt.mono_mem htail fun c hc => by
      rw [Function.update_of_ne (by omega), m₂ c (by omega)]
  · wram_simp
    rcases Nat.lt_or_ge j (nhv - 1 - k) with hjlt | hjge
    · omega
    · rcases Nat.lt_or_ge (nhv - 1 - k) j with hjgt | hjeq
      · have hne : F + 1 + nHv + j ≠ F + 1 + nHv + (nhv - 1 - k) := by omega
        simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
        rw [m₂ _ (by omega)]
        have hold := (hcells j hj).1 (by omega)
        refine IntMatTableAt.congr_sent hw fF₂ ((hold.mono_mem m₂).mono (by omega)) fun a ha => ?_
        rw [Function.update_of_ne (fun e => by subst e; omega)]
      · have hjeq' : j = nhv - 1 - k := by omega
        subst hjeq'
        simp only [Data.write_mem_self]
        rw [Units.val_mul]
        exact hfoot₂' _ fun c h₁ h₂ => by rw [Function.update_of_ne (by omega)]
  · wram_simp
    rw [m₂ _ (by omega)]
    exact (hcells j hj).2 (by omega)


/-- **All products.** -/
private theorem prodLoop_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 160)) {d : ℕ}
    {v : GL (Fin d) ℤ} {Ps : List (GL (Fin d) ℤ)} {F nHv L : ℕ} (hkk : x.regs kk = 0)
    (hbeta : x.regs beta = radix w) (hone : x.regs one = 1) (hnh : x.regs nh = Ps.length)
    (hnH : x.regs nH = nHv) (harr : x.regs arr = F)
    (hvi : IntMatTableAt w x.mem (x.regs vi) v⁻¹.1 F)
    (hLv : ∀ r c, digitLen w (v⁻¹.1 r c).natAbs ≤ L)
    (hLP : ∀ p ∈ Ps, ∀ r c, digitLen w (p.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + 1 + nHv + Ps.length + Ps.length * MatMulW.alloc d L L))
    (hI : ProdInv w x v Ps F nHv (F + 1 + nHv + Ps.length) (MatMulW.alloc d L L) 0 x) :
    ∃ y, ExecWithin w (prodLoop MC) x y (Ps.length * (MatMulW.time d L L + 22) + 2) ∧
      ProdInv w x v Ps F nHv (F + 1 + nHv + Ps.length) (MatMulW.alloc d L L) Ps.length y := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := nh)
    (N := Ps.length) (T := MatMulW.time d L L + 20) (body := prodBody MC) (x := x)
    (ProdInv w x v Ps F nHv (F + 1 + nHv + Ps.length) (MatMulW.alloc d L L))
    (fun y hy => by
      rw [hy.1 nh (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), hnh])
    (fun y hy hlt => prod_step hw hbeta hone hnh hnH harr hvi hLv hLP hfit y hy hlt)
    (by omega) (by rw [hkk]; exact hI)
  rw [hkk, Nat.sub_zero] at hy
  exact ⟨y, hy, hyI⟩


/-! #### Pruning, images and the result -/

set_option maxHeartbeats 4000000 in
/-- **Pruning, the images and the result**: from the generator list `S` at `arr`, the record
`[1, →C.image v, →matPrune M [] S]` at the frontier after `MatPruneW` and `ImageW`. -/
theorem part3_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 160)) {n n' Fr : ℕ}
    {C : CosetF n n'} {v : GL (Fin C.d) ℤ} {S : List (GL (Fin C.d) ℤ)} {L β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hFr : x.regs frontier = Fr)
    (hone : x.regs one = 1) (hthree : x.regs three = 3)
    (hS : GLListAt w x.mem (x.regs arr) S Fr)
    (hv : IntMatTableAt w x.mem (x.mem (x.regs pv)) v.1 Fr) (hpv : x.regs pv < Fr)
    (hC : CosetAt w x.mem (x.regs pC) C Fr)
    (hL : ∀ h ∈ S, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hrb : ∀ k j, ratBits (C.rep k j) ≤ β) (hgb : ∀ k i, ratBits (v.1 k i : ℚ) ≤ β)
    (hfit : Fits w (Fr + MatPruneW.alloc MC S.length C.d + ImageW.alloc C.d n' β + 3)) :
    ∃ y, ExecWithin w (part3 MC) x y
        (MatPruneW.time MC S.length C.d L + ImageW.time C.d n' β + 30) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res) (some (C.image v, matPrune M [] S))
        (y.regs frontier) ∧
      Fr ≤ y.regs frontier ∧
      y.regs frontier ≤ Fr + MatPruneW.alloc MC S.length C.d + ImageW.alloc C.d n' β + 3 ∧
      (∀ c < Fr, y.mem c = x.mem c) ∧
      ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → r ≠ gs → r ≠ frontier → r ≠ vm → r ≠ img →
        r ≠ res → r ≠ t → y.regs r = x.regs r := by
  unfold part3
  wram_exec [hbeta, hhalf, hFr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → y₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ qPl := Fin.ne_of_val_ne (by show (r : ℕ) ≠ MC.r + 58; omega)
    have n₂ : r ≠ qBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ MC.r + 59; omega)
    have n₃ : r ≠ qHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ MC.r + 60; omega)
    have n₄ : r ≠ qFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ MC.r + 61; omega)
    subst hy₁; wram_simp
  wram_call (MatPruneW.exec MC hw (y₁.comap (qbank MC)) (d := C.d) (S := S) (f := Fr) (L := L)
      (by show y₁.regs qBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs qHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs qFr = Fr; subst hy₁; wram_simp [hFr])
      (by show GLListAt w y₁.mem (y₁.regs qPl) S Fr
          rw [em₁]; subst hy₁; wram_simp; exact hS)
      hL (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hgs₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs qFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs qRes = Fr := hres₂
  have hgs₂' : GLListAt w y₂.mem Fr (matPrune M [] S) F₂ := by rw [← hF₂]; exact hgs₂
  have hlo₂' : Fr + 1 + S.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ Fr + MatPruneW.alloc MC S.length C.d := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  have m₂ : ∀ c < Fr, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp), hhalf]
  have y₂pv : y₂.regs pv = x.regs pv := k₂ pv (by simp)
  have y₂pC : y₂.regs pC = x.regs pC := k₂ pC (by simp)
  have y₂mpv : y₂.mem (x.regs pv) = x.mem (x.regs pv) := m₂ _ hpv
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), hone]
  have y₂three : y₂.regs three = 3 := by rw [k₂ three (by simp), hthree]
  wram_exec [hres₂', hF₂, y₂pv, y₂mpv, y₂pC, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → r ≠ gs → r ≠ frontier → r ≠ vm →
      y₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ iPc := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 119; omega)
    have n₂ : r ≠ iPg := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 120; omega)
    have n₃ : r ≠ iBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 121; omega)
    have n₄ : r ≠ iHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 122; omega)
    have n₅ : r ≠ iFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 123; omega)
    subst hy₃; wram_simp
  have hCF₂ : CosetAt w y₂.mem (x.regs pC) C F₂ := (hC.mono_mem m₂).mono (by omega)
  have hvF₂ : IntMatTableAt w y₂.mem (x.mem (x.regs pv)) v.1 F₂ := (hv.mono_mem m₂).mono (by omega)
  wram_call (ImageW.exec hw (y₃.comap (ibank MC)) (C := C) (g := v) (f := F₂) (β := β)
      (by show y₃.regs iBeta = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs iHalf = w / 2; subst hy₃; wram_simp [y₂half])
      (by show y₃.regs iFr = F₂; subst hy₃; wram_simp [hF₂])
      (by show CosetAt w y₃.mem (y₃.regs iPc) C F₂
          rw [em₃, show y₃.regs iPc = x.regs pC by subst hy₃; wram_simp [y₂pC]]; exact hCF₂)
      (by show IntMatTableAt w y₃.mem (y₃.regs iPg) v.1 F₂
          rw [em₃, show y₃.regs iPg = x.mem (x.regs pv) by subst hy₃; wram_simp [y₂pv, y₂mpv]]
          exact hvF₂)
      hrb hgb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hV₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs iFr = v := ⟨_, rfl⟩
  obtain ⟨IM, hIM⟩ : ∃ v, y₄.regs iRes = v := ⟨_, rfl⟩
  have hres₄' : F₂ ≤ IM := by rw [← hIM]; exact hres₄
  have hV₄' : VecListAt w y₄.mem IM (C.image v) F₄ := by rw [← hIM, ← hF₄]; exact hV₄
  have hhi₄' : F₄ ≤ F₂ + ImageW.alloc C.d n' β := by rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ < F₄ := by have := hV₄'.1; omega
  have k₄ : ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → r ≠ gs → r ≠ frontier → r ≠ vm →
      y₄.regs r = x.regs r := fun r hr h₁ h₂ h₃ => by
    rw [hout₄ r (natBank_ne _ (by omega)), g₃ r hr h₁ h₂ h₃, k₂ r hr]
  have y₄gs : y₄.regs gs = Fr := by
    rw [hout₄ gs (natBank_ne _ (by simp))]; subst hy₃; wram_simp [hres₂']
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      hone]
  have y₄three : y₄.regs three = 3 := by
    rw [k₄ three (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hthree]
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have fF₄ : Fits w (F₄ + 3) := hfit.of_le (by omega)
  have fF₄1 : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have fF₄2 : Fits w (F₄ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hIM, hF₄, y₄gs, y₄one, y₄three]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [m₄ c (by omega), m₂ c hc], fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp
    refine Proj.vecListAt_mono (hV₄'.mono_mem fun c hc => ?_) (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · wram_simp
    refine (hgs₂'.mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), m₄ c hc]
  · wram_simp
    exact k₄ r hr h₁ h₂ h₃


/-! #### The union step -/

/-- The cost (instructions and cells) of the union step with at least one pair: `nHv` generators
of `J_X`, `nhv` pairs, digit bound `L`, image height `β`. -/
def someCost (MC : MembershipCode M) {n n' : ℕ} (C : CosetF n n') (L β nHv nhv : ℕ) : ℕ :=
  nHv * 10 + nhv * 4 + 30 + (nhv * (MatMulW.time C.d L L + 22) + 2) + 4 +
    (MatPruneW.time MC (nHv + nhv) C.d L + ImageW.time C.d n' β + 30) +
    (1 + nHv + nhv + nhv * MatMulW.alloc C.d L L + MatPruneW.alloc MC (nHv + nhv) C.d +
      ImageW.alloc C.d n' β + 3)

/-- The height of the images `C.image v`: the entries of `C.rep` and of `v`. -/
def imgB {n n' : ℕ} (C : CosetF n n') (v : GL (Fin C.d) ℤ) : ℕ :=
  max (famBits C.rep) (intMatBits v.1)

/-- **The cost of the union step** (instructions and cells), for the pairs `hits`. -/
def cost (MC : MembershipCode M) {n n' : ℕ} (C : CosetF n n') (Q : Matrix (Fin C.d) (Fin C.d) ℚ) :
    List (GL (Fin C.d) ℤ × List (GL (Fin C.d) ℤ)) → ℕ
  | [] => 20
  | (v, H) :: rest => someCost MC C (HitsW.isoD Q) (imgB C v) H.length (rest.length + 1) + 20

set_option maxHeartbeats 8000000 in
/-- **The union step with at least one pair** `(v, H) :: rest`. -/
theorem someOut_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 160)) {n n' f L : ℕ}
    {C : CosetF n n'} {v : GL (Fin C.d) ℤ} {H : List (GL (Fin C.d) ℤ)}
    {rest : List (GL (Fin C.d) ℤ × List (GL (Fin C.d) ℤ))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnh : x.regs nh = rest.length + 1) (hone : x.regs one = 1) (hthree : x.regs three = 3)
    (hvv : x.regs vv = 2 ^ w - 1)
    (hv : GLPairAt w x.mem (x.regs pv) v f) (hH : GLPairListAt w x.mem (x.regs pH) H f)
    (hchain : ChainAt w x.mem (x.regs pc) (((v, H) :: rest).reverse.map Prod.fst) f)
    (hC : CosetAt w x.mem (x.regs pC) C f)
    (hLv : ∀ r c, digitLen w (v⁻¹.1 r c).natAbs ≤ L)
    (hLP : ∀ p ∈ ((v, H) :: rest).map Prod.fst, ∀ r c, digitLen w (p.1 r c).natAbs ≤ L)
    (hLS : ∀ h ∈ H ++ ((v, H) :: rest).map (fun p => v⁻¹ * p.1), ∀ i j,
      digitLen w (h.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + someCost MC C L (imgB C v) H.length (rest.length + 1))) :
    ∃ y, ExecWithin w (someOut MC) x y (someCost MC C L (imgB C v) H.length (rest.length + 1)) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res)
        (some (C.image v, matPrune M [] (H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1)))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + someCost MC C L (imgB C v) H.length (rest.length + 1) ∧
      (∀ c < f, y.mem c = x.mem c) := by
  set nhv := rest.length + 1 with hnhv
  set Ps := ((v, H) :: rest).map Prod.fst with hPs
  have hPsl : Ps.length = nhv := by rw [hPs, List.length_map]; rfl
  have hsc : someCost MC C L (imgB C v) H.length nhv = H.length * 10 + nhv * 4 + 30 +
      (nhv * (MatMulW.time C.d L L + 22) + 2) + 4 +
      (MatPruneW.time MC (H.length + nhv) C.d L + ImageW.time C.d n' (imgB C v) + 30) +
      (1 + H.length + nhv + nhv * MatMulW.alloc C.d L L + MatPruneW.alloc MC (H.length + nhv) C.d +
        ImageW.alloc C.d n' (imgB C v) + 3) := rfl
  unfold someOut
  wram_exec
  wram_call (part1_exec (MC := MC) x (H := H) hf hnh hone hvv hH (hfit.of_le (by omega)))
    with x₁ ⟨x₁arr, x₁nH, x₁fr, m₁F, m₁copy, m₁sent, m₁low, k₁⟩
  -- the registers after `part1`
  have k₁' : ∀ r : Fin (MC.r + 160), MC.r + 128 ≤ r.val → r ≠ nH → r ≠ tot → r ≠ arr → r ≠ u →
      r ≠ frontier → r ≠ kk → r ≠ t → x₁.regs r = x.regs r := k₁
  have x₁pv : x₁.regs pv = x.regs pv := k₁' pv (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have x₁pc : x₁.regs pc = x.regs pc := k₁' pc (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have x₁one : x₁.regs one = 1 := by
    rw [k₁' one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]), hone]
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hPV] at hv x₁pv
  obtain ⟨hPV1, hvm, hvi⟩ := hv
  have x₁mPV1 : x₁.mem (PV + 1) = x.mem (PV + 1) := m₁low _ (by omega)
  have fPV1 : Fits w (PV + 1) := hfit.of_le (by omega)
  wram_exec [x₁pv, x₁one, x₁mPV1, x₁pc]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have x₂kk : x₂.regs kk = 0 := by subst hx₂; wram_simp
  have x₂vi : x₂.regs vi = x.mem (PV + 1) := by subst hx₂; wram_simp
  have x₂node : x₂.regs node = x.regs pc := by subst hx₂; wram_simp
  have k₂ : ∀ r : Fin (MC.r + 160), r ≠ vi → r ≠ node → r ≠ kk → x₂.regs r = x₁.regs r :=
    fun r h₁ h₂ h₃ => by subst hx₂; wram_simp
  have x₂beta : x₂.regs beta = radix w := by
    rw [k₂ beta (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      k₁' beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), hbeta]
  have x₂one : x₂.regs one = 1 := by
    rw [k₂ one (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), x₁one]
  have x₂nh : x₂.regs nh = Ps.length := by
    rw [k₂ nh (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      k₁' nh (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]), hnh, hPsl]
  have x₂nH : x₂.regs nH = H.length := by
    rw [k₂ nH (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), x₁nH]
  have x₂arr : x₂.regs arr = f := by
    rw [k₂ arr (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), x₁arr]
  have hvi₂ : IntMatTableAt w x₂.mem (x₂.regs vi) v⁻¹.1 f := by
    rw [em₂, x₂vi]; exact hvi.mono_mem fun c hc => m₁low c hc
  have hrev : ((v, H) :: rest).reverse.map Prod.fst = Ps.reverse := by
    rw [hPs, List.map_reverse]
  have hI₂ : ProdInv w x₂ v Ps f H.length (f + 1 + H.length + Ps.length)
      (MatMulW.alloc C.d L L) 0 x₂ := by
    refine ⟨fun q _ _ _ _ _ _ _ => rfl, ?_, ?_, fun c _ => rfl, ?_, fun j hj => ⟨fun h => ?_, fun _ => ?_⟩⟩
    · rw [k₂ frontier (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        x₁fr, hPsl]; omega
    · rw [k₂ frontier (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        x₁fr, hPsl]; omega
    · rw [x₂node, em₂, List.drop_zero, ← hrev]
      exact ChainAt.mono_mem hchain fun c hc => m₁low c hc
    · omega
    · rw [em₂, hPsl] at *
      exact m₁sent j (by omega)
  have hfitP : Fits w (f + 1 + H.length + Ps.length + Ps.length * MatMulW.alloc C.d L L) :=
    hfit.of_le (by rw [hsc, hPsl]; omega)
  wram_call (prodLoop_exec hw x₂ x₂kk x₂beta x₂one x₂nh x₂nH x₂arr hvi₂ hLv hLP hfitP hI₂)
    with x₃ hI₃
  obtain ⟨g₃, hlo₃, hhi₃, hmem₃, -, hcells₃⟩ := hI₃
  obtain ⟨Fr, hFr⟩ : ∃ v, x₃.regs frontier = v := ⟨_, rfl⟩
  rw [hFr] at hlo₃ hhi₃ hcells₃
  rw [hPsl] at hlo₃ hhi₃
  have g₃' : ∀ q : Fin (MC.r + 160), MC.r + 128 ≤ q.val → q ≠ node → q ≠ kk → q ≠ prd →
      q ≠ s → q ≠ u → q ≠ frontier → x₃.regs q = x₂.regs q := g₃
  have e₃ : ∀ q : Fin (MC.r + 160), MC.r + 128 ≤ q.val → q ≠ node → q ≠ kk → q ≠ prd →
      q ≠ s → q ≠ u → q ≠ frontier → q ≠ vi → q ≠ nH → q ≠ tot → q ≠ arr → q ≠ t →
      x₃.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => by
      rw [g₃' q hq h₁ h₂ h₃ h₄ h₅ h₆, k₂ q h₇ h₁ h₂, k₁' q hq h₈ h₉ h₁₀ h₅ h₆ h₂ h₁₁]
  have x₃beta : x₃.regs beta = radix w := by
    rw [e₃ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hbeta]
  have x₃half : x₃.regs half = w / 2 := by
    rw [e₃ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hhalf]
  have x₃one : x₃.regs one = 1 := by
    rw [e₃ one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hone]
  have x₃three : x₃.regs three = 3 := by
    rw [e₃ three (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hthree]
  have x₃pv : x₃.regs pv = PV := by
    rw [e₃ pv (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hPV]
  have x₃pC : x₃.regs pC = x.regs pC := e₃ pC (by simp) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])
  have x₃arr : x₃.regs arr = f := by
    rw [g₃' arr (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), x₂arr]
  have m₃ : ∀ c < f, x₃.mem c = x.mem c := fun c hc => by
    rw [hmem₃ c (by omega), em₂, m₁low c hc]
  have hSl : (H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1).length = H.length + nhv := by
    simp [nhv]
  obtain ⟨PH, hPH⟩ : ∃ p, x.regs pH = p := ⟨_, rfl⟩
  rw [hPH] at hH m₁copy
  have hS : GLListAt w x₃.mem f (H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1) Fr := by
    refine ⟨by rw [hSl]; omega, by rw [hmem₃ f (by omega), em₂, m₁F, hSl], fun k hk => ?_⟩
    by_cases hkH : k < H.length
    · rw [List.getElem_append_left hkH, hmem₃ _ (by omega), em₂, m₁copy k hkH]
      exact (((hH.2.2 k hkH).2.1).mono_mem m₃).mono (by omega)
    · have hj : k - H.length < nhv := by rw [hSl] at hk; omega
      have hcell := (hcells₃ (k - H.length) (by rw [hPsl]; exact hj)).1 (by omega)
      rw [List.getElem_append_right (by omega), List.getElem_map]
      rw [show f + 1 + k = f + 1 + H.length + (k - H.length) by omega]
      have hPj : Ps[k - H.length]'(by rw [hPsl]; exact hj) =
          (((v, H) :: rest)[k - H.length]'(by simp; omega)).1 :=
        List.getElem_map _
      rw [hPj] at hcell
      exact hcell
  have hvF : IntMatTableAt w x₃.mem (x₃.mem (x₃.regs pv)) v.1 Fr := by
    rw [x₃pv, m₃ PV (by omega)]; exact (hvm.mono_mem m₃).mono (by omega)
  have hCF : CosetAt w x₃.mem (x₃.regs pC) C Fr := by
    rw [x₃pC]; exact (hC.mono_mem m₃).mono (by omega)
  have hrb : ∀ k j, ratBits (C.rep k j) ≤ imgB C v := fun k j =>
    (ratBits_le_famBits C.rep k j).trans (le_max_left _ _)
  have hgb : ∀ k i, ratBits (v.1 k i : ℚ) ≤ imgB C v := fun k i =>
    (ratBits_le_intMatBits v.1 k i).trans (le_max_right _ _)
  have hfit₃ : Fits w (Fr + MatPruneW.alloc MC (H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1).length
      C.d + ImageW.alloc C.d n' (imgB C v) + 3) := hfit.of_le (by rw [hsc, hSl]; omega)
  wram_call (part3_exec (M := M) hw x₃ (S := H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1)
      (L := L) (β := imgB C v) x₃beta x₃half hFr x₃one x₃three (by rw [x₃arr]; exact hS) hvF
      (by rw [x₃pv]; omega) hCF hLS hrb hgb hfit₃)
    with x₄ ⟨hout₄, hlo₄, hhi₄, hmem₄, -⟩
  rw [hSl] at hhi₄
  refine ⟨by rw [hsc, hSl, hPsl]; omega, hout₄, by omega, by rw [hsc]; omega,
    fun c hc => by rw [hmem₄ c (by omega), m₃ c hc]⟩


set_option maxHeartbeats 4000000 in
/-- **The union step on the word RAM** (refines `assembleF M hits` and the output
`(C.image v, gens)` of `pointFilterF`). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the
number of pairs in `nh`, the first pair at `pv` (`GLPairAt`) and `pH` (`GLPairListAt`), the chain of
the products at `pc` (`ChainAt`, the last first) and a coset `C` at `pC` (`CosetAt`), below the
frontier `f`, with all products and generators in `aut Q` for a positive definite `Q`, and
`f + cost MC C Q hits` fitting a word, the program writes the record
`(assembleF M hits).map fun p => (C.image p.1, p.2)` (`OptRepGensAt`) and leaves its address in
`res`, within `cost MC C Q hits` instructions: for no pair `[0, _]`; otherwise the generator list
`H ++ [v⁻¹ (t h_t)]` (pointers of `H` copied, products by `MatMulW` stored into sentinel-filled
cells), `MatPruneW` (one membership call per element), `ImageW`, and `[1, →images, →gens]`. Memory
below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 160)) {n n' f : ℕ} {C : CosetF n n'}
    {Q : Matrix (Fin C.d) (Fin C.d) ℚ} {hits : List (GL (Fin C.d) ℤ × List (GL (Fin C.d) ℤ))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnh : x.regs nh = hits.length)
    (hfirst : ∀ v H rest, hits = (v, H) :: rest →
      GLPairAt w x.mem (x.regs pv) v f ∧ GLPairListAt w x.mem (x.regs pH) H f)
    (hchain : ChainAt w x.mem (x.regs pc) (hits.reverse.map Prod.fst) f)
    (hC : CosetAt w x.mem (x.regs pC) C f)
    (hQpd : Q.PosDef) (haut : ∀ p ∈ hits, p.1 ∈ aut Q ∧ ∀ g ∈ p.2, g ∈ aut Q)
    (hfit : Fits w (f + cost MC C Q hits)) :
    ∃ y, ExecWithin w (program MC) x y (cost MC C Q hits) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res)
        ((assembleF M hits).map fun p => (C.image p.1, p.2)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + cost MC C Q hits ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨hsh, fw1, fp, fp1, fp2, hV2, fV⟩ := sentinel_facts hw
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by cases hits <;> (simp only [cost]; omega))
  have hbQ' : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ matBits Q ∧ (Q i j).den ≤ 2 ^ matBits Q :=
    fun i j => num_den_le_of_ratBits_le (ratBits_le_matBits Q i j)
  have hL : ∀ g ∈ aut Q, ∀ r c, digitLen w (g.1 r c).natAbs ≤ HitsW.isoD Q := fun g hg r c =>
    VecTransporterW.digitLen_le_isoL hw hQpd hbQ' g hg r c
  unfold program
  rcases hits with _ | ⟨⟨v, H⟩, rest⟩
  · have hnh0 : x.regs nh = 0 := hnh
    wram_exec [hsh, hV2, hnh0]
    refine WP.name fun x₁ hx₁ => ?_
    wram_call (noneOut_exec (MC := MC) (w := w) x₁ (F := f)
        (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
        (hfit.of_le (by simp only [cost]; omega)))
      with y ⟨hres, hmemF, hfr, hmem, -⟩
    refine ⟨by simp only [cost]; omega, ⟨by omega, by rw [hres]; exact hmemF⟩,
      by omega, by rw [hfr]; simp only [cost]; omega,
      fun c hc => by rw [hmem c (by omega)]; subst hx₁; wram_simp⟩
  · have hcost : cost MC C Q ((v, H) :: rest) =
        someCost MC C (HitsW.isoD Q) (imgB C v) H.length (rest.length + 1) + 20 := rfl
    obtain ⟨hv, hH⟩ := hfirst v H rest rfl
    have hv₀ := haut (v, H) List.mem_cons_self
    have hLv : ∀ r c, digitLen w (v⁻¹.1 r c).natAbs ≤ HitsW.isoD Q :=
      hL _ (inv_mem hv₀.1)
    have hLP : ∀ p ∈ ((v, H) :: rest).map Prod.fst, ∀ r c,
        digitLen w (p.1 r c).natAbs ≤ HitsW.isoD Q := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hL _ (haut q hq).1
    have hLS : ∀ h ∈ H ++ ((v, H) :: rest).map (fun p => v⁻¹ * p.1), ∀ i j,
        digitLen w (h.1 i j).natAbs ≤ HitsW.isoD Q := fun h hh => by
      rcases List.mem_append.1 hh with hh | hh
      · exact hL _ (hv₀.2 h hh)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hh
        exact hL _ (mul_mem (inv_mem hv₀.1) (haut q hq).1)
    have hnh' : x.regs nh = rest.length + 1 := hnh
    have hne : rest.length + 1 ≠ 0 := Nat.succ_ne_zero _
    wram_exec [hsh, hV2, hnh', hne]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have r₁ : ∀ r : Fin (MC.r + 160), r ≠ one → r ≠ two → r ≠ three → r ≠ zero → r ≠ t →
        r ≠ vv → x₁.regs r = x.regs r := fun r h₁ h₂ h₃ h₄ h₅ h₆ => by subst hx₁; wram_simp
    wram_call (someOut_exec (M := M) hw x₁ (f := f) (L := HitsW.isoD Q) (C := C) (v := v) (H := H)
        (rest := rest)
        (by rw [r₁ beta (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hbeta])
        (by rw [r₁ half (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hhalf])
        (by rw [r₁ frontier (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]), hf])
        (by rw [r₁ nh (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hnh'])
        (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
        (by rw [em₁, r₁ pv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact hv)
        (by rw [em₁, r₁ pH (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact hH)
        (by rw [em₁, r₁ pc (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
            exact hchain)
        (by rw [em₁, r₁ pC (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact hC)
        hLv hLP hLS (hfit.of_le (by rw [hcost]; omega)))
      with y ⟨hout, hlo, hhi, hmem⟩
    refine ⟨by rw [hcost]; omega, hout, hlo, by rw [hcost]; omega,
      fun c hc => by rw [hmem c hc, em₁]⟩

end AsmW

end PointFilterW

end SingleExponentialLIP.WordRAM
