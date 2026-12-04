import ShortestVectorLIP.WordRAM.SW19.CoSetW
import ShortestVectorLIP.WordRAM.SW19.CoSetCostR2
import ShortestVectorLIP.WordRAM.SW19.CoDiag6
import ShortestVectorLIP.Algorithm.SW19.CLHyperCost

/-!
# [SW19, Lemma 15] on the word RAM: closed form of the first transition of CL_Set (M9, W5)

The bound `SetStartW.startCost C x` of the first transition of CL_Set
(`WordRAM/SW19/CoSetStart12C.lean`) charges every case of `setCoStart`. It is a composition of
library cost functions of the size parameters of the instance `x = (L, A, C)` over `Fin N`: the
number of entries, the generator counts, object sizes and key lengths of the entries, the branch
counts and the pairs of the transitive case. This file bounds it by `startCostOf C N M` for any `M`
bounding all those parameters (`StartParamsLE`), and puts `startCostOf` in closed form: polynomial
in `N + M` for a fixed membership code `C`. Quantities such as the number of branches (at most
`2^N`) enter through `M`. It proves no numbered statement of [SW19] or of the paper.

## Main results

* `CoSet.length_flatten_ordClasses`: an ordered partition partitions the list
  (`|(ordClasses key L).flatten| = |L|`), so `|smallSorted x| = |L|`.
* `CoSet.SetCostS.StartParamsLE O x M`: the parameters of `x` are at most `M`.
* **`CoSet.SetCostS.startCost_le`**: `startCost C x ≤ startCostOf C N M` under
  `StartParamsLE O x M`.
* **`CoSet.SetCostS.startCostOf_closed`**: `startCostOf C N M ≤ A (N + M + 1)^e`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Cslib.WordRAM Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Level F -/

/-- **The classes of an ordered partition partition the list**: they have `|l|` entries in all. -/
theorem length_flatten_ordClasses {α : Type*} (key : α → List ℕ) (l : List α) :
    (ordClasses key l).flatten.length = l.length := by
  rw [List.length_flatten, CLHyper.sum_length_ordClasses]

/-- The pairs of the case `|A| ≤ 1` are the entries of `L`, reordered. -/
theorem length_smallSorted (O : MembershipOracle) {N : ℕ} (xs : SetInst N) :
    (smallSorted (ser O) xs).length = xs.L.length :=
  length_flatten_ordClasses _ _

/-- There is one instance per class of canonical triples. -/
theorem length_tripleInsts_le (O : MembershipOracle) {N : ℕ} (xs : SetInst N) :
    (tripleInsts (ser O) xs).length ≤ xs.L.length := by
  rw [tripleInsts, List.length_map]
  exact length_ordClasses_le _ _

namespace SetCostS

variable {O : MembershipOracle}

/-! ### Helpers -/

theorem getD_mem {β : Type*} {l : List β} {k : ℕ} {d : β} (hk : k < l.length) :
    l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem gens_firstPair_le {N M : ℕ} {l : List (LCoset N × LCoset N)}
    (h : ∀ p ∈ l, p.2.2.length ≤ M) : (firstPair l).2.2.length ≤ M := by
  cases l with
  | nil => simp [firstPair]
  | cons p l => exact h p List.mem_cons_self

theorem gens_firstPair_bundles_le {N M : ℕ} {γ : Type*} [DecidableEq γ]
    {key : LCoset N × LCoset N → γ} {l : List (LCoset N × LCoset N)}
    (h : ∀ p ∈ l, p.2.2.length ≤ M) (k : ℕ) :
    (firstPair ((bundles key l).getD k [])).2.2.length ≤ M := by
  refine gens_firstPair_le fun p hp => h p ?_
  by_cases hk : k < (bundles key l).length
  · rw [List.getD_eq_getElem _ _ hk] at hp
    exact (SetCostR.sublist_of_mem_bundles (List.getElem_mem hk)).subset hp
  · rw [List.getD_eq_default _ _ (by omega)] at hp
    simp at hp

/-! ### The map loop with a uniform per-entry bound -/

theorem mapRev_time_le {T : ℕ → ℕ} {t n n' : ℕ} (hT : ∀ k < n, T k ≤ t) (hn : n ≤ n') :
    MapRevW.time T n ≤ MapRevW.time (fun _ => t) n' := by
  unfold MapRevW.time MapChainW.time ChainRevW.time
  dsimp only
  have h1 : ∑ k ∈ Finset.range n, (T k + 10 + 2) ≤ ∑ k ∈ Finset.range n, (t + 10 + 2) :=
    Finset.sum_le_sum fun k hk => by have := hT k (Finset.mem_range.1 hk); omega
  have h2 : ∑ k ∈ Finset.range n, (t + 10 + 2) ≤ ∑ k ∈ Finset.range n', (t + 10 + 2) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  have h3 : n * (6 + 2) ≤ n' * (6 + 2) := Nat.mul_le_mul_right _ hn
  omega

theorem mapRev_alloc_le {A : ℕ → ℕ} {a n n' : ℕ} (hA : ∀ k < n, A k ≤ a) (hn : n ≤ n') :
    MapRevW.alloc A n ≤ MapRevW.alloc (fun _ => a) n' := by
  unfold MapRevW.alloc MapChainW.alloc ChainRevW.alloc
  dsimp only
  have h1 : ∑ k ∈ Finset.range n, (A k + 2) ≤ ∑ k ∈ Finset.range n, (a + 2) :=
    Finset.sum_le_sum fun k hk => by have := hA k (Finset.mem_range.1 hk); omega
  have h2 : ∑ k ∈ Finset.range n, (a + 2) ≤ ∑ k ∈ Finset.range n', (a + 2) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  omega

theorem mapRev_time_const (t n : ℕ) :
    MapRevW.time (fun _ => t) n = n * (t + 12) + n * 8 + 28 := by
  unfold MapRevW.time MapChainW.time ChainRevW.time
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem mapRev_alloc_const (a n : ℕ) : MapRevW.alloc (fun _ => a) n = n * (a + 2) + n + 1 := by
  unfold MapRevW.alloc MapChainW.alloc ChainRevW.alloc
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! ### The parameters -/

/-- **The size parameters of a CL_Set instance** `x` over `Fin N` are at most `M`: the number of
entries, the object size of `A`, the key lengths of the three key families, the generator counts
and canonical-triple sizes of the entries, the branch counts of the transitive case, the number,
generator counts and restriction sizes of its pairs, and the restriction sizes of the case "all
`A_{i,1}` equal". -/
structure StartParamsLE (O : MembershipOracle) {N : ℕ} (xs : SetInst N) (M : ℕ) : Prop where
  len : xs.L.length ≤ M
  vset : Keys.objSize (vsetObj xs.A) ≤ M
  smallKey : keyMax (xs.L.map (smallKey (ser O) xs.A)) ≤ M
  tripleKey : keyMax (tripleKeys O xs) ≤ M
  gens : ∀ p ∈ xs.L, p.2.2.length ≤ M
  triple : ∀ p ∈ xs.L, Keys.objSize (tripleRelObj xs.A xs.C p) ≤ M
  ell : ∀ p ∈ xs.L, BranchesB.ell p.2 (transB half xs) ≤ M
  transLen : (transBr (branches O) (transB half xs) xs).length ≤ M
  transGens : ∀ e ∈ transBr (branches O) (transB half xs) xs, e.2.2.length ≤ M
  transRestr : ∀ e ∈ transBr (branches O) (transB half xs) xs,
    Keys.objSize (liftRestr O e.2 xs.C).obj ≤ M
  transKey : keyMax ((transBr (branches O) (transB half xs) xs).map
    (transKey (liftRestr O) (ser O) xs)) ≤ M
  eqRestr : ∀ p ∈ xs.L, Keys.objSize (liftRestr O p.2 (eqA1 minOrbit xs ∪ xs.C)).obj ≤ M
  eqKey : keyMax (xs.L.map (eqKey minOrbit (liftRestr O) (ser O) xs)) ≤ M

/-! ### The uniform bounds -/

section Uniform

variable (C : MembershipCode O)

/-- The bound of the case `|A| ≤ 1` with all parameters `M`. -/
def smallCostOf (N M : ℕ) : ℕ := SmallP.time C N M M M M M + SmallP.alloc C N M M M + 20

/-- The bound of the case "(D) fails" with all parameters `M`. -/
def tripleCostOf (M : ℕ) : ℕ := TripleP.time M M M + TripleP.alloc M M + 20

/-- The bound of the transitive case with all parameters `M`. -/
def transCostOf (N M : ℕ) : ℕ :=
  (HalfW.time N + MapRevW.time (fun _ => BranchesB.time C N M M) M + FlatBrW.time M M +
      MapRevW.time (fun _ => RestrKeyB.time C N M M) M + BundlesW.time M M + RecsW.time M +
      TransStartW.time N + 80) +
    (HalfW.alloc N + MapRevW.alloc (fun _ => BranchesW.alloc C N M M) M + 1 + (2 * M + 1) +
      MapRevW.alloc (fun _ => RestrKeyB.alloc C N M M) M + 1 + BundlesW.alloc M +
      RecsW.alloc M + TransStartW.alloc N) + 20

/-- The bound of the case "some `A_{i,1}` differ" with all parameters `M`. -/
def neCostOf (N M : ℕ) : ℕ :=
  (BundlesW.time M N + RecsW.time M + MapRevW.time (fun _ => FirstOrbitB.time N M) M +
      CollStartW.time + 60) +
    (BundlesW.alloc M + RecsW.alloc M + MapRevW.alloc (fun _ => MinOrbitW.alloc N) M + 1 +
      CollStartW.alloc) + 20

/-- The bound of the case "all `A_{i,1}` equal" with all parameters `M`. -/
def eqAllCostOf (N M : ℕ) : ℕ :=
  (VSetUnionW.time N + VSetDiffW.time N + MapRevW.time (fun _ => RestrKeyB.time C N M M) M +
      BundlesW.time M M + 40) +
    (VSetUnionW.alloc N + VSetDiffW.alloc N + MapRevW.alloc (fun _ => RestrKeyB.alloc C N M M) M +
      1 + BundlesW.alloc M) +
    (SingleP.time + SingleP.alloc) +
    (RecsW.time M + MapRevW.time (fun _ => GammaB.time C N M) M + CollStartW.time + 60) +
    (RecsW.alloc M + MapRevW.alloc (fun _ => LiftRestrW.alloc C N M) M + 1 + CollStartW.alloc) +
    100

/-- The bound of the test "all `A_{i,1}` equal" with all parameters `M`. -/
def eqneCostOf (N M : ℕ) : ℕ :=
  KeysP.time (fun _ => OrbitB.time N M) M N + KeysP.alloc (fun _ => OrbitB.alloc N) M +
    eqAllCostOf C N M + neCostOf N M + 30

/-- The bound of the tests after "(D) fails" with all parameters `M`. -/
def intrCostOf (N M : ℕ) : ℕ :=
  MinOrbitW.time N M + MinOrbitW.alloc N + DiagEqW.time N + transCostOf C N M +
    eqneCostOf C N M + 30

/-- The bound of the case `|A| ≥ 2` with all parameters `M`. -/
def bigCostOf (N M : ℕ) : ℕ :=
  KeysP.time (fun _ => TripleKeyB.time C N M M) M M +
    KeysP.alloc (fun _ => TripleKeyB.alloc C N M M) M + intrCostOf C N M + tripleCostOf M + 30

/-- **The bound of the first transition of CL_Set** with all parameters `M`. -/
def startCostOf (N M : ℕ) : ℕ :=
  DiagScanW.time N + 40 + SetStartW.nilCost C N + smallCostOf C N M + bigCostOf C N M

end Uniform

/-! ### Monotonicity -/

section Mono

variable (C : MembershipCode O) {N M : ℕ} {xs : SetInst N}

theorem smallCost_le (h : StartParamsLE O xs M) :
    SetStartW.smallCost C xs ≤ smallCostOf C N M := by
  have hn := h.len
  have hc : (ordClasses (smallKey (ser O) xs.A) xs.L).length ≤ M :=
    (length_ordClasses_le _ _).trans hn
  have hT : (smallSorted (ser O) xs).length ≤ M := (length_smallSorted O xs).trans_le hn
  have hk : SmallKeyB.time C N (Keys.objSize (vsetObj xs.A)) ≤ SmallKeyB.time C N M := by
    unfold SmallKeyB.time; have := SerW.time_mono C N h.vset; omega
  have hka : SmallKeyB.alloc C N (Keys.objSize (vsetObj xs.A)) ≤ SmallKeyB.alloc C N M := by
    unfold SmallKeyB.alloc; have := SerW.alloc_mono C N h.vset; omega
  have a1 := mapRev_time_le (T := fun _ => SmallKeyB.time C N (Keys.objSize (vsetObj xs.A)))
    (fun _ _ => hk) hn
  have a2 := mapRev_alloc_le (A := fun _ => SmallKeyB.alloc C N (Keys.objSize (vsetObj xs.A)))
    (fun _ _ => hka) hn
  have a3 := OrdClassesW.time_mono hn h.smallKey
  have a4 := OrdClassesW.alloc_mono hn
  have a5 := FlatSmallW.time_mono hc hT
  unfold SetStartW.smallCost smallCostOf SmallP.time SmallP.alloc
  omega

theorem tripleCost_le (h : StartParamsLE O xs M) : SetStartW.tripleCost O xs ≤ tripleCostOf M := by
  have hn := h.len
  have hc := (length_tripleInsts_le O xs).trans hn
  have a1 := OrdClassesW.time_mono hn h.tripleKey
  have a2 := OrdClassesW.alloc_mono hn
  unfold SetStartW.tripleCost tripleCostOf TripleP.time TripleP.alloc RecsW.time RecsW.alloc
  omega

theorem transCost_le (h : StartParamsLE O xs M) :
    SetStartW.transCost C xs ≤ transCostOf C N M := by
  have hn := h.len
  have ht := h.transLen
  have hb : (transBundles (branches O) half (liftRestr O) (ser O) xs).length ≤ M :=
    (length_bundles_le _ _).trans ht
  have a1 := mapRev_time_le (T := TransP.tB C xs.L (transB half xs))
    (t := BranchesB.time C N M M) (fun k hk => by
      have hm := getD_mem (d := TransP.ent0 N) hk
      unfold TransP.tB BranchesB.time
      have := BranchesW.time_mono C (le_refl N) (h.gens _ hm) (h.ell _ hm)
      omega) hn
  have a2 := mapRev_alloc_le (A := TransP.aB C xs.L (transB half xs))
    (a := BranchesW.alloc C N M M) (fun k hk => by
      have hm := getD_mem (d := TransP.ent0 N) hk
      exact BranchesW.alloc_mono C (le_refl N) (h.gens _ hm) (h.ell _ hm)) hn
  have a3 := mapRev_time_le
    (T := EqCommonP.tR C (transBr (branches O) (transB half xs) xs) xs.C)
    (t := RestrKeyB.time C N M M) (fun k hk => by
      have hm := getD_mem (d := EqCommonP.entry0 N) hk
      unfold EqCommonP.tR RestrKeyB.time
      have := LiftRestrW.time_mono C (le_refl N) (h.transGens _ hm)
      have := SerW.time_mono C N (h.transRestr _ hm)
      omega) ht
  have a4 := mapRev_alloc_le
    (A := EqCommonP.aR C (transBr (branches O) (transB half xs) xs) xs.C)
    (a := RestrKeyB.alloc C N M M) (fun k hk => by
      have hm := getD_mem (d := EqCommonP.entry0 N) hk
      unfold EqCommonP.aR RestrKeyB.alloc
      have := LiftRestrW.alloc_mono C (le_refl N) (h.transGens _ hm)
      have := SerW.alloc_mono C N (h.transRestr _ hm)
      omega) ht
  have a5 := FlatBrW.time_mono hn ht
  have a6 := BundlesW.time_mono ht h.transKey
  have a7 := BundlesW.alloc_mono ht
  unfold SetStartW.transCost transCostOf TransP.time TransP.alloc RecsW.time RecsW.alloc
  omega

theorem neCost_le (h : StartParamsLE O xs M) : SetStartW.neCost xs ≤ neCostOf N M := by
  have hn := h.len
  have hb : (neBundles minOrbit xs).length ≤ M := (length_bundles_le _ _).trans hn
  have a1 := mapRev_time_le (T := NeP.tS (neBundles minOrbit xs)) (t := FirstOrbitB.time N M)
    (fun k _ => by
      have hg : (firstPair ((neBundles minOrbit xs).getD k [])).2.2.length ≤ M :=
        gens_firstPair_bundles_le h.gens k
      unfold NeP.tS FirstOrbitB.time
      have := MinOrbitW.time_mono (le_refl N) hg
      omega) hb
  have a2 := mapRev_alloc_le (A := fun _ => MinOrbitW.alloc N) (a := MinOrbitW.alloc N)
    (fun _ _ => le_rfl) hb
  have a3 := BundlesW.time_mono hn (le_refl N)
  have a4 := BundlesW.alloc_mono hn
  unfold SetStartW.neCost neCostOf NeP.time NeP.alloc RecsW.time RecsW.alloc
  omega

theorem eqAllCost_le (h : StartParamsLE O xs M) :
    SetStartW.eqAllCost C xs ≤ eqAllCostOf C N M := by
  have hn := h.len
  have hb : (eqBundles minOrbit (liftRestr O) (ser O) xs).length ≤ M :=
    (length_bundles_le _ _).trans hn
  have a1 := mapRev_time_le (T := EqCommonP.tR C xs.L (eqA1 minOrbit xs ∪ xs.C))
    (t := RestrKeyB.time C N M M) (fun k hk => by
      have hm := getD_mem (d := EqCommonP.entry0 N) hk
      unfold EqCommonP.tR RestrKeyB.time
      have := LiftRestrW.time_mono C (le_refl N) (h.gens _ hm)
      have := SerW.time_mono C N (h.eqRestr _ hm)
      omega) hn
  have a2 := mapRev_alloc_le (A := EqCommonP.aR C xs.L (eqA1 minOrbit xs ∪ xs.C))
    (a := RestrKeyB.alloc C N M M) (fun k hk => by
      have hm := getD_mem (d := EqCommonP.entry0 N) hk
      unfold EqCommonP.aR RestrKeyB.alloc
      have := LiftRestrW.alloc_mono C (le_refl N) (h.gens _ hm)
      have := SerW.alloc_mono C N (h.eqRestr _ hm)
      omega) hn
  have a3 := mapRev_time_le (T := EqMixP.tG C (eqBundles minOrbit (liftRestr O) (ser O) xs))
    (t := GammaB.time C N M) (fun k _ => by
      have hg : (firstPair ((eqBundles minOrbit (liftRestr O) (ser O) xs).getD k [])).2.2.length ≤
          M := gens_firstPair_bundles_le h.gens k
      unfold EqMixP.tG GammaB.time
      have := LiftRestrW.time_mono C (le_refl N) hg
      omega) hb
  have a4 := mapRev_alloc_le (A := EqMixP.aG C (eqBundles minOrbit (liftRestr O) (ser O) xs))
    (a := LiftRestrW.alloc C N M) (fun k _ => by
      have hg : (firstPair ((eqBundles minOrbit (liftRestr O) (ser O) xs).getD k [])).2.2.length ≤
          M := gens_firstPair_bundles_le h.gens k
      unfold EqMixP.aG
      exact LiftRestrW.alloc_mono C (le_refl N) hg) hb
  have a5 := BundlesW.time_mono hn h.eqKey
  have a6 := BundlesW.alloc_mono hn
  unfold SetStartW.eqAllCost eqAllCostOf EqCommonP.time EqCommonP.alloc EqMixP.time EqMixP.alloc
    RecsW.time RecsW.alloc
  omega

theorem eqneCost_le (h : StartParamsLE O xs M) :
    SetStartW.eqneCost C xs ≤ eqneCostOf C N M := by
  have hn := h.len
  have a1 := mapRev_time_le (T := SetStartW.orbT xs.L) (t := OrbitB.time N M) (fun k hk => by
      have hm := getD_mem (d := TransP.ent0 N) hk
      unfold SetStartW.orbT OrbitB.time
      have := MinOrbitW.time_mono (le_refl N) (h.gens _ hm)
      omega) hn
  have a2 := mapRev_alloc_le (A := fun _ => OrbitB.alloc N) (a := OrbitB.alloc N)
    (fun _ _ => le_rfl) hn
  have a3 := SortDedupW.time_mono hn (le_refl N)
  have a4 := SerW.sortDedup_alloc_mono hn
  have a5 := eqAllCost_le C h
  have a6 := neCost_le h
  unfold SetStartW.eqneCost eqneCostOf KeysP.time KeysP.alloc
  omega

theorem intrCost_le (h : StartParamsLE O xs M) :
    SetStartW.intrCost C xs ≤ intrCostOf C N M := by
  have a1 : MinOrbitW.time N (setHd xs).2.2.length ≤ MinOrbitW.time N M :=
    MinOrbitW.time_mono (le_refl N) (gens_firstPair_le h.gens)
  have a2 := transCost_le C h
  have a3 := eqneCost_le C h
  unfold SetStartW.intrCost intrCostOf
  omega

theorem bigCost_le (h : StartParamsLE O xs M) : SetStartW.bigCost C xs ≤ bigCostOf C N M := by
  have hn := h.len
  have a1 := mapRev_time_le (T := SetStartW.tripT C xs) (t := TripleKeyB.time C N M M)
    (fun k hk => by
      have hm := getD_mem (d := TransP.ent0 N) hk
      unfold SetStartW.tripT TripleKeyB.time
      have := HyperRelCosetW.time_mono (le_refl N) (h.gens _ hm)
      have := SerW.time_mono C N (h.triple _ hm)
      omega) hn
  have a2 := mapRev_alloc_le (A := SetStartW.tripA C xs) (a := TripleKeyB.alloc C N M M)
    (fun k hk => by
      have hm := getD_mem (d := TransP.ent0 N) hk
      unfold SetStartW.tripA TripleKeyB.alloc
      have := HyperRelCosetW.alloc_mono (le_refl N) (h.gens _ hm)
      have := SerW.alloc_mono C N (h.triple _ hm)
      omega) hn
  have a3 := SortDedupW.time_mono hn h.tripleKey
  have a4 := SerW.sortDedup_alloc_mono hn
  have a5 := intrCost_le C h
  have a6 := tripleCost_le h
  unfold SetStartW.bigCost bigCostOf KeysP.time KeysP.alloc
  omega

/-- **The first transition of CL_Set is bounded by the uniform bound** of any bound `M` on the
parameters of the instance. -/
theorem startCost_le (h : StartParamsLE O xs M) :
    SetStartW.startCost C xs ≤ startCostOf C N M := by
  have a1 := smallCost_le C h
  have a2 := bigCost_le C h
  unfold SetStartW.startCost startCostOf
  omega

end Mono

/-! ### Closed form -/

section Closed

variable {α : Type*} {sz : SizeFun α}

/-- The map loop with a uniform per-entry bound is `PolyB`. -/
@[fun_prop]
theorem mapRev_time_polyB {t n : α → ℕ} (ht : PolyB sz t) (hn : PolyB sz n) :
    PolyB sz (fun a => MapRevW.time (fun _ => t a) (n a)) :=
  (by fun_prop : PolyB sz (fun a => n a * (t a + 12) + n a * 8 + 28)).mono fun a =>
    (mapRev_time_const (t a) (n a)).le

/-- The cells of the map loop with a uniform per-entry bound are `PolyB`. -/
@[fun_prop]
theorem mapRev_alloc_polyB {t n : α → ℕ} (ht : PolyB sz t) (hn : PolyB sz n) :
    PolyB sz (fun a => MapRevW.alloc (fun _ => t a) (n a)) :=
  (by fun_prop : PolyB sz (fun a => n a * (t a + 2) + n a + 1)).mono fun a =>
    (mapRev_alloc_const (t a) (n a)).le

/-- `BundlesW.time` is `PolyB`. -/
@[fun_prop]
theorem bundles_time_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun a => BundlesW.time (n a) (ℓ a)) := by
  unfold BundlesW.time RepW.time RepTestW.time; fun_prop

/-- `BundlesW.alloc` is `PolyB`. -/
@[fun_prop]
theorem bundles_alloc_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun a => BundlesW.alloc (n a)) := by
  unfold BundlesW.alloc RepW.alloc; fun_prop

/-- `SmallKeyB.time` is `PolyB`. -/
@[fun_prop]
theorem smallKey_time_polyB (C : MembershipCode O) {N n : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) : PolyB sz (fun a => SmallKeyB.time C (N a) (n a)) := by
  unfold SmallKeyB.time; fun_prop

/-- `SmallKeyB.alloc` is `PolyB`. -/
@[fun_prop]
theorem smallKey_alloc_polyB (C : MembershipCode O) {N n : α → ℕ} (hN : PolyB sz N)
    (hn : PolyB sz n) : PolyB sz (fun a => SmallKeyB.alloc C (N a) (n a)) := by
  unfold SmallKeyB.alloc; fun_prop

/-- `TripleKeyB.time` is `PolyB`. -/
@[fun_prop]
theorem tripleKey_time_polyB (C : MembershipCode O) {N s n : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hn : PolyB sz n) :
    PolyB sz (fun a => TripleKeyB.time C (N a) (s a) (n a)) := by
  unfold TripleKeyB.time; fun_prop

/-- `TripleKeyB.alloc` is `PolyB`. -/
@[fun_prop]
theorem tripleKey_alloc_polyB (C : MembershipCode O) {N s n : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hn : PolyB sz n) :
    PolyB sz (fun a => TripleKeyB.alloc C (N a) (s a) (n a)) := by
  unfold TripleKeyB.alloc; fun_prop

/-- `RestrKeyB.time` is `PolyB`. -/
@[fun_prop]
theorem restrKey_time_polyB (C : MembershipCode O) {N s n : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hn : PolyB sz n) :
    PolyB sz (fun a => RestrKeyB.time C (N a) (s a) (n a)) := by
  unfold RestrKeyB.time; fun_prop

/-- `RestrKeyB.alloc` is `PolyB`. -/
@[fun_prop]
theorem restrKey_alloc_polyB (C : MembershipCode O) {N s n : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hn : PolyB sz n) :
    PolyB sz (fun a => RestrKeyB.alloc C (N a) (s a) (n a)) := by
  unfold RestrKeyB.alloc; fun_prop

/-- **The uniform bound of the first transition is `PolyB`** (in the degree and the parameter
bound). -/
theorem startCostOf_polyB (C : MembershipCode O) {N M : α → ℕ} (hN : PolyB sz N)
    (hM : PolyB sz M) : PolyB sz (fun a => startCostOf C (N a) (M a)) := by
  unfold startCostOf smallCostOf bigCostOf intrCostOf eqneCostOf eqAllCostOf neCostOf transCostOf
    tripleCostOf SetStartW.nilCost NilP.time NilP.alloc SmallP.time SmallP.alloc TripleP.time
    TripleP.alloc KeysP.time KeysP.alloc SingleP.time SingleP.alloc CollStartW.time
    CollStartW.alloc IterStepW.time IterStepW.alloc RecsW.time RecsW.alloc FlatSmallW.time
    FlatBrW.time VSetUnionW.time VSetUnionW.alloc VSetDiffW.time VSetDiffW.alloc
    TransStartW.time TransStartW.alloc OrbitB.time OrbitB.alloc BranchesB.time FirstOrbitB.time
    GammaB.time
  fun_prop

/-- The size of two parameters. -/
abbrev sz2 : SizeFun (ℕ × ℕ) := fun p => p.1 + p.2

theorem sz2_p1 : PolyB sz2 (fun p => p.1) := PolyB.of_le_size fun _ => by dsimp only [sz2]; omega
theorem sz2_p2 : PolyB sz2 (fun p => p.2) := PolyB.of_le_size fun _ => by dsimp only [sz2]; omega

/-- **Closed form of the first transition of CL_Set**: polynomial in the degree `N` and the bound
`M` on the parameters of the instance (for a fixed membership code `C`). -/
theorem startCostOf_closed (C : MembershipCode O) :
    ∃ A e, ∀ N M, startCostOf C N M ≤ A * (N + M + 1) ^ e := by
  obtain ⟨A, e, h⟩ := startCostOf_polyB (sz := sz2) C sz2_p1 sz2_p2
  exact ⟨A, e, fun N M => h (N, M)⟩

/-- **Closed form of the first transition of CL_Set** on an instance whose parameters are at most
`M`. -/
theorem startCost_closed (C : MembershipCode O) :
    ∃ A e, ∀ (N M : ℕ) (xs : SetInst N), StartParamsLE O xs M →
      SetStartW.startCost C xs ≤ A * (N + M + 1) ^ e := by
  obtain ⟨A, e, h⟩ := startCostOf_closed C
  exact ⟨A, e, fun N M xs hp => (startCost_le C hp).trans (h N M)⟩

end Closed

end SetCostS

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
