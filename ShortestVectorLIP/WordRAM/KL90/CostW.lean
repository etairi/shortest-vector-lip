import ShortestVectorLIP.WordRAM.KL90.LastDerivedW
import ShortestVectorLIP.WordRAM.KL90.PreimageW
import ShortestVectorLIP.Cost.PointFilterClosedTailPolyB
import ShortestVectorLIP.Cost.PolyB.LinAlg

/-!
# [KL90] toolkit on the word RAM (stage W1): closed forms of the costs

The programs of `WordRAM/KL90/*W.lean` refine the Level-F toolkit F1 of `Algorithm/KL90/*`; their
cost functions are explicit compositions of the library's cost functions. This file puts every
cost function in the growth class `PolyB` of `Cost/PolyB.lean` (`f a ≤ A (sz a + 1)^e` for
constants `A`, `e`), by the `fun_prop` automation and the `PolyB` lemmas of the library
(`Cost/PolyB/Step5Groups.lean`, `Cost/PointFilterClosedTailPolyB.lean`, `Cost/PolyB/LinAlg.lean`),
and states closed forms for the programs used by the radical chain. For a fixed membership code
`C`, every bound is polynomial in the degrees, the numbers of generators and the list lengths (the
permutation entries are single words, so no bit length enters). It proves no numbered statement of
[KL90] or of the paper.

## Main results

* compositional `PolyB` lemmas (`@[fun_prop]`) for every cost function of stage W1;
* closed forms `∃ A e, ∀ …, cost ≤ A (size + 1)^e` for `KernelGensW`, `NormalClosureW`,
  `DerivedW`, `DerivedIterW`, `LastDerivedW`, `SubBW`, `SLPMapW`, `SLPMapListW`, `PreimageGensW`
  (time and cells).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open ShortestVectorLIP.WordRAM
open Algorithm

variable {O : MembershipOracle}

section PolyBLemmas

variable {α : Type*} {sz : SizeFun α}

/-! ### `PairW` -/

/-- `BlockW.restrTime` is `PolyB`. -/
@[fun_prop]
theorem BlockW.restrTime_polyB {k : α → ℕ} (hk : PolyB sz k) :
    PolyB sz (fun a => BlockW.restrTime (k a)) := by
  unfold BlockW.restrTime; fun_prop

/-- `BlockW.pairTime` is `PolyB`. -/
@[fun_prop]
theorem BlockW.pairTime_polyB {n m : α → ℕ} (hn : PolyB sz n) (hm : PolyB sz m) :
    PolyB sz (fun a => BlockW.pairTime (n a) (m a)) := by
  unfold BlockW.pairTime; fun_prop

/-- `PairGensW.time` is `PolyB`. -/
@[fun_prop]
theorem PairGensW.time_polyB {n m L : α → ℕ} (hn : PolyB sz n) (hm : PolyB sz m)
    (hL : PolyB sz L) : PolyB sz (fun a => PairGensW.time (n a) (m a) (L a)) := by
  unfold PairGensW.time PairGensW.stepTime; fun_prop

/-- `PairGensW.alloc` is `PolyB`. -/
@[fun_prop]
theorem PairGensW.alloc_polyB {n m L : α → ℕ} (hn : PolyB sz n) (hm : PolyB sz m)
    (hL : PolyB sz L) : PolyB sz (fun a => PairGensW.alloc (n a) (m a) (L a)) := by
  unfold PairGensW.alloc; fun_prop

/-- `RestrListW.time` is `PolyB`. -/
@[fun_prop]
theorem RestrListW.time_polyB {k l : α → ℕ} (hk : PolyB sz k) (hl : PolyB sz l) :
    PolyB sz (fun a => RestrListW.time (k a) (l a)) := by
  unfold RestrListW.time RestrListW.stepTime; fun_prop

/-- `RestrListW.alloc` is `PolyB`. -/
@[fun_prop]
theorem RestrListW.alloc_polyB {k l : α → ℕ} (hk : PolyB sz k) (hl : PolyB sz l) :
    PolyB sz (fun a => RestrListW.alloc (k a) (l a)) := by
  unfold RestrListW.alloc; fun_prop

/-- `TableW.time` is `PolyB`. -/
@[fun_prop]
theorem TableW.time_polyB {n L : α → ℕ} (hn : PolyB sz n) (hL : PolyB sz L) :
    PolyB sz (fun a => TableW.time (n a) (L a)) := by
  unfold TableW.time TableW.stepTime; fun_prop

/-- `TableW.alloc` is `PolyB`. -/
@[fun_prop]
theorem TableW.alloc_polyB {n L : α → ℕ} (hn : PolyB sz n) (hL : PolyB sz L) :
    PolyB sz (fun a => TableW.alloc (n a) (L a)) := by
  unfold TableW.alloc; fun_prop

/-- `TrivBW.time` is `PolyB`. -/
@[fun_prop]
theorem TrivBW.time_polyB {N l : α → ℕ} (hN : PolyB sz N) (hl : PolyB sz l) :
    PolyB sz (fun a => TrivBW.time (N a) (l a)) := by
  unfold TrivBW.time; fun_prop

/-! ### `KernelsW` -/

/-- `HomStabW.time` is `PolyB`. -/
@[fun_prop]
theorem HomStabW.time_polyB (C : MembershipCode O) {n m s np : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) (hnp : PolyB sz np) :
    PolyB sz (fun a => HomStabW.time C (n a) (m a) (s a) (np a)) := by
  unfold HomStabW.time; fun_prop

/-- `HomStabW.alloc` is `PolyB`. -/
@[fun_prop]
theorem HomStabW.alloc_polyB (C : MembershipCode O) {n m s np : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) (hnp : PolyB sz np) :
    PolyB sz (fun a => HomStabW.alloc C (n a) (m a) (s a) (np a)) := by
  unfold HomStabW.alloc; fun_prop

/-- `KernelGensW.time` is `PolyB`. -/
@[fun_prop]
theorem KernelGensW.time_polyB (C : MembershipCode O) {n m s : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) :
    PolyB sz (fun a => KernelGensW.time C (n a) (m a) (s a)) := by
  unfold KernelGensW.time; fun_prop

/-- `KernelGensW.alloc` is `PolyB`. -/
@[fun_prop]
theorem KernelGensW.alloc_polyB (C : MembershipCode O) {n m s : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) :
    PolyB sz (fun a => KernelGensW.alloc C (n a) (m a) (s a)) := by
  unfold KernelGensW.alloc; fun_prop

/-! ### `NormalClosureW`, `DerivedW` -/

/-- `NclRoundW.time` is `PolyB`. -/
@[fun_prop]
theorem NclRoundW.time_polyB (C : MembershipCode O) {n a l : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) (hl : PolyB sz l) :
    PolyB sz (fun x => NclRoundW.time C (n x) (a x) (l x)) := by
  unfold NclRoundW.time; fun_prop

/-- `NclRoundW.alloc` is `PolyB`. -/
@[fun_prop]
theorem NclRoundW.alloc_polyB (C : MembershipCode O) {n a l : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) (hl : PolyB sz l) :
    PolyB sz (fun x => NclRoundW.alloc C (n x) (a x) (l x)) := by
  unfold NclRoundW.alloc; fun_prop

/-- `NormalClosureW.time` is `PolyB`. -/
@[fun_prop]
theorem NormalClosureW.time_polyB (C : MembershipCode O) {n a b : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) (hb : PolyB sz b) :
    PolyB sz (fun x => NormalClosureW.time C (n x) (a x) (b x)) := by
  unfold NormalClosureW.time NormalClosureW.iterTime; fun_prop

/-- `NormalClosureW.alloc` is `PolyB`. -/
@[fun_prop]
theorem NormalClosureW.alloc_polyB (C : MembershipCode O) {n a b : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) (hb : PolyB sz b) :
    PolyB sz (fun x => NormalClosureW.alloc C (n x) (a x) (b x)) := by
  unfold NormalClosureW.alloc NormalClosureW.iterAlloc; fun_prop

/-- `DerivedW.time` is `PolyB`. -/
@[fun_prop]
theorem DerivedW.time_polyB (C : MembershipCode O) {n a : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) : PolyB sz (fun x => DerivedW.time C (n x) (a x)) := by
  unfold DerivedW.time; fun_prop

/-- `DerivedW.alloc` is `PolyB`. -/
@[fun_prop]
theorem DerivedW.alloc_polyB (C : MembershipCode O) {n a : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) : PolyB sz (fun x => DerivedW.alloc C (n x) (a x)) := by
  unfold DerivedW.alloc; fun_prop

/-! ### `LastDerivedW` -/

/-- `SubBW.time` is `PolyB`. -/
@[fun_prop]
theorem SubBW.time_polyB (C : MembershipCode O) {N s l : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hl : PolyB sz l) :
    PolyB sz (fun x => SubBW.time C (N x) (s x) (l x)) := by
  unfold SubBW.time SubBW.bodyTime; fun_prop

/-- `DerivedIterW.time` is `PolyB`. -/
@[fun_prop]
theorem DerivedIterW.time_polyB (C : MembershipCode O) {n a k : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) (hk : PolyB sz k) :
    PolyB sz (fun x => DerivedIterW.time C (n x) (a x) (k x)) := by
  unfold DerivedIterW.time DerivedIterW.iterTime; fun_prop

/-- `DerivedIterW.alloc` is `PolyB`. -/
@[fun_prop]
theorem DerivedIterW.alloc_polyB (C : MembershipCode O) {n a k : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) (hk : PolyB sz k) :
    PolyB sz (fun x => DerivedIterW.alloc C (n x) (a x) (k x)) := by
  unfold DerivedIterW.alloc; fun_prop

/-- `LastDerivedW.time` is `PolyB`. -/
@[fun_prop]
theorem LastDerivedW.time_polyB (C : MembershipCode O) {n a : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) : PolyB sz (fun x => LastDerivedW.time C (n x) (a x)) := by
  unfold LastDerivedW.time LastDerivedW.iterTime; fun_prop

/-- `LastDerivedW.alloc` is `PolyB`. -/
@[fun_prop]
theorem LastDerivedW.alloc_polyB (C : MembershipCode O) {n a : α → ℕ} (hn : PolyB sz n)
    (ha : PolyB sz a) : PolyB sz (fun x => LastDerivedW.alloc C (n x) (a x)) := by
  unfold LastDerivedW.alloc LastDerivedW.iterAlloc; fun_prop

/-! ### `PreimageW` -/

/-- `SLPMapW.time` is `PolyB`. -/
@[fun_prop]
theorem SLPMapW.time_polyB (C : MembershipCode O) {n m s : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) :
    PolyB sz (fun x => SLPMapW.time C (n x) (m x) (s x)) := by
  unfold SLPMapW.time; fun_prop

/-- `SLPMapW.alloc` is `PolyB`. -/
@[fun_prop]
theorem SLPMapW.alloc_polyB (C : MembershipCode O) {n m s : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) :
    PolyB sz (fun x => SLPMapW.alloc C (n x) (m x) (s x)) := by
  unfold SLPMapW.alloc; fun_prop

/-- `SLPMapListW.time` is `PolyB`. -/
@[fun_prop]
theorem SLPMapListW.time_polyB (C : MembershipCode O) {a b s l : α → ℕ} (ha : PolyB sz a)
    (hb : PolyB sz b) (hs : PolyB sz s) (hl : PolyB sz l) :
    PolyB sz (fun x => SLPMapListW.time C (a x) (b x) (s x) (l x)) := by
  unfold SLPMapListW.time SLPMapListW.stepTime; fun_prop

/-- `SLPMapListW.alloc` is `PolyB`. -/
@[fun_prop]
theorem SLPMapListW.alloc_polyB (C : MembershipCode O) {a b s l : α → ℕ} (ha : PolyB sz a)
    (hb : PolyB sz b) (hs : PolyB sz s) (hl : PolyB sz l) :
    PolyB sz (fun x => SLPMapListW.alloc C (a x) (b x) (s x) (l x)) := by
  unfold SLPMapListW.alloc; fun_prop

/-- `PreimageGensW.time` is `PolyB`. -/
@[fun_prop]
theorem PreimageGensW.time_polyB (C : MembershipCode O) {n m s t u : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) (ht : PolyB sz t) (hu : PolyB sz u) :
    PolyB sz (fun x => PreimageGensW.time C (n x) (m x) (s x) (t x) (u x)) := by
  unfold PreimageGensW.time; fun_prop

/-- `PreimageGensW.alloc` is `PolyB`. -/
@[fun_prop]
theorem PreimageGensW.alloc_polyB (C : MembershipCode O) {n m s t u : α → ℕ} (hn : PolyB sz n)
    (hm : PolyB sz m) (hs : PolyB sz s) (ht : PolyB sz t) (hu : PolyB sz u) :
    PolyB sz (fun x => PreimageGensW.alloc C (n x) (m x) (s x) (t x) (u x)) := by
  unfold PreimageGensW.alloc; fun_prop

end PolyBLemmas

/-! ### Coordinates -/

/-- The first coordinate of a pair is bounded by the sum. -/
theorem kl90_pair_fst_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The second coordinate of a pair is bounded by the sum. -/
theorem kl90_pair_snd_polyB : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.2) :=
  PolyB.of_le_size fun _ => by omega

/-- The first coordinate of a triple is bounded by the sum. -/
theorem kl90_triple_fst_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The second coordinate of a triple is bounded by the sum. -/
theorem kl90_triple_snd_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.2.1) :=
  PolyB.of_le_size fun _ => by omega

/-- The third coordinate of a triple is bounded by the sum. -/
theorem kl90_triple_thd_polyB :
    PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) (fun p => p.2.2) :=
  PolyB.of_le_size fun _ => by omega

/-- The size of a quadruple. -/
abbrev quadSize (p : ℕ × ℕ × ℕ × ℕ) : ℕ := p.1 + p.2.1 + p.2.2.1 + p.2.2.2

/-- The size of a quintuple. -/
abbrev quintSize (p : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2

/-! ### Closed forms -/

/-- **Closed form of the time of `KernelGensW`.** -/
theorem kernelGens_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n m s, KernelGensW.time C n m s ≤ A * (n + m + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => KernelGensW.time C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n m s => h (n, m, s)⟩

/-- **Closed form of the cells of `KernelGensW`.** -/
theorem kernelGens_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n m s, KernelGensW.alloc C n m s ≤ A * (n + m + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => KernelGensW.alloc C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n m s => h (n, m, s)⟩

/-- **Closed form of the time of `NormalClosureW`.** -/
theorem normalClosure_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a b, NormalClosureW.time C n a b ≤ A * (n + a + b + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => NormalClosureW.time C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n a b => h (n, a, b)⟩

/-- **Closed form of the cells of `NormalClosureW`.** -/
theorem normalClosure_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a b, NormalClosureW.alloc C n a b ≤ A * (n + a + b + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => NormalClosureW.alloc C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n a b => h (n, a, b)⟩

/-- **Closed form of the time of `DerivedW`.** -/
theorem derived_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a, DerivedW.time C n a ≤ A * (n + a + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => DerivedW.time C p.1 p.2) := by
    have := kl90_pair_fst_polyB; have := kl90_pair_snd_polyB; fun_prop
  exact ⟨A, e, fun n a => h (n, a)⟩

/-- **Closed form of the cells of `DerivedW`.** -/
theorem derived_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a, DerivedW.alloc C n a ≤ A * (n + a + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => DerivedW.alloc C p.1 p.2) := by
    have := kl90_pair_fst_polyB; have := kl90_pair_snd_polyB; fun_prop
  exact ⟨A, e, fun n a => h (n, a)⟩

/-- **Closed form of the time of `DerivedIterW`.** -/
theorem derivedIter_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a k, DerivedIterW.time C n a k ≤ A * (n + a + k + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => DerivedIterW.time C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n a k => h (n, a, k)⟩

/-- **Closed form of the cells of `DerivedIterW`.** -/
theorem derivedIter_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a k, DerivedIterW.alloc C n a k ≤ A * (n + a + k + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => DerivedIterW.alloc C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n a k => h (n, a, k)⟩

/-- **Closed form of the time of `LastDerivedW`.** -/
theorem lastDerived_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a, LastDerivedW.time C n a ≤ A * (n + a + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => LastDerivedW.time C p.1 p.2) := by
    have := kl90_pair_fst_polyB; have := kl90_pair_snd_polyB; fun_prop
  exact ⟨A, e, fun n a => h (n, a)⟩

/-- **Closed form of the cells of `LastDerivedW`.** -/
theorem lastDerived_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n a, LastDerivedW.alloc C n a ≤ A * (n + a + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => LastDerivedW.alloc C p.1 p.2) := by
    have := kl90_pair_fst_polyB; have := kl90_pair_snd_polyB; fun_prop
  exact ⟨A, e, fun n a => h (n, a)⟩

/-- **Closed form of the time of `SubBW`.** -/
theorem subB_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s l, SubBW.time C N s l ≤ A * (N + s + l + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => SubBW.time C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun N s l => h (N, s, l)⟩

/-- **Closed form of the time of `SLPMapW`.** -/
theorem slpMap_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n m s, SLPMapW.time C n m s ≤ A * (n + m + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => SLPMapW.time C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n m s => h (n, m, s)⟩

/-- **Closed form of the cells of `SLPMapW`.** -/
theorem slpMap_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n m s, SLPMapW.alloc C n m s ≤ A * (n + m + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2)
      (fun p => SLPMapW.alloc C p.1 p.2.1 p.2.2) := by
    have := kl90_triple_fst_polyB; have := kl90_triple_snd_polyB; have := kl90_triple_thd_polyB
    fun_prop
  exact ⟨A, e, fun n m s => h (n, m, s)⟩

/-- **Closed form of the time of `SLPMapListW`.** -/
theorem slpMapList_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ a b s l, SLPMapListW.time C a b s l ≤ A * (a + b + s + l + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB quadSize
      (fun p => SLPMapListW.time C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have h1 : PolyB quadSize (fun p => p.1) := PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h2 : PolyB quadSize (fun p => p.2.1) := PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h3 : PolyB quadSize (fun p => p.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h4 : PolyB quadSize (fun p => p.2.2.2) :=
      PolyB.of_le_size fun _ => by unfold quadSize; omega
    fun_prop
  exact ⟨A, e, fun a b s l => h (a, b, s, l)⟩

/-- **Closed form of the cells of `SLPMapListW`.** -/
theorem slpMapList_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ a b s l, SLPMapListW.alloc C a b s l ≤ A * (a + b + s + l + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB quadSize
      (fun p => SLPMapListW.alloc C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have h1 : PolyB quadSize (fun p => p.1) := PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h2 : PolyB quadSize (fun p => p.2.1) := PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h3 : PolyB quadSize (fun p => p.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quadSize; omega
    have h4 : PolyB quadSize (fun p => p.2.2.2) :=
      PolyB.of_le_size fun _ => by unfold quadSize; omega
    fun_prop
  exact ⟨A, e, fun a b s l => h (a, b, s, l)⟩

/-- **Closed form of the time of `PreimageGensW`.** -/
theorem preimageGens_time_closed (C : MembershipCode O) :
    ∃ A e, ∀ n m s t u, PreimageGensW.time C n m s t u ≤ A * (n + m + s + t + u + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB quintSize
      (fun p => PreimageGensW.time C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    have h1 : PolyB quintSize (fun p => p.1) := PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h2 : PolyB quintSize (fun p => p.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h3 : PolyB quintSize (fun p => p.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h4 : PolyB quintSize (fun p => p.2.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h5 : PolyB quintSize (fun p => p.2.2.2.2) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    fun_prop
  exact ⟨A, e, fun n m s t u => h (n, m, s, t, u)⟩

/-- **Closed form of the cells of `PreimageGensW`.** -/
theorem preimageGens_alloc_closed (C : MembershipCode O) :
    ∃ A e, ∀ n m s t u,
      PreimageGensW.alloc C n m s t u ≤ A * (n + m + s + t + u + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB quintSize
      (fun p => PreimageGensW.alloc C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    have h1 : PolyB quintSize (fun p => p.1) := PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h2 : PolyB quintSize (fun p => p.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h3 : PolyB quintSize (fun p => p.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h4 : PolyB quintSize (fun p => p.2.2.2.1) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    have h5 : PolyB quintSize (fun p => p.2.2.2.2) :=
      PolyB.of_le_size fun _ => by unfold quintSize; omega
    fun_prop
  exact ⟨A, e, fun n m s t u => h (n, m, s, t, u)⟩

end ShortestVectorLIP.WordRAM.KL90W
