import SingleExponentialLIP.Cost.AsmPhaseTimesBits

/-!
# The phases of Lemma 18's assembly: the pending maps and the table lookups

The phase routines of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) read the pieces and pair
cosets of a first-order instance `AsmTab` through its pending maps (`asmKeys`): a label is first
mapped by every pending translation and label map, then looked up in the tables (`GetPW`,
`GetPpW`, `GetCW` of `WordRAM/Machine/AsmPhaseGet*`). This file bounds these element routines at
the uniform bounds of a bounded instance (`AsmTabB`), and bounds the comparisons of vector lists
(`EqSndElem`, `KeySliceW`, `NotMemElem`). No numbered statement of the paper is proved here.

## The heights along the pending maps

A translation adds heights (`ht (a + z) ≤ ht a + ht z + 1`), a label map multiplies them by a
polynomial in the rank (`AsmBounds.asmActHt`). Along `K` pending maps the label heights are at most
`keysHt W u K`, the `K`-fold iterate of the one-step bound `keyHt W` from `u` (`ht_keysUpTo_le`,
`ht_asmKeys_le`), so `keysHt W u K + 1 ≤ (keyHt W 1 + 1)^K (u + 1)` (`keysHt_add_one_le`). For
the uniform bounds of the final theorem `K = 2 ⌊log₂ n²⌋ + 2` (the pending maps are cleared at every
second call; one label map and one translation per level of the recursion, Lemma 18's depth bound
`succ_le_asmDepth`), so the factor is `n^{O(log n)} ≤ 2^{O(n)}` (`keyHt_pow_le_closed`): the same
growth as the level heights `asmLvlHt` of the paper's recursion.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `keyHt`, `keysHt`, `ht_eval_le`, **`ht_keysUpTo_le`**, **`ht_asmKeys_le`**,
  `keysHt_add_one_le`, **`keyHt_pow_le_closed`**.
* `keyBound`, `keysTimeBound`, **`keysSum_le`**, **`asmKeysTime_le`**.
* `pieceGetBound`, `pieceGetTime_le`; `pairGetBound`, `pairGetTime_le`; `tgtBound`, `tgtTime_le`;
  `pairTabBound`, `pairTime_le`.
* **`getPTime_le`**, **`getPpTime_le`**, **`getCTime_le`** (the three lookups of a bounded instance);
  heights and lengths of the looked-up pieces: `length_getP_le`, `ht_getP_le`, `length_getP'_le`,
  `ht_getP'_le`, `getC_bounded`.
* `eqSndBound`, `eqSndTime_le`, `keySliceBound`, **`keySliceTime_le`**, `notMemTime_le`.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm PointFilterW.Heights WordRAM.AsmBounds

variable {n n' : ℕ}

/-! ### Heights along the pending maps -/

section KeyHeights

/-- **The one-step height bound of a pending map** at the uniform height `u` (bounding the data of
the map and the label): `u + u + 1` for a translation, `asmActHt W u u` for a label map of rank at
most `W`. -/
def keyHt (W u : ℕ) : ℕ :=
  max (u + u + 1) (AsmBounds.asmActHt W u u)

/-- `keyHt` is monotone. -/
@[gcongr] theorem keyHt_mono {W W' u u' : ℕ} (hW : W ≤ W') (hu : u ≤ u') :
    keyHt W u ≤ keyHt W' u' := by
  unfold keyHt; gcongr

/-- `u ≤ keyHt W u`. -/
theorem le_keyHt (W u : ℕ) : u ≤ keyHt W u :=
  (by omega : u ≤ u + u + 1).trans (le_max_left _ _)

/-- **The heights along `j` pending maps**: the `j`-fold iterate of `keyHt W` from `u`. -/
def keysHt (W u : ℕ) : ℕ → ℕ
  | 0 => u
  | j + 1 => keyHt W (keysHt W u j)

/-- The iterate from the next height. -/
theorem keysHt_succ' (W u : ℕ) : ∀ j : ℕ, keysHt W u (j + 1) = keysHt W (keyHt W u) j
  | 0 => rfl
  | j + 1 => by
    show keyHt W (keysHt W u (j + 1)) = keyHt W (keysHt W (keyHt W u) j)
    rw [keysHt_succ' W u j]

/-- `keysHt` is monotone in `W` and `u`. -/
@[gcongr] theorem keysHt_mono {W W' u u' : ℕ} (hW : W ≤ W') (hu : u ≤ u') :
    ∀ j : ℕ, keysHt W u j ≤ keysHt W' u' j
  | 0 => hu
  | j + 1 => keyHt_mono hW (keysHt_mono hW hu j)

/-- `keysHt` grows with the number of pending maps. -/
theorem keysHt_le_of_le (W u : ℕ) {j j' : ℕ} (hj : j ≤ j') : keysHt W u j ≤ keysHt W u j' := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_keyHt W _)

/-- `u ≤ keysHt W u j`. -/
theorem le_keysHt (W u j : ℕ) : u ≤ keysHt W u j :=
  keysHt_le_of_le W u (Nat.zero_le j)

/-- **One pending map**: a bounded pending map (`KeyB`) applied to a label of height at most `u`,
with `B.H ≤ u`, gives a label of height at most `keyHt B.W u`. -/
theorem ht_eval_le {B : AsmBd} {k : AsmKey n} (hk : KeyB B k) {z : Vec n} {u : ℕ}
    (hH : B.H ≤ u) (hz : ∀ i, ht (z i) ≤ u) (i : Fin n) : ht (k.eval z i) ≤ keyHt B.W u := by
  cases k with
  | shift a =>
    have h₁ := ht_vecAdd_le (fun i => (hk i).trans hH) hz i
    exact h₁.trans (le_max_left _ _)
  | act d basis g =>
    obtain ⟨hd, hb, hg⟩ := hk
    have h₁ := ht_actF_le hd (fun i k => (hb i k).trans hH) (fun i j => (hg i j).trans hH) hz i
    refine (h₁.trans ?_).trans (le_max_right _ _)
    exact AsmBounds.asmActHt_mono le_rfl (max_le le_rfl le_rfl) le_rfl

/-- **The labels along the pending maps**: for bounded pending maps (`∀ k ∈ ks, KeyB B k`) and a
label of height at most `u ≥ B.H`, the label after the first `i ≤ |ks|` maps has height at most
`keysHt B.W u i`. -/
theorem ht_keysUpTo_le {B : AsmBd} {ks : List (AsmKey n)} (hks : ∀ k ∈ ks, KeyB B k) {z : Vec n}
    {u : ℕ} (hH : B.H ≤ u) (hz : ∀ i, ht (z i) ≤ u) :
    ∀ (i : ℕ), i ≤ ks.length → ∀ l, ht (AsmPhaseW.keysUpTo ks z i l) ≤ keysHt B.W u i
  | 0, _, l => by
    rw [AsmPhaseW.keysUpTo_zero]
    exact hz l
  | i + 1, hi, l => by
    have hi' : i < ks.length := by omega
    rw [AsmPhaseW.keysUpTo_succ hi']
    have ih := ht_keysUpTo_le hks hH hz i hi'.le
    exact ht_eval_le (hks _ (List.getElem_mem hi')) (hH.trans (le_keysHt _ _ _)) ih l

/-- **The label after all pending maps**: height at most `keysHt B.W u K` for at most `K` maps. -/
theorem ht_asmKeys_le {B : AsmBd} {ks : List (AsmKey n)} (hks : ∀ k ∈ ks, KeyB B k) {K : ℕ}
    (hK : ks.length ≤ K) {z : Vec n} {u : ℕ} (hH : B.H ≤ u) (hz : ∀ i, ht (z i) ≤ u) (l : Fin n) :
    ht (asmKeys ks z l) ≤ keysHt B.W u K := by
  rw [← AsmPhaseW.keysUpTo_length]
  exact (ht_keysUpTo_le hks hH hz ks.length le_rfl l).trans (keysHt_le_of_le _ _ hK)

/-- `keyHt W` is monotone and subhomogeneous. -/
theorem asmSubHom_keyHt (W : ℕ) : SingleExponentialLIP.AsmBounds.AsmSubHom fun u => keyHt W u := by
  have hact : SingleExponentialLIP.AsmBounds.AsmSubHom fun u => AsmBounds.asmActHt W u u :=
    SingleExponentialLIP.AsmBounds.AsmSubHom.add
      (SingleExponentialLIP.AsmBounds.AsmSubHom.cmul W
        (SingleExponentialLIP.AsmBounds.AsmSubHom.add
          (SingleExponentialLIP.AsmBounds.AsmSubHom.add
            (SingleExponentialLIP.AsmBounds.asmSubHom_asmCoordHt W)
            (SingleExponentialLIP.AsmBounds.AsmSubHom.add
              (SingleExponentialLIP.AsmBounds.AsmSubHom.cmul W
                (SingleExponentialLIP.AsmBounds.AsmSubHom.add
                  (SingleExponentialLIP.AsmBounds.AsmSubHom.add
                    SingleExponentialLIP.AsmBounds.AsmSubHom.arg
                    SingleExponentialLIP.AsmBounds.AsmSubHom.arg)
                  (SingleExponentialLIP.AsmBounds.AsmSubHom.const 1)))
              (SingleExponentialLIP.AsmBounds.AsmSubHom.const 2)))
          (SingleExponentialLIP.AsmBounds.AsmSubHom.const 1)))
      (SingleExponentialLIP.AsmBounds.AsmSubHom.const 2)
  exact SingleExponentialLIP.AsmBounds.AsmSubHom.maxf
    (SingleExponentialLIP.AsmBounds.AsmSubHom.add
      (SingleExponentialLIP.AsmBounds.AsmSubHom.add SingleExponentialLIP.AsmBounds.AsmSubHom.arg
        SingleExponentialLIP.AsmBounds.AsmSubHom.arg)
      (SingleExponentialLIP.AsmBounds.AsmSubHom.const 1)) hact

/-- **The heights along the pending maps are linear in the start height**:
`keysHt W u j + 1 ≤ (keyHt W 1 + 1)^j (u + 1)`. -/
theorem keysHt_add_one_le (W u : ℕ) :
    ∀ j : ℕ, keysHt W u j + 1 ≤ (keyHt W 1 + 1) ^ j * (u + 1)
  | 0 => by
    show u + 1 ≤ (keyHt W 1 + 1) ^ 0 * (u + 1)
    rw [pow_zero, one_mul]
  | j + 1 => by
    have ih := keysHt_add_one_le W u j
    show keyHt W (keysHt W u j) + 1 ≤ (keyHt W 1 + 1) ^ (j + 1) * (u + 1)
    calc keyHt W (keysHt W u j) + 1 ≤ (keyHt W 1 + 1) * (keysHt W u j + 1) :=
          (asmSubHom_keyHt W).add_one_le _
      _ ≤ (keyHt W 1 + 1) * ((keyHt W 1 + 1) ^ j * (u + 1)) := Nat.mul_le_mul_left _ ih
      _ = (keyHt W 1 + 1) ^ (j + 1) * (u + 1) := by ring

/-- The one-step factor `keyHt N 1` is `ExpLogLogB` for an `ExpLogLogB` dimension `N`. -/
theorem keyHt_one_expLogLogB {α : Type*} {sz : SizeFun α} {N : α → ℕ}
    (hN : ExpLogLogB sz N) : ExpLogLogB sz (fun x => keyHt (N x) 1) := by
  unfold keyHt AsmBounds.asmActHt AsmBounds.asmCoordHt
  fun_prop

/-- The exponent `(⌊log₂ (keyHt N 1 + 1)⌋ + 1) (2 ⌊log₂ N²⌋ + 2)` of the height factor along the
pending maps is `LogLogB` (polylogarithmic) for an `ExpLogLogB` dimension `N`. -/
theorem keyHt_depth_logLogB {α : Type*} {sz : SizeFun α} {N : α → ℕ}
    (hN : ExpLogLogB sz N) :
    LogLogB sz (fun x => (Nat.log 2 (keyHt (N x) 1 + 1) + 1) * (2 * Nat.log 2 (N x * N x) + 2)) := by
  have := keyHt_one_expLogLogB hN
  fun_prop

/-- **The height factor along the pending maps of the final theorem is single-exponential**: with
`K = 2 ⌊log₂ n²⌋ + 2` pending maps (`asmBd`),
`(keyHt n 1 + 1)^{2 ⌊log₂ n²⌋ + 2} = 2^{O(log² n)} ≤ 2^{A (n + 1)}`. -/
theorem keyHt_pow_le_closed :
    ∃ A : ℕ, ∀ n : ℕ, (keyHt n 1 + 1) ^ (2 * AsmBounds.asmDepth n + 2) ≤ 2 ^ (A * (n + 1)) := by
  have hn : LogB (fun n : ℕ => 2 ^ n) (fun n => n) := LogB.of_two_pow_le fun _ => le_rfl
  obtain ⟨A, hA⟩ := (keyHt_depth_logLogB hn.expLogLogB).logB
  refine ⟨A, fun n => ?_⟩
  have h1 := hA n
  simp only [Nat.log_pow (show 1 < 2 by norm_num)] at h1
  calc (keyHt n 1 + 1) ^ (2 * AsmBounds.asmDepth n + 2) ≤
        2 ^ ((Nat.log 2 (keyHt n 1 + 1) + 1) * (2 * AsmBounds.asmDepth n + 2)) :=
        polyB_pow_le_two_pow _ _
    _ ≤ 2 ^ (A * (n + 1)) := Nat.pow_le_pow_right (by norm_num) h1

end KeyHeights

/-! ### The cost of the pending maps -/

section KeyCost

/-- **The uniform bound of one pending map** in dimension `n`, rank at most `W`, at the height
`u` (translation by `VecAddW`, label map by `ActListW` on one vector). -/
def keyBound (n W u : ℕ) : ℕ :=
  max (vecAddBound n u) (actListBound n W 1 u u)

/-- `keyBound` is monotone. -/
@[gcongr] theorem keyBound_mono {n n₂ W W' u u' : ℕ} (hn : n ≤ n₂) (hW : W ≤ W') (hu : u ≤ u') :
    keyBound n W u ≤ keyBound n₂ W' u' := by
  unfold keyBound; gcongr

/-- **One pending map at the uniform bound.** -/
theorem keyTime_le {B : AsmBd} {k : AsmKey n} (hk : KeyB B k) {z : Vec n} {u : ℕ} (hH : B.H ≤ u)
    (hz : ∀ i, ht (z i) ≤ u) : AsmPhaseW.keyTime k z ≤ keyBound n B.W u := by
  cases k with
  | shift a =>
    show AsmPhaseW.VecAddW.time a z ≤ _
    exact (vecAddTime_le (fun i => (hk i).trans hH) hz).trans (le_max_left _ _)
  | act d basis g =>
    obtain ⟨hd, hb, hg⟩ := hk
    show AsmPhaseW.ActListW.time basis g [z] ≤ _
    refine (actListTime_le hd (fun i k => (hb i k).trans hH) (fun i j => (hg i j).trans hH)
      (by simp) ?_).trans (le_max_right _ _)
    intro x hx l
    rw [List.mem_singleton.1 hx]
    exact hz l

/-- **The sum of the costs along the pending maps**:
`keysSum ks z ≤ |ks| · keyBound n B.W (keysHt B.W u |ks|)`. -/
theorem keysSum_le {B : AsmBd} : ∀ {ks : List (AsmKey n)}, (∀ k ∈ ks, KeyB B k) →
    ∀ {z : Vec n} {u : ℕ}, B.H ≤ u → (∀ i, ht (z i) ≤ u) →
      AsmPhaseW.keysSum ks z ≤ ks.length * keyBound n B.W (keysHt B.W u ks.length)
  | [], _, _, _, _, _ => by simp [AsmPhaseW.keysSum]
  | k :: ks, hks, z, u, hH, hz => by
    show AsmPhaseW.keyTime k z + AsmPhaseW.keysSum ks (k.eval z) ≤ _
    have hk := hks k List.mem_cons_self
    have h₁ := keyTime_le hk hH hz
    have h₂ := keysSum_le (fun k' hk' => hks k' (List.mem_cons_of_mem k hk'))
      (hH.trans (le_keyHt B.W u)) (ht_eval_le hk hH hz)
    rw [← keysHt_succ'] at h₂
    have h₃ : keyBound n B.W u ≤ keyBound n B.W (keysHt B.W u (ks.length + 1)) :=
      keyBound_mono le_rfl le_rfl (le_keysHt _ _ _)
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- **The uniform bound of the pending maps** (`AsmKeysW`): at most `K` maps along heights at
most `X`. -/
def keysTimeBound (n W K X : ℕ) : ℕ :=
  K * (K * keyBound n W X + 62) + 20

/-- `keysTimeBound` is monotone. -/
@[gcongr] theorem keysTimeBound_mono {n n₂ W W' K K' X X' : ℕ} (hn : n ≤ n₂) (hW : W ≤ W')
    (hK : K ≤ K') (hX : X ≤ X') : keysTimeBound n W K X ≤ keysTimeBound n₂ W' K' X' := by
  unfold keysTimeBound; gcongr

/-- **The pending maps at the uniform bound**: at most `K` bounded maps applied to a label of
height at most `u ≥ B.H` cost at most `keysTimeBound n B.W K (keysHt B.W u K)`. -/
theorem asmKeysTime_le {B : AsmBd} {ks : List (AsmKey n)} (hks : ∀ k ∈ ks, KeyB B k) {K : ℕ}
    (hK : ks.length ≤ K) {z : Vec n} {u : ℕ} (hH : B.H ≤ u) (hz : ∀ i, ht (z i) ≤ u) :
    AsmPhaseW.AsmKeysW.time ks z ≤ keysTimeBound n B.W K (keysHt B.W u K) := by
  have h₁ := keysSum_le hks hH hz
  have h₂ : keyBound n B.W (keysHt B.W u ks.length) ≤ keyBound n B.W (keysHt B.W u K) :=
    keyBound_mono le_rfl le_rfl (keysHt_le_of_le _ _ hK)
  have h₃ : AsmPhaseW.keysSum ks z ≤ K * keyBound n B.W (keysHt B.W u K) :=
    h₁.trans (Nat.mul_le_mul hK h₂)
  unfold AsmPhaseW.AsmKeysW.time keysTimeBound
  have := Nat.mul_le_mul hK (Nat.add_le_add_right h₃ 62)
  omega

end KeyCost

/-! ### Table lookups -/

section Lookups

/-- **The uniform bound of a piece lookup** (`PieceGetW`): at most `N` entries, keys and query of
height at most `h`, in dimension `k`. -/
def pieceGetBound (k N h : ℕ) : ℕ :=
  N * (ShellW.VecEqW.time k (2 * h) + 30) + ShellW.VecEqW.alloc (2 * h) + 30

/-- `pieceGetBound` is monotone. -/
@[gcongr] theorem pieceGetBound_mono {k k' N N' h h' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hh : h ≤ h') : pieceGetBound k N h ≤ pieceGetBound k' N' h' := by
  unfold pieceGetBound; gcongr

/-- **A piece lookup at the uniform bound**, at every word size `w ≥ 2`. -/
theorem pieceGetTime_le {w : ℕ} (hw : 2 ≤ w) {k m : ℕ} {tb : List (Vec k × List (Vec m))}
    {y : Vec k} {N h : ℕ} (hN : tb.length ≤ N) (htb : ∀ e ∈ tb, ∀ i, ht (e.1 i) ≤ h)
    (hy : ∀ i, ht (y i) ≤ h) : AsmPhaseW.PieceGetW.time w tb y ≤ pieceGetBound k N h := by
  have hd : AsmPhaseW.PieceGetW.digits w tb y ≤ 2 * h := by
    unfold AsmPhaseW.PieceGetW.digits
    refine max_le (listDigits_le_of_ht hw fun v hv i => ?_) (vecDigits_le_of_ht hw hy)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    exact htb e he i
  unfold AsmPhaseW.PieceGetW.time pieceGetBound
  gcongr

/-- **The uniform bound of a pair lookup** (`PairGetW`): at most `N` rows, keys and query of
height at most `h`, in dimensions `k`, `l`. -/
def pairGetBound (k l N h : ℕ) : ℕ :=
  N * (ShellW.VecEqW.time k (2 * h) + ShellW.VecEqW.time l (2 * h) + 40 + 5) +
    ShellW.VecEqW.alloc (2 * h) + ShellW.VecEqW.alloc (2 * h) + 30

/-- `pairGetBound` is monotone. -/
@[gcongr] theorem pairGetBound_mono {k k' l l' N N' h h' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
    (hN : N ≤ N') (hh : h ≤ h') : pairGetBound k l N h ≤ pairGetBound k' l' N' h' := by
  unfold pairGetBound; gcongr

/-- **A pair lookup at the uniform bound**, at every word size `w ≥ 2`. -/
theorem pairGetTime_le {w : ℕ} (hw : 2 ≤ w) {k l : ℕ}
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {y : Vec k} {z : Vec l} {N h : ℕ}
    (hN : tb.length ≤ N) (htb₁ : ∀ e ∈ tb, ∀ i, ht (e.1.1 i) ≤ h)
    (htb₂ : ∀ e ∈ tb, ∀ i, ht (e.1.2 i) ≤ h) (hy : ∀ i, ht (y i) ≤ h) (hz : ∀ i, ht (z i) ≤ h) :
    AsmPhaseW.PairGetW.time w tb y z ≤ pairGetBound k l N h := by
  have hd₁ : AsmPhaseW.PairGetW.digits₁ w tb y ≤ 2 * h := by
    unfold AsmPhaseW.PairGetW.digits₁
    refine max_le (listDigits_le_of_ht hw fun v hv i => ?_) (vecDigits_le_of_ht hw hy)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    exact htb₁ e he i
  have hd₂ : AsmPhaseW.PairGetW.digits₂ w tb z ≤ 2 * h := by
    unfold AsmPhaseW.PairGetW.digits₂
    refine max_le (listDigits_le_of_ht hw fun v hv i => ?_) (vecDigits_le_of_ht hw hz)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    exact htb₂ e he i
  have hs : AsmPhaseW.PairGetW.stepTime w tb y z ≤
      ShellW.VecEqW.time k (2 * h) + ShellW.VecEqW.time l (2 * h) + 40 := by
    unfold AsmPhaseW.PairGetW.stepTime
    gcongr
  unfold AsmPhaseW.PairGetW.time pairGetBound
  have h₁ := ShellW.VecEqW.alloc_mono hd₁
  have h₂ := ShellW.VecEqW.alloc_mono hd₂
  have h₃ := Nat.mul_le_mul hN (Nat.add_le_add_right hs 5)
  omega

/-- **The uniform bound of a target-piece lookup** (`GetPpW.tgtTime`, either table kind): at most
`N` entries, rank at most `W`, all data and the query of height at most `X`. -/
def tgtBound (n n' W N X : ℕ) : ℕ :=
  linApplyBound n n' W X X + pieceGetBound n N X + pieceGetBound n' N (max X (linApplyHt W X))

/-- `tgtBound` is monotone. -/
@[gcongr] theorem tgtBound_mono {n n₂ n' n'₂ W W' N N' X X' : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hW : W ≤ W') (hN : N ≤ N') (hX : X ≤ X') :
    tgtBound n n' W N X ≤ tgtBound n₂ n'₂ W' N' X' := by
  unfold tgtBound; gcongr

/-- **A target-piece lookup at the uniform bound** (`TgtTabB`, query of height at most `X ≥ B.H`). -/
theorem tgtTime_le {w : ℕ} (hw : 2 ≤ w) {B : AsmBd} {tb : AsmTgtTab n n'} (htb : TgtTabB B tb)
    {z : Vec n} {X : ℕ} (hH : B.H ≤ X) (hz : ∀ i, ht (z i) ≤ X) :
    AsmPhaseW.GetPpW.tgtTime w tb z ≤ tgtBound n n' B.W B.A X := by
  cases tb with
  | src t =>
    show AsmPhaseW.PieceGetW.time w t z ≤ _
    obtain ⟨hl, he⟩ := htb
    have := pieceGetTime_le hw hl (fun e hmem i => ((he e hmem).1 i).trans hH) hz
    unfold tgtBound
    omega
  | tgt d s r t =>
    show AsmPhaseW.LinApplyW.time s r z +
      AsmPhaseW.PieceGetW.time w t ((linApplyF s r z).getD 0) ≤ _
    obtain ⟨hd, hs, hr, hl, he⟩ := htb
    have h₁ := linApplyTime_le hd (fun i k => (hs i k).trans hH) (fun i k => (hr i k).trans hH) hz
    have h₂ := pieceGetTime_le hw hl
      (fun e hmem i => (((he e hmem).1 i).trans hH).trans (le_max_left _ _))
      (fun i => (ht_linApplyF_getD_le hd (fun i k => (hs i k).trans hH)
        (fun i k => (hr i k).trans hH) hz i).trans (le_max_right _ _))
    unfold tgtBound
    omega

/-- **The uniform bound of a pair-coset lookup** (`GetCW.pairTime`, either table kind): at most
`N` rows, rank at most `W`, all data and the queries of height at most `X`. -/
def pairTabBound (n n' W N X : ℕ) : ℕ :=
  linApplyBound n n' W X X + pairGetBound n n N X + pairGetBound n n' N (max X (linApplyHt W X))

/-- `pairTabBound` is monotone. -/
@[gcongr] theorem pairTabBound_mono {n n₂ n' n'₂ W W' N N' X X' : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hW : W ≤ W') (hN : N ≤ N') (hX : X ≤ X') :
    pairTabBound n n' W N X ≤ pairTabBound n₂ n'₂ W' N' X' := by
  unfold pairTabBound; gcongr

/-- **A pair-coset lookup at the uniform bound** (`PairTabB`, queries of height at most
`X ≥ B.H`). -/
theorem pairTime_le {w : ℕ} (hw : 2 ≤ w) {B : AsmBd} {tb : AsmPairTab n n'} (htb : PairTabB B tb)
    {y z : Vec n} {X : ℕ} (hH : B.H ≤ X) (hy : ∀ i, ht (y i) ≤ X) (hz : ∀ i, ht (z i) ≤ X) :
    AsmPhaseW.GetCW.pairTime w tb y z ≤ pairTabBound n n' B.W (B.A * B.A) X := by
  cases tb with
  | src t =>
    show AsmPhaseW.PairGetW.time w t y z ≤ _
    obtain ⟨hl, he⟩ := htb
    have := pairGetTime_le hw hl (fun e hmem i => ((he e hmem).1 i).trans hH)
      (fun e hmem i => ((he e hmem).2.1 i).trans hH) hy hz
    unfold pairTabBound
    omega
  | tgt d s r t =>
    show AsmPhaseW.LinApplyW.time s r z +
      AsmPhaseW.PairGetW.time w t y ((linApplyF s r z).getD 0) ≤ _
    obtain ⟨hd, hs, hr, hl, he⟩ := htb
    have h₁ := linApplyTime_le hd (fun i k => (hs i k).trans hH) (fun i k => (hr i k).trans hH) hz
    have h₂ := pairGetTime_le hw hl
      (fun e hmem i => (((he e hmem).1 i).trans hH).trans (le_max_left _ _))
      (fun e hmem i => (((he e hmem).2.1 i).trans hH).trans (le_max_left _ _))
      (fun i => (hy i).trans (le_max_left _ _))
      (fun i => (ht_linApplyF_getD_le hd (fun i k => (hs i k).trans hH)
        (fun i k => (hr i k).trans hH) hz i).trans (le_max_right _ _))
    unfold pairTabBound
    omega

end Lookups

/-! ### The three lookups of a bounded instance -/

section Get

variable {B : AsmBd} {T : AsmTab n n'}

/-- **The source-piece lookup of a bounded instance** (`GetPW`) at a label of height at most
`u ≥ B.H`: at most `keysTimeBound n B.W B.K X + pieceGetBound n B.A X + 40` with
`X = keysHt B.W u B.K`. -/
theorem getPTime_le {w : ℕ} (hw : 2 ≤ w) (hT : AsmTabB B T) {y : Vec n} {u : ℕ} (hH : B.H ≤ u)
    (hy : ∀ i, ht (y i) ≤ u) :
    AsmPhaseW.GetPW.time w T y ≤
      keysTimeBound n B.W B.K (keysHt B.W u B.K) + pieceGetBound n B.A (keysHt B.W u B.K) + 40 := by
  have h₁ := asmKeysTime_le hT.keysY.2 hT.keysY.1 hH hy
  have hX : B.H ≤ keysHt B.W u B.K := hH.trans (le_keysHt _ _ _)
  have h₂ := pieceGetTime_le hw hT.P.1 (fun e he i => ((hT.P.2 e he).1 i).trans hX)
    (ht_asmKeys_le hT.keysY.2 hT.keysY.1 hH hy)
  unfold AsmPhaseW.GetPW.time
  omega

/-- **The target-piece lookup of a bounded instance** (`GetPpW`) at a label of height at most
`u ≥ B.H`. -/
theorem getPpTime_le {w : ℕ} (hw : 2 ≤ w) (hT : AsmTabB B T) {z : Vec n} {u : ℕ} (hH : B.H ≤ u)
    (hz : ∀ i, ht (z i) ≤ u) :
    AsmPhaseW.GetPpW.time w T z ≤
      keysTimeBound n B.W B.K (keysHt B.W u B.K) + tgtBound n n' B.W B.A (keysHt B.W u B.K) +
        60 := by
  have h₁ := asmKeysTime_le hT.keysZ.2 hT.keysZ.1 hH hz
  have hX : B.H ≤ keysHt B.W u B.K := hH.trans (le_keysHt _ _ _)
  have h₂ := tgtTime_le hw hT.P' hX (ht_asmKeys_le hT.keysZ.2 hT.keysZ.1 hH hz)
  unfold AsmPhaseW.GetPpW.time
  omega

/-- **The pair-coset lookup of a bounded instance** (`GetCW`) at labels of height at most
`u ≥ B.H`. -/
theorem getCTime_le {w : ℕ} (hw : 2 ≤ w) (hT : AsmTabB B T) {yz : Vec n × Vec n} {u : ℕ}
    (hH : B.H ≤ u) (hy : ∀ i, ht (yz.1 i) ≤ u) (hz : ∀ i, ht (yz.2 i) ≤ u) :
    AsmPhaseW.GetCW.time w T yz ≤
      2 * keysTimeBound n B.W B.K (keysHt B.W u B.K) +
        pairTabBound n n' B.W (B.A * B.A) (keysHt B.W u B.K) + 80 := by
  have h₁ := asmKeysTime_le hT.keysY.2 hT.keysY.1 hH hy
  have h₂ := asmKeysTime_le hT.keysZ.2 hT.keysZ.1 hH hz
  have hX : B.H ≤ keysHt B.W u B.K := hH.trans (le_keysHt _ _ _)
  have h₃ := pairTime_le hw hT.C hX (ht_asmKeys_le hT.keysY.2 hT.keysY.1 hH hy)
    (ht_asmKeys_le hT.keysZ.2 hT.keysZ.1 hH hz)
  unfold AsmPhaseW.GetCW.time
  omega

/-- A value found by `List.lookup` is the value of an entry of the list. -/
private theorem exists_mem_of_lookup_eq_some {k m : ℕ} :
    ∀ {t : List (Vec k × List (Vec m))} {y : Vec k} {p : List (Vec m)}, t.lookup y = some p →
      ∃ e ∈ t, e.2 = p
  | [], _, _, h => by simp at h
  | (a, b) :: t, y, p, h => by
    rw [List.lookup_cons] at h
    cases hya : (y == a) with
    | true =>
      rw [hya] at h
      exact ⟨(a, b), List.mem_cons_self, Option.some.inj h⟩
    | false =>
      rw [hya] at h
      obtain ⟨e, he, rfl⟩ := exists_mem_of_lookup_eq_some h
      exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- A looked-up piece of a bounded table has at most `B.A` vectors. -/
theorem length_asmPieceGet_le {k m : ℕ} {t : List (Vec k × List (Vec m))} (htb : PieceTabB B t)
    (y : Vec k) : (asmPieceGet t y).length ≤ B.A := by
  unfold asmPieceGet
  rcases hl : t.lookup y with _ | p
  · simp
  · obtain ⟨e, hmem, rfl⟩ := exists_mem_of_lookup_eq_some hl
    exact (htb.2 _ hmem).2.1

/-- The vectors of a looked-up piece of a bounded table have height at most `B.H`. -/
theorem ht_asmPieceGet_le {k m : ℕ} {t : List (Vec k × List (Vec m))} (htb : PieceTabB B t)
    (y : Vec k) : ∀ x ∈ asmPieceGet t y, ∀ i, ht (x i) ≤ B.H := by
  intro x hx i
  unfold asmPieceGet at hx
  rcases hl : t.lookup y with _ | p
  · rw [hl] at hx
    simp at hx
  · rw [hl] at hx
    obtain ⟨e, hmem, rfl⟩ := exists_mem_of_lookup_eq_some hl
    exact (htb.2 _ hmem).2.2 x hx i

/-- A source piece of a bounded instance has at most `B.A` vectors. -/
theorem length_getP_le (hT : AsmTabB B T) (y : Vec n) : (T.getP y).length ≤ B.A :=
  length_asmPieceGet_le hT.P _

/-- The vectors of a source piece of a bounded instance have height at most `B.H`. -/
theorem ht_getP_le (hT : AsmTabB B T) (y : Vec n) : ∀ x ∈ T.getP y, ∀ i, ht (x i) ≤ B.H :=
  ht_asmPieceGet_le hT.P _

/-- A target piece of a bounded instance has at most `B.A` vectors. -/
theorem length_getP'_le (hT : AsmTabB B T) (z : Vec n) : (T.getP' z).length ≤ B.A := by
  unfold AsmTab.getP'
  have h := hT.P'
  generalize T.P' = tb at h
  cases tb with
  | src t => exact length_asmPieceGet_le h _
  | tgt d s r t => exact length_asmPieceGet_le h.2.2.2 _

/-- The vectors of a target piece of a bounded instance have height at most `B.H`. -/
theorem ht_getP'_le (hT : AsmTabB B T) (z : Vec n) : ∀ x ∈ T.getP' z, ∀ i, ht (x i) ≤ B.H := by
  unfold AsmTab.getP'
  have h := hT.P'
  generalize T.P' = tb at h
  cases tb with
  | src t => exact ht_asmPieceGet_le h _
  | tgt d s r t => exact ht_asmPieceGet_le h.2.2.2 _

end Get

/-! ### Comparisons of vector lists -/

section Compare

/-- **The uniform bound of one comparison** (`EqSndElem`): vectors of height at most `h` in
dimension `k`. -/
def eqSndBound (k h : ℕ) : ℕ :=
  ShellW.VecEqW.time k (2 * h) + ShellW.VecEqW.alloc (2 * h) + 20

/-- `eqSndBound` is monotone. -/
@[gcongr] theorem eqSndBound_mono {k k' h h' : ℕ} (hk : k ≤ k') (hh : h ≤ h') :
    eqSndBound k h ≤ eqSndBound k' h' := by
  unfold eqSndBound; gcongr

/-- **One comparison at the uniform bound**, at every word size `w ≥ 2`. -/
theorem eqSndTime_le {w : ℕ} (hw : 2 ≤ w) {k k' : ℕ} {v : Vec k} {p : Vec k' × Vec k} {h : ℕ}
    (hv : ∀ i, ht (v i) ≤ h) (hp : ∀ i, ht (p.2 i) ≤ h) :
    AsmPhaseW.EqSndElem.time w v p ≤ eqSndBound k h := by
  have hd : AsmPhaseW.EqSndElem.digits w v p ≤ 2 * h := by
    unfold AsmPhaseW.EqSndElem.digits
    exact max_le (vecDigits_le_of_ht hw hp) (vecDigits_le_of_ht hw hv)
  unfold AsmPhaseW.EqSndElem.time eqSndBound
  gcongr

/-- **The uniform bound of a key slice** (`KeySliceW`): at most `N` keys and values, vectors of
height at most `h` in dimension `k`. -/
def keySliceBound (k N h : ℕ) : ℕ :=
  AsmPhaseW.ZipW.time N + (N * (N * eqSndBound k h + 50) + 40) + 20

/-- `keySliceBound` is monotone. -/
@[gcongr] theorem keySliceBound_mono {k k' N N' h h' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hh : h ≤ h') : keySliceBound k N h ≤ keySliceBound k' N' h' := by
  unfold keySliceBound; gcongr

/-- **A key slice at the uniform bound**, at every word size `w ≥ 2`: at most `N` values `X`,
keys `K` of height at most `h`, query of height at most `h`. -/
theorem keySliceTime_le {w : ℕ} (hw : 2 ≤ w) {k k' : ℕ} {X : List (Vec k')} {K : List (Vec k)}
    {v : Vec k} {N h : ℕ} (hN : X.length ≤ N) (hK : ∀ x ∈ K, ∀ i, ht (x i) ≤ h)
    (hv : ∀ i, ht (v i) ≤ h) : AsmPhaseW.KeySliceW.time w X K v ≤ keySliceBound k N h := by
  have hz : (X.zip K).length ≤ N := by
    rw [List.length_zip]
    exact (min_le_left _ _).trans hN
  have h₁ := mapTime_le (AsmPhaseW.eqSndCode k k') w v hz (M := eqSndBound k h) fun p hp =>
    eqSndTime_le hw hv fun i => hK p.2 (List.of_mem_zip hp).2 i
  have h₂ := AsmPhaseW.ZipW.time_mono hN
  unfold AsmPhaseW.KeySliceW.time keySliceBound
  omega

/-- **A membership test at the uniform bound** (`NotMemElem`): at most `N` vectors of height at
most `h`, query of height at most `h`. -/
theorem notMemTime_le {w : ℕ} (hw : 2 ≤ w) {k : ℕ} {L : List (Vec k)} {a : Vec k} {N h : ℕ}
    (hN : L.length ≤ N) (hL : ∀ x ∈ L, ∀ i, ht (x i) ≤ h) (ha : ∀ i, ht (a i) ≤ h) :
    AsmPhaseW.NotMemElem.time w L a ≤ keySliceBound k N h + 20 := by
  have := keySliceTime_le hw hN hL ha
  unfold AsmPhaseW.NotMemElem.time
  omega

end Compare

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
