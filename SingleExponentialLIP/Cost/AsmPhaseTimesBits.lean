import SingleExponentialLIP.WordRAM.CostMono5
import SingleExponentialLIP.Cost.PolyB.AsmPhase
import SingleExponentialLIP.Cost.AsmClosed
import SingleExponentialLIP.Cost.PointFilterClosedOuter

/-!
# The phases of Lemma 18's assembly: bit lengths from heights, and the shared element routines

The phase routines of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2; `WordRAM/Machine/AsmPhase*`)
charge their element routines at the bit lengths and digit counts of the actual data
(`AsmPhaseW.vecDigits`, `listDigits`, `listBits`, `genDigits`, `famBits`, `intMatBits`), while the
bound predicates of the assembly (`AsmTabB`, `AsmFrameB`, `VecB`, …, `Cost/AsmBounds.lean`) bound
heights. This file converts: every bit length and, at every word size `w ≥ 2`, every digit count is
at most twice the height (`GramRealizeW.ratBits_le_two_mul_ht`,
`GramRealizeW.ratDigits_le_ratBits`). It then bounds the element routines shared by several phases
(the generic map `MapW`, the vector addition `VecAddW`, the label maps `ActListW`, the linear maps
`LinApplyW`) by explicit functions of the dimensions, list lengths and heights, and bounds the
heights of their outputs. No numbered statement of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* Bits from heights: `vecBits_le_of_ht`, `vecDigits_le_of_ht`, `listBits_le_of_ht`,
  `listDigits_le_of_ht`, `intMatBits_le_of_ht`, `genDigits_le_of_ht`, `vecHt_le_of_ht`,
  `listHt_le_of_ht`, `matHt_le_of_ht`; maxima over lists `foldr_max_le`.
* **`mapTime_le`**: `MapW.time C w e l ≤ N (N M + 50) + 40` for at most `N` entries of cost at most
  `M` each.
* **`vecAddTime_le`**, **`actListTime_le`**, **`linApplyTime_le`**: the element routines at the
  uniform bounds `vecAddBound`, `actListBound`, `linApplyBound` (monotone, `@[gcongr]`).
* Output heights: `ht_vecAdd_le`, `ht_actF_le` (`AsmBounds.asmActHt`), `ht_linApplyF_getD_le`
  (`linApplyHt`).
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm PointFilterW.Heights

/-! ### Bit lengths and digit counts from heights -/

section Bits

/-- A maximum over a list of values bounded by `b` is at most `b`. -/
theorem foldr_max_le {γ : Type*} {l : List γ} {f : γ → ℕ} {b : ℕ} (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- The bits of a vector from the heights of its entries. -/
theorem vecBits_le_of_ht {k : ℕ} {v : Vec k} {H : ℕ} (h : ∀ i, ht (v i) ≤ H) :
    vecBits v ≤ 2 * H :=
  PointFilterClosed.vecBits_le_of fun i =>
    (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (h i))

/-- The digits of a vector from the heights of its entries, at every word size `w ≥ 2`. -/
theorem vecDigits_le_of_ht {w : ℕ} (hw : 2 ≤ w) {k : ℕ} {v : Vec k} {H : ℕ}
    (h : ∀ i, ht (v i) ≤ H) : AsmPhaseW.vecDigits w v ≤ 2 * H :=
  Finset.sup_le fun i _ => (GramRealizeW.ratDigits_le_ratBits hw _).trans
    ((GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (h i)))

/-- The bits of a list of vectors from the heights of their entries. -/
theorem listBits_le_of_ht {k : ℕ} {L : List (Vec k)} {H : ℕ} (h : ∀ v ∈ L, ∀ i, ht (v i) ≤ H) :
    AsmPhaseW.listBits L ≤ 2 * H :=
  foldr_max_le fun v hv => vecBits_le_of_ht (h v hv)

/-- The digits of a list of vectors from the heights of their entries, at every `w ≥ 2`. -/
theorem listDigits_le_of_ht {w : ℕ} (hw : 2 ≤ w) {k : ℕ} {L : List (Vec k)} {H : ℕ}
    (h : ∀ v ∈ L, ∀ i, ht (v i) ≤ H) : AsmPhaseW.listDigits w L ≤ 2 * H :=
  foldr_max_le fun v hv => vecDigits_le_of_ht hw (h v hv)

/-- The bits of an integer matrix from the heights of its entries. -/
theorem intMatBits_le_of_ht {d : ℕ} {g : Matrix (Fin d) (Fin d) ℤ} {H : ℕ}
    (h : ∀ i j, ht (g i j : ℚ) ≤ H) : intMatBits g ≤ 2 * H :=
  PointFilterClosed.intMatBits_le_of fun i j =>
    (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (h i j))

/-- The digits of an integer matrix from the heights of its entries, at every `w ≥ 2`. -/
theorem genDigits_le_of_ht {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {g : GL (Fin d) ℤ} {H : ℕ}
    (h : ∀ i j, ht (g.1 i j : ℚ) ≤ H) : AsmPhaseW.genDigits w g ≤ 2 * H := by
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  have h₁ := digitLen_le_log hw ((g : Matrix (Fin d) (Fin d) ℤ) i j).natAbs
  have h₂ := GramRealizeW.ratBits_le_two_mul_ht (((g : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℚ)
  have h₃ : ratBits (((g : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℚ) =
      Nat.log 2 ((g : Matrix (Fin d) (Fin d) ℤ) i j).natAbs + 1 + (Nat.log 2 1 + 1) := by
    simp [ratBits]
  have h₄ := h i j
  simp only [Nat.log_one_right] at h₃
  have : ht (((g : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℚ) ≤ H := h₄
  omega

/-- The height of a vector (`AsmPhaseW.vecHt`, the largest height of an entry). -/
theorem vecHt_le_of_ht {k : ℕ} {v : Vec k} {H : ℕ} (h : ∀ i, ht (v i) ≤ H) :
    AsmPhaseW.vecHt v ≤ H :=
  Finset.sup_le fun i _ => h i

/-- The height of a list of vectors (`AsmPhaseW.listHt`). -/
theorem listHt_le_of_ht {k : ℕ} {L : List (Vec k)} {H : ℕ} (h : ∀ v ∈ L, ∀ i, ht (v i) ≤ H) :
    AsmPhaseW.listHt L ≤ H :=
  foldr_max_le fun v hv => vecHt_le_of_ht (h v hv)

/-- The height of a matrix (`AsmPhaseW.matHt`). -/
theorem matHt_le_of_ht {k : ℕ} {G : Matrix (Fin k) (Fin k) ℚ} {H : ℕ}
    (h : ∀ i j, ht (G i j) ≤ H) : AsmPhaseW.matHt G ≤ H :=
  Finset.sup_le fun i _ => vecHt_le_of_ht (h i)

end Bits

/-! ### The generic map -/

section Map

variable {D : AsmPhaseW.ElemData} {E α β : Type*} {RE : MemRep E} {RA : MemRep α}
  {RB : MemRep β} {F : E → α → Option β}

/-- **The generic map** (`MapW.time`): at most `N` entries, each of cost at most `M`, cost at most
`N (N M + 50) + 40`. -/
theorem mapTime_le (C : AsmPhaseW.ElemCode D RE RA RB F) (w : ℕ) (e : E) {l : List α} {N M : ℕ}
    (hN : l.length ≤ N) (hM : ∀ x ∈ l, C.time w e x ≤ M) :
    AsmPhaseW.MapW.time C w e l ≤ N * (N * M + 50) + 40 := by
  have hs : AsmPhaseW.MapW.sumTime C w e l ≤ N * M := by
    unfold AsmPhaseW.MapW.sumTime
    calc (l.map (C.time w e)).sum ≤ (l.map fun _ => M).sum :=
          List.sum_le_sum fun x hx => hM x hx
      _ = l.length * M := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ N * M := Nat.mul_le_mul_right _ hN
  unfold AsmPhaseW.MapW.time
  have := Nat.mul_le_mul hN (Nat.add_le_add_right hs 50)
  omega

end Map

/-! ### Vector addition -/

section VecAdd

/-- **The uniform bound of `VecAddW`** in dimension `k` for summands of height at most `h`. -/
def vecAddBound (k h : ℕ) : ℕ :=
  LinComb.time k 2 (2 * h + 2) (2 * h + 2) + LinComb.alloc k 2 (2 * h + 2) (2 * h + 2) + 60

/-- `vecAddBound` is monotone. -/
@[gcongr] theorem vecAddBound_mono {k k' h h' : ℕ} (hk : k ≤ k') (hh : h ≤ h') :
    vecAddBound k h ≤ vecAddBound k' h' := by
  unfold vecAddBound; gcongr

/-- **`VecAddW` at the uniform bound**, for summands of height at most `h`. -/
theorem vecAddTime_le {k : ℕ} {a z : Vec k} {h : ℕ} (ha : ∀ i, ht (a i) ≤ h)
    (hz : ∀ i, ht (z i) ≤ h) : AsmPhaseW.VecAddW.time a z ≤ vecAddBound k h := by
  have h₁ : AsmPhaseW.VecAddW.addB a z ≤ 2 * h + 2 := by
    unfold AsmPhaseW.VecAddW.addB
    have := vecBits_le_of_ht ha
    have := vecBits_le_of_ht hz
    omega
  unfold AsmPhaseW.VecAddW.time vecAddBound
  gcongr

/-- The height of a sum of two vectors. -/
theorem ht_vecAdd_le {k : ℕ} {a z : Vec k} {ha hz : ℕ} (h₁ : ∀ i, ht (a i) ≤ ha)
    (h₂ : ∀ i, ht (z i) ≤ hz) (i : Fin k) : ht ((a + z) i) ≤ ha + hz + 1 := by
  have := ht_add_le (a i) (z i)
  have := h₁ i
  have := h₂ i
  rw [Pi.add_apply]
  omega

end VecAdd

/-! ### Label maps -/

section ActList

/-- The bit parameter of the relabeling in `ActListW` at the uniform bounds: the images of the
basis and the coordinate systems. -/
def actListβ (n W H h : ℕ) : ℕ :=
  max (2 * (W * (H + H + 1) + 2)) (2 * relK n W (2 * (H + h)))

/-- **The uniform bound of `ActListW`** in dimension `n`, rank at most `W`, at most `N` vectors
of height at most `h`, basis and matrix of height at most `H`. -/
def actListBound (n W N H h : ℕ) : ℕ :=
  ImageW.time W n (2 * H) + ImageW.alloc W n (2 * H) +
    Step4CoW.BwdW.time n n W (2 * (H + h)) (actListβ n W H h) N +
    Step4CoW.BwdW.alloc n n W (2 * (H + h)) (actListβ n W H h) N + 60

/-- `actListβ` is monotone. -/
@[gcongr] theorem actListβ_mono {n n' W W' H H' h h' : ℕ} (hn : n ≤ n') (hW : W ≤ W')
    (hH : H ≤ H') (hh : h ≤ h') : actListβ n W H h ≤ actListβ n' W' H' h' := by
  unfold actListβ; gcongr

/-- `actListBound` is monotone. -/
@[gcongr] theorem actListBound_mono {n n' W W' N N' H H' h h' : ℕ} (hn : n ≤ n') (hW : W ≤ W')
    (hN : N ≤ N') (hH : H ≤ H') (hh : h ≤ h') :
    actListBound n W N H h ≤ actListBound n' W' N' H' h' := by
  unfold actListBound; gcongr

/-- The images of a basis of height at most `H` under a matrix of height at most `H`, in rank at
most `W`, have height at most `W (H + H + 1) + 2`. -/
theorem ht_image_le {n d : ℕ} {basis : Fin d → Vec n} {g : GL (Fin d) ℤ} {W H : ℕ} (hd : d ≤ W)
    (hb : ∀ i k, ht (basis i k) ≤ H) (hg : ∀ i j, ht (g.1 i j : ℚ) ≤ H) (i : Fin d) (l : Fin n) :
    ht (((⟨d, basis, basis, []⟩ : CosetF n n).image g) i l) ≤ W * (H + H + 1) + 2 := by
  have e : ((⟨d, basis, basis, []⟩ : CosetF n n).image g) i l =
      ∑ k, (g.1 k i : ℚ) * basis k l := by
    rw [CosetF.image, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]
  rw [e]
  have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun k => (g.1 k i : ℚ) * basis k l) (h := H + H) fun k _ => by
      have := ht_mul_le (g.1 k i : ℚ) (basis k l)
      have := hg k i
      have := hb k l
      omega
  rw [Finset.card_univ, Fintype.card_fin] at h₁
  have := Nat.mul_le_mul_right (H + H + 1) hd
  omega

/-- **`ActListW` at the uniform bound** (the label map of `g` in `basis` applied to the list `L`):
rank at most `W`, basis and matrix of height at most `H`, at most `N` vectors of height at most
`h`. -/
theorem actListTime_le {n d : ℕ} {basis : Fin d → Vec n} {g : GL (Fin d) ℤ} {L : List (Vec n)}
    {W N H h : ℕ} (hd : d ≤ W) (hb : ∀ i k, ht (basis i k) ≤ H)
    (hg : ∀ i j, ht (g.1 i j : ℚ) ≤ H) (hN : L.length ≤ N) (hL : ∀ x ∈ L, ∀ k, ht (x k) ≤ h) :
    AsmPhaseW.ActListW.time basis g L ≤ actListBound n W N H h := by
  have hfb : famBits basis ≤ 2 * H := PointFilterClosed.famBits_le_of_ht hb
  have hgb : intMatBits (g : Matrix (Fin d) (Fin d) ℤ) ≤ 2 * H := intMatBits_le_of_ht hg
  have hLb : AsmPhaseW.listBits L ≤ 2 * h := listBits_le_of_ht hL
  have himg : AsmPhaseW.ActListW.imgB basis g ≤ 2 * H := by
    unfold AsmPhaseW.ActListW.imgB
    exact max_le hfb hgb
  have hbwd : AsmPhaseW.ActListW.bwdB basis L ≤ 2 * (H + h) := by
    unfold AsmPhaseW.ActListW.bwdB
    omega
  have hβ : AsmPhaseW.ActListW.bwdβ basis g L ≤ actListβ n W H h := by
    unfold AsmPhaseW.ActListW.bwdβ actListβ
    refine max_le_max ?_ (Nat.mul_le_mul_left 2 (relK_mono le_rfl hd hbwd))
    exact PointFilterClosed.famBits_le_of_ht fun i l => ht_image_le hd hb hg i l
  unfold AsmPhaseW.ActListW.time actListBound
  gcongr

/-- **The height of a label map applied to a vector** (`actF`, through
`AsmBounds.ht_applyF_le`): basis and matrix of height at most `H`, vector of height at most `h`,
rank at most `W`. -/
theorem ht_actF_le {n d : ℕ} {basis : Fin d → Vec n} {g : GL (Fin d) ℤ} {z : Vec n} {W H h : ℕ}
    (hd : d ≤ W) (hb : ∀ i k, ht (basis i k) ≤ H) (hg : ∀ i j, ht (g.1 i j : ℚ) ≤ H)
    (hz : ∀ k, ht (z k) ≤ h) (k : Fin n) :
    ht (AsmPhaseW.actF basis g z k) ≤ AsmBounds.asmActHt W (max H h) H :=
  AsmBounds.ht_applyF_le (C := ⟨d, basis, basis, []⟩) hd
    (fun i k => (hb i k).trans (le_max_left _ _)) (fun i k => (hb i k).trans (le_max_left _ _))
    (fun k => (hz k).trans (le_max_right _ _)) hg k

end ActList

/-! ### Linear maps through coordinates -/

section LinApply

/-- **The uniform bound of `LinApplyW`** (the map `s i ↦ r i` applied to one vector), source
dimension `m`, target dimension `m'`, rank at most `W`, families of height at most `H`, vector of
height at most `h`. -/
def linApplyBound (m m' W H h : ℕ) : ℕ :=
  Step4CoW.BwdW.time m' m W (2 * (H + h)) (max (2 * H) (2 * relK m W (2 * (H + h)))) 1 +
    Step4CoW.BwdW.alloc m' m W (2 * (H + h)) (max (2 * H) (2 * relK m W (2 * (H + h)))) 1 + 40

/-- `linApplyBound` is monotone. -/
@[gcongr] theorem linApplyBound_mono {m m₂ m' m'₂ W W' H H' h h' : ℕ} (hm : m ≤ m₂)
    (hm' : m' ≤ m'₂) (hW : W ≤ W') (hH : H ≤ H') (hh : h ≤ h') :
    linApplyBound m m' W H h ≤ linApplyBound m₂ m'₂ W' H' h' := by
  unfold linApplyBound; gcongr

/-- **`LinApplyW` at the uniform bound.** -/
theorem linApplyTime_le {m m' d : ℕ} {s : Fin d → Vec m} {r : Fin d → Vec m'} {z : Vec m}
    {W H h : ℕ} (hd : d ≤ W) (hs : ∀ i k, ht (s i k) ≤ H) (hr : ∀ i k, ht (r i k) ≤ H)
    (hz : ∀ k, ht (z k) ≤ h) : AsmPhaseW.LinApplyW.time s r z ≤ linApplyBound m m' W H h := by
  have hsb : famBits s ≤ 2 * H := PointFilterClosed.famBits_le_of_ht hs
  have hrb : famBits r ≤ 2 * H := PointFilterClosed.famBits_le_of_ht hr
  have hzb : vecBits z ≤ 2 * h := vecBits_le_of_ht hz
  have hB : AsmPhaseW.LinApplyW.linB s z ≤ 2 * (H + h) := by
    unfold AsmPhaseW.LinApplyW.linB
    omega
  have hβ : AsmPhaseW.LinApplyW.linβ s r z ≤ max (2 * H) (2 * relK m W (2 * (H + h))) := by
    unfold AsmPhaseW.LinApplyW.linβ
    exact max_le_max hrb (Nat.mul_le_mul_left 2 (relK_mono le_rfl hd hB))
  unfold AsmPhaseW.LinApplyW.time linApplyBound
  gcongr

/-- The height bound of a linear map through coordinates: `W (asmCoordHt W h + h + 1) + 2`. -/
def linApplyHt (W h : ℕ) : ℕ :=
  W * (AsmBounds.asmCoordHt W h + h + 1) + 2

/-- `linApplyHt` is monotone. -/
@[gcongr] theorem linApplyHt_mono {W W' h h' : ℕ} (hW : W ≤ W') (hh : h ≤ h') :
    linApplyHt W h ≤ linApplyHt W' h' := by
  unfold linApplyHt AsmBounds.asmCoordHt; gcongr

/-- **The height of a linear map through coordinates** (`linApplyF s r z`, or `0`): families and
vector of height at most `h`, rank at most `W`. -/
theorem ht_linApplyF_getD_le {m m' d : ℕ} {s : Fin d → Vec m} {r : Fin d → Vec m'} {z : Vec m}
    {W h : ℕ} (hd : d ≤ W) (hs : ∀ i k, ht (s i k) ≤ h) (hr : ∀ i k, ht (r i k) ≤ h)
    (hz : ∀ k, ht (z k) ≤ h) (k : Fin m') :
    ht ((linApplyF s r z).getD 0 k) ≤ linApplyHt W h := by
  unfold linApplyF
  rcases hc : coordsIn s z with _ | c
  · simp only [Option.map_none, Option.getD_none, Pi.zero_apply, ht_zero]
    unfold linApplyHt
    omega
  · simp only [Option.map_some, Option.getD_some]
    have e : (∑ i, c i • r i) k = ∑ i, c i * r i k := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have hcoord := AsmBounds.ht_coordsIn_le hs hz hc
    have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => c i * r i k) (h := AsmBounds.asmCoordHt d h + h) fun i _ => by
        have := ht_mul_le (c i) (r i k)
        have := hcoord i
        have := hr i k
        omega
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    have h₂ : AsmBounds.asmCoordHt d h ≤ AsmBounds.asmCoordHt W h := by
      unfold AsmBounds.asmCoordHt
      gcongr
    have h₃ : d * (AsmBounds.asmCoordHt d h + h + 1) ≤ W * (AsmBounds.asmCoordHt W h + h + 1) :=
      Nat.mul_le_mul hd (by omega)
    unfold linApplyHt
    omega

end LinApply

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
