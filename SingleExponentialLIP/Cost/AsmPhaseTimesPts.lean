import SingleExponentialLIP.Cost.AsmPhaseTimesClosed
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFinal
import SingleExponentialLIP.FinalCompose2

/-!
# The phases of Lemma 18's assembly: the points and their counts

The first phase of a transition of the assembly of indexed point sets (Lemma 18 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) computes the
points `T.pts = ⨆_{y ∈ Y} P_y` of an instance and the counts of the distinct source and target
points (`AsmPhaseW.ptsCode`, `PtsW.time`): two maps of the piece lookups (`GetPW`, `GetPpW`, each
through the pending maps), two concatenations and two deduplications. This file bounds its time on
every bounded instance (`AsmTabB`) and puts the bound in the form of the phase hypothesis of the
final theorem. No numbered statement of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `ptsBound`, **`ptsTime_le`**: `PtsW.time w T ≤ ptsBound n n' B.W B.A B.K B.H X` for every
  bounded instance and `w ≥ 2`, `X = keysHt B.W B.H B.K` the heights after the pending maps.
* `ptsBound_polyB`.
* **`pts_le_asmBdSize`**: the phase bound of the final theorem, `A (asmBdSize … + 1)^e` at the
  uniform bounds `FinalCompose.asmBdOf h cS a`.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm WordRAM.AsmBounds

variable {n n' : ℕ}

/-- A concatenation of `N` lists of at most `M` entries has at most `N M` entries. -/
theorem length_flatten_map_le {α β : Type*} {l : List α} {f : α → List β} {N M : ℕ}
    (hl : l.length ≤ N) (hf : ∀ a ∈ l, (f a).length ≤ M) : (l.map f).flatten.length ≤ N * M := by
  rw [List.length_flatten, List.map_map]
  calc ((l.map (List.length ∘ f))).sum ≤ (l.map fun _ => M).sum :=
        List.sum_le_sum fun a ha => hf a ha
    _ = l.length * M := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
    _ ≤ N * M := Nat.mul_le_mul_right _ hl

/-- A list of pieces `l.flatMap f` of `N` lists of at most `M` entries has at most `N M` entries. -/
theorem length_flatMap_le {α β : Type*} {l : List α} {f : α → List β} {N M : ℕ}
    (hl : l.length ≤ N) (hf : ∀ a ∈ l, (f a).length ≤ M) : (l.flatMap f).length ≤ N * M := by
  rw [List.flatMap_def]
  exact length_flatten_map_le hl hf

/-- **The uniform bound of the points phase** (`PtsW.time`): dimensions `n`, `n'`, label
dimensions at most `W`, at most `A` labels and points per piece, at most `K` pending maps, heights
at most `H`, heights after the pending maps at most `X`. -/
def ptsBound (n n' W A K H X : ℕ) : ℕ :=
  (A * (A * (keysTimeBound n W K X + pieceGetBound n A X + 40) + 50) + 40) +
    AsmPhaseW.ConcatW.time A (A * A) + AsmPhaseW.DedupW.time n (A * A) (2 * H) +
    (A * (A * (keysTimeBound n W K X + tgtBound n n' W A X + 60) + 50) + 40) +
    2 * AsmPhaseW.ConcatW.time A (A * A) + AsmPhaseW.DedupW.time n' (A * A) (2 * H) + 100

/-- `ptsBound` is monotone. -/
@[gcongr] theorem ptsBound_mono {n₁ n₂ m₁ m₂ W W' A A' K K' H H' X X' : ℕ} (hn : n₁ ≤ n₂)
    (hm : m₁ ≤ m₂) (hW : W ≤ W') (hA : A ≤ A') (hK : K ≤ K') (hH : H ≤ H') (hX : X ≤ X') :
    ptsBound n₁ m₁ W A K H X ≤ ptsBound n₂ m₂ W' A' K' H' X' := by
  unfold ptsBound; gcongr

/-- **The points phase at the uniform bound**: for a bounded instance `AsmTabB B T` and every word
size `w ≥ 2`, `PtsW.time w T ≤ ptsBound n n' B.W B.A B.K B.H (keysHt B.W B.H B.K)`. -/
theorem ptsTime_le {w : ℕ} (hw : 2 ≤ w) {B : AsmBd} {T : AsmTab n n'} (hT : AsmTabB B T) :
    AsmPhaseW.PtsW.time w T ≤ ptsBound n n' B.W B.A B.K B.H (keysHt B.W B.H B.K) := by
  set X := keysHt B.W B.H B.K
  have h₁ := mapTime_le (AsmPhaseW.getPCode n n' n) w T hT.Y_len
    (M := keysTimeBound n B.W B.K X + pieceGetBound n B.A X + 40)
    fun y hy => getPTime_le hw hT le_rfl (hT.Y y hy)
  have h₂ := mapTime_le (AsmPhaseW.getPpCode n n' n) w T hT.Z_len
    (M := keysTimeBound n B.W B.K X + tgtBound n n' B.W B.A X + 60)
    fun z hz => getPpTime_le hw hT le_rfl (hT.Z z hz)
  have hY₁ : (T.Y.map T.getP).length ≤ B.A := by rw [List.length_map]; exact hT.Y_len
  have hY₂ : (T.Y.map T.getP).flatten.length ≤ B.A * B.A :=
    length_flatten_map_le hT.Y_len fun y _ => length_getP_le hT y
  have hZ₁ : (T.Z.map T.getP').length ≤ B.A := by rw [List.length_map]; exact hT.Z_len
  have hZ₂ : (T.Z.map T.getP').flatten.length ≤ B.A * B.A :=
    length_flatten_map_le hT.Z_len fun z _ => length_getP'_le hT z
  have hp₁ : T.pts.length ≤ B.A * B.A :=
    length_flatMap_le hT.Y_len fun y _ => length_getP_le hT y
  have hp₂ : T.pts'.length ≤ B.A * B.A :=
    length_flatMap_le hT.Z_len fun z _ => length_getP'_le hT z
  have hd₁ : AsmPhaseW.listDigits w T.pts ≤ 2 * B.H := listDigits_le_of_ht hw fun x hx i => by
    obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
    exact ht_getP_le hT y x hxy i
  have hd₂ : AsmPhaseW.listDigits w T.pts' ≤ 2 * B.H := listDigits_le_of_ht hw fun x hx i => by
    obtain ⟨z, -, hxz⟩ := List.mem_flatMap.1 hx
    exact ht_getP'_le hT z x hxz i
  have c₁ := AsmPhaseW.ConcatW.time_mono hY₁ hY₂
  have c₂ := AsmPhaseW.ConcatW.time_mono hZ₁ hZ₂
  have e₁ := AsmPhaseW.DedupW.time_mono (le_refl n) hp₁ hd₁
  have e₂ := AsmPhaseW.DedupW.time_mono (le_refl n') hp₂ hd₂
  unfold AsmPhaseW.PtsW.time ptsBound
  omega

/-- `ptsBound` is polynomial in the size of its arguments. -/
theorem ptsBound_polyB :
    PolyB AsmArgs.size (fun a : AsmArgs => ptsBound a.n a.n' a.W a.A a.K a.H a.X) := by
  have hn := logB_n.polyB
  have hn' := logB_n'.polyB
  have hW := logB_W.polyB
  have hA := polyB_A
  have hK := polyB_K
  have hH := polyB_H
  have hX := polyB_X
  unfold ptsBound
  fun_prop

/-- **The points phase in the form of the final theorem**: there are `A`, `e` such that at the
uniform bounds `B = FinalCompose.asmBdOf h cS a` of every instance `a`, every word size `w ≥ 2` and
every bounded instance `AsmTabB B T`, `(h.phases SC).pts.time w T ≤ A (asmBdSize … + 1)^e`. -/
theorem pts_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ) :
    ∃ A e : ℕ, ∀ (a : Instance) (w : ℕ), 2 ≤ w → ∀ T : AsmTab a.n a.n',
      AsmTabB (FinalCompose.asmBdOf h cS a) T →
      (h.phases SC).pts.time w T ≤
        A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
          (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  obtain ⟨E, hE⟩ := keysHt_asmBd_le_size
  obtain ⟨A, e, hAe⟩ := le_asmBdSize_of_polyB ptsBound_polyB 1 (E + 1)
  refine ⟨A, e, fun a w hw T hT => ?_⟩
  set B := FinalCompose.asmBdOf h cS a with hB
  have h₁ : (h.phases SC).pts.time w T = AsmPhaseW.PtsW.time w T := rfl
  have h₂ := ptsTime_le hw hT
  have hX : keysHt B.W B.H B.K + 1 ≤
      1 * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt B + 1) ^ (E + 1) := by
    have hu : B.H + 1 ≤
        1 * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt B + 1) ^ 1 := by
      have := H_le_asmBdSize a.n a.n' a.entryHt B
      rw [pow_one, one_mul]
      omega
    exact hE cS h.BS.c a.n _ a.n' a.entryHt B.H 1 1 hu
  have h₃ := hAe a.n a.n' a.entryHt B (keysHt B.W B.H B.K) hX
  rw [h₁]
  exact h₂.trans h₃

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
