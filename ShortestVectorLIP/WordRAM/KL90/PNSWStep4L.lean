import ShortestVectorLIP.WordRAM.KL90.PNSWStep5
import ShortestVectorLIP.WordRAM.KL90.PNSWFinset2
import ShortestVectorLIP.WordRAM.KL90.RadicalGensW

/-!
# [KL90] stage W4 on the word RAM: Step 4 of Luks's simplicity test, Level F and inner loops

Step 4 of a round (`Algorithm/KL90/PNSRound.lean`, `step4`, Luk87, p. 95: "`x, y :=` any two
distinct points; for all `z`: if `z` is fixed by `G_{xy}` and `(x, y)^σ = (y, z)` for some `σ ∈ G`
then fix any such `σ`; `O_z :=` the orbit (directed cycle) of `x` under `σ`; `Y_z :=` the
collection of `G`-images of `O_z`; TEST_ACTION(`Y_z`)"), at `x = 0`, `y = 1` (`step4F`). This file
gives the Level-F facts used by the program (`PNSWStep4.lean`) and its three inner loops. No result
of the paper is proved here.

## Level F

* `step4F_of_two_le`, `step4F_of_lt`; `step4Cand_eq` (the generators of `G_{xy}` as the stabilizer
  chain's, listed twice, the form computed by `Step5HW`);
* `length_actOrbit_pairEq_le` (an orbit of pairs has at most `k²` entries),
  `actOrbit_pairEq_eq_map` (it is the capped search of `ActOrbitFW` with fuel and cap `k²`);
* `cycPart σ x i` (the first `i` edges of the directed cycle of `σ` through `x`),
  `mem_cycPart_succ`, `cycPart_zero`, `cycPart_eq_cycleEdges`.

## Inner loops (registers of `PnsStep4W`, `48 + M` of them)

* `fixLoop`: `fx = [∀ g ∈ G, g z = z]` for the generators `G` at `pG` and the point `z` in `zv`
  (`fix_exec`, `|G| · 12 + 2` instructions);
* `zLoop`: `K` zero cells at `pv + 1` (`z_exec`, `K · 6 + 2`);
* `cLoop`: the characteristic vector of `cycleEdges σ x` (row-major, `k²` cells at `pv + 1`) from
  the zero vector, by `k` steps `x ← σ x` (`c_exec`, `k · 12 + 2`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW
open scoped Pointwise

/-! ### Level F -/

section LevelF

variable {O : MembershipOracle} {k : ℕ}

theorem step4F_of_two_le {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : 2 ≤ k) :
    step4F O thr T = firstOut (step4Cand O thr T ⟨0, by omega⟩ ⟨1, by omega⟩)
      (actOrbit (KL90.eqRel (X := Fin k × Fin k)) T [(⟨0, by omega⟩, ⟨1, by omega⟩)] (k * k)) := by
  simp only [step4F, dite_eq_left h]
  rfl

theorem step4F_of_lt {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : ¬2 ≤ k) :
    step4F O thr T = .pass := by
  simp only [step4F, dite_eq_right h]

/-- Step 4's candidate with the generators of `G_{xy}` listed twice (as `Step5HW` computes
them). -/
theorem step4Cand_eq (thr : ℕ) (T : List (Equiv.Perm (Fin k))) (x y : Fin k)
    (e : (Fin k × Fin k) × Equiv.Perm (Fin k)) :
    step4Cand O thr T x y e =
      if e.1.1 = y ∧ (((PermGroup.pstabChain O T [x, y]).perms ++
          (PermGroup.pstabChain O T [x, y]).perms).all fun g => decide (g e.1.2 = e.1.2)) = true
      then testAction O thr (KL90.eqRel (X := Finset (Fin k × Fin k))) T (cycleEdges e.2 x) (k * k)
      else .pass := by
  rw [step4Cand, ptStabGens_eq_perms, List.all_append, Bool.and_self]

/-- **An orbit of pairs has at most `k²` entries.** -/
theorem length_actOrbit_pairEq_le (T : List (Equiv.Perm (Fin k))) (p : Fin k × Fin k)
    (fuel : ℕ) : (actOrbit (KL90.eqRel (X := Fin k × Fin k)) T [p] fuel).length ≤ k * k := by
  have hnd := nodup_orbitPts_of_eq (fun a b => by simp [KL90.eqRel])
    (actRel_eqRel (X := Fin k × Fin k) T) [p] fuel
  have := hnd.length_le_card
  rwa [Fintype.card_prod, Fintype.card_fin, length_orbitPts] at this

/-- **The orbit of a pair is the capped search** with fuel and cap `k²`. -/
theorem actOrbit_pairEq_eq_map (T : List (Equiv.Perm (Fin k))) (p : Fin k × Fin k) :
    actOrbit (KL90.eqRel (X := Fin k × Fin k)) T [p] (k * k) =
      (actIterCap (fun (g : Equiv.Perm (Fin k)) (x : Fin k × Fin k) => (g x.1, g x.2))
        KL90.eqRel T (k * k) (k * k) [(p, [])]).map (orbEntry T) := by
  rw [← actOrbitCap_eq_map (fun (g : Equiv.Perm (Fin k)) (x : Fin k × Fin k) => (g x.1, g x.2))
    (fun _ _ => rfl) KL90.eqRel T p (k * k) (k * k)]
  exact (actOrbitCap_eq_of_le (length_actOrbit_pairEq_le T p (k * k))).symm

/-- The first `i` edges of the directed cycle of `σ` through `x`. -/
def cycPart (σ : Equiv.Perm (Fin k)) (x : Fin k) (i : ℕ) : Finset (Fin k × Fin k) :=
  ((List.range i).map fun i' => ((σ ^ i') x, (σ ^ (i' + 1)) x)).toFinset

theorem cycPart_zero (σ : Equiv.Perm (Fin k)) (x : Fin k) : cycPart σ x 0 = ∅ := by
  simp [cycPart]

theorem mem_cycPart_succ (σ : Equiv.Perm (Fin k)) (x : Fin k) (i : ℕ) (p : Fin k × Fin k) :
    p ∈ cycPart σ x (i + 1) ↔ p ∈ cycPart σ x i ∨ p = ((σ ^ i) x, (σ ^ (i + 1)) x) := by
  simp only [cycPart, List.mem_toFinset, List.range_succ, List.map_append, List.mem_append,
    List.map_cons, List.map_nil, List.mem_singleton]

theorem cycPart_eq_cycleEdges (σ : Equiv.Perm (Fin k)) (x : Fin k) :
    cycPart σ x k = cycleEdges σ x := rfl

end LevelF

namespace PnsStep4W

/-! ### Registers -/

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (48 + M) := ⟨0, by omega⟩
/-- Input: the degree `k` (kept). -/
abbrev nn : Fin (48 + M) := ⟨1, by omega⟩
/-- Input: the threshold (kept). -/
abbrev thr : Fin (48 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (48 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (48 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (48 + M) := ⟨5, by omega⟩
/-- Output: the tag. -/
abbrev tag : Fin (48 + M) := ⟨6, by omega⟩
/-- Output: the degree of a smaller action. -/
abbrev deg : Fin (48 + M) := ⟨7, by omega⟩
/-- Output: the list. -/
abbrev res : Fin (48 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (48 + M) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (48 + M) := ⟨10, by omega⟩
/-- Constant two. -/
abbrev two : Fin (48 + M) := ⟨11, by omega⟩
/-- Constant three. -/
abbrev three : Fin (48 + M) := ⟨12, by omega⟩
/-- The index of the orbit entry. -/
abbrev idx : Fin (48 + M) := ⟨13, by omega⟩
/-- `1` after a decisive outcome. -/
abbrev done : Fin (48 + M) := ⟨14, by omega⟩
/-- The fuel `k²`. -/
abbrev kk : Fin (48 + M) := ⟨15, by omega⟩
/-- The number of orbit entries. -/
abbrev lim : Fin (48 + M) := ⟨16, by omega⟩
/-- The orbit list (`ActListAt`). -/
abbrev pq : Fin (48 + M) := ⟨17, by omega⟩
/-- The generators of `G_{01}` (twice). -/
abbrev pG : Fin (48 + M) := ⟨18, by omega⟩
/-- The words `[0, 1, 0, 1]` (also the pair `(0, 1)`). -/
abbrev pw : Fin (48 + M) := ⟨19, by omega⟩
/-- Scratch. -/
abbrev t : Fin (48 + M) := ⟨20, by omega⟩
/-- The pointer to the pair of the entry. -/
abbrev pp : Fin (48 + M) := ⟨21, by omega⟩
/-- The first point of the pair. -/
abbrev ua : Fin (48 + M) := ⟨22, by omega⟩
/-- The second point of the pair (`z`). -/
abbrev zv : Fin (48 + M) := ⟨23, by omega⟩
/-- The pointer to the permutation `σ` of the entry. -/
abbrev ps : Fin (48 + M) := ⟨24, by omega⟩
/-- `1` iff every generator fixes `z`. -/
abbrev fx : Fin (48 + M) := ⟨25, by omega⟩
/-- The index of the generator. -/
abbrev gi : Fin (48 + M) := ⟨26, by omega⟩
/-- The number of generators. -/
abbrev nG : Fin (48 + M) := ⟨27, by omega⟩
/-- The pointer to the generator. -/
abbrev gp : Fin (48 + M) := ⟨28, by omega⟩
/-- The image of `z` under the generator. -/
abbrev gz : Fin (48 + M) := ⟨29, by omega⟩
/-- The characteristic vector of the cycle. -/
abbrev pv : Fin (48 + M) := ⟨30, by omega⟩
/-- The current point of the cycle. -/
abbrev xx : Fin (48 + M) := ⟨31, by omega⟩
/-- Its image. -/
abbrev sx : Fin (48 + M) := ⟨32, by omega⟩
/-- The index of the fill and of the cycle. -/
abbrev ci : Fin (48 + M) := ⟨33, by omega⟩

end Regs

/-! ### The fixed-point test -/

section Fix

/-- One generator: `fx ← 0` unless it fixes `z`. -/
def fixBody {M : ℕ} : Code .standard (48 + M) := ram[
  t ← pG + one; t ← t + gi; gp ← *t; t ← gp + one; t ← t + zv; gz ← *t;
  if gz = zv then [ gz ← gz ] else [ fx ← zero ]; gi ← gi + one ]

/-- **The fixed-point test** over the generators at `pG`. -/
def fixLoop {M : ℕ} : Code .standard (48 + M) := .loop (.lt gi nG) fixBody

/-- The invariant of the test after `i` generators. -/
def FixInv {M : ℕ} (y₀ : Data (48 + M)) {k : ℕ} (G : List (Equiv.Perm (Fin k))) (z : Fin k)
    (i : ℕ) (y : Data (48 + M)) : Prop :=
  y.mem = y₀.mem ∧ (∀ q, q ≠ gi → q ≠ t → q ≠ gp → q ≠ gz → q ≠ fx → y.regs q = y₀.regs q) ∧
    y.regs fx = if ((G.take i).all fun g => decide (g z = z)) = true then 1 else 0

theorem fix_step {M w k F : ℕ} {G : List (Equiv.Perm (Fin k))} {z : Fin k}
    (y₀ : Data (48 + M)) (hG : PermListAt w y₀.mem (y₀.regs pG) G F) (hzv : y₀.regs zv = z)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hfit : Fits w F) (y : Data (48 + M))
    (hy : FixInv y₀ G z (y.regs gi) y) (hlt : y.regs gi < G.length) :
    ∃ y', ExecWithin w fixBody y y' 10 ∧ FixInv y₀ G z (y.regs gi + 1) y' ∧
      y'.regs gi = y.regs gi + 1 := by
  obtain ⟨hm, hr, hfx⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs gi = i := ⟨_, rfl⟩
  rw [hi] at hfx hlt ⊢
  obtain ⟨PG, hPG⟩ : ∃ v, y₀.regs pG = v := ⟨_, rfl⟩
  rw [hPG] at hG
  obtain ⟨hGf, -, hGk⟩ := hG
  obtain ⟨GP, hGP⟩ : ∃ v, y₀.mem (PG + 1 + i) = v := ⟨_, rfl⟩
  have hPA := hGk i hlt
  rw [hGP] at hPA
  obtain ⟨hPAf, -, hPAv⟩ := hPA
  have hgz := hPAv z
  obtain ⟨Z, hZ⟩ : ∃ v, (z : ℕ) = v := ⟨_, rfl⟩
  obtain ⟨GZ, hGZ⟩ : ∃ v, ((G[i] z : Fin k) : ℕ) = v := ⟨_, rfl⟩
  rw [hZ, hGZ] at hgz
  have hZk : Z < k := by rw [← hZ]; exact z.2
  have yPG : y.regs pG = PG :=
    (hr pG (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hPG
  have yzv : y.regs zv = Z :=
    (hr zv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans (hzv.trans hZ)
  have yone : y.regs one = 1 :=
    (hr one (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hone
  have yzero : y.regs zero = 0 :=
    (hr zero (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hzero
  have m1 : y.mem (PG + 1 + i) = GP := by rw [hm]; exact hGP
  have m2 : y.mem (GP + 1 + Z) = GZ := by rw [hm]; exact hgz
  have f1 : Fits w (PG + 1 + i) := hfit.of_le (by omega)
  have f2 : Fits w (GP + 1 + Z) := hfit.of_le (by omega)
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  have htake := List.take_succ_eq_append_getElem hlt
  unfold fixBody
  by_cases he : GZ = Z
  · have hfixed : G[i] z = z := Fin.ext (by rw [hGZ, he, hZ])
    wram_exec [yPG, yone, hi, m1, yzv, m2, he]
    refine ⟨⟨by wram_simp [hm], fun q e1 e2 e3 e4 e5 => by wram_simp; exact hr q e1 e2 e3 e4 e5,
      ?_⟩, by wram_simp⟩
    wram_simp
    rw [hfx, htake, List.all_append]
    simp [hfixed]
  · have hmoved : G[i] z ≠ z := fun e => he (by rw [← hGZ, e, hZ])
    wram_exec [yPG, yone, hi, m1, yzv, m2, he, yzero]
    refine ⟨⟨by wram_simp [hm], fun q e1 e2 e3 e4 e5 => by wram_simp; exact hr q e1 e2 e3 e4 e5,
      ?_⟩, by wram_simp⟩
    wram_simp [yzero]
    rw [htake, List.all_append]
    simp [hmoved]

/-- **The fixed-point test**: from `gi = 0`, `fx = 1`, with `|G|` in `nG`, the loop sets
`fx = [∀ g ∈ G, g z = z]` within `|G| · 12 + 2` instructions; memory and the registers other than
`gi, t, gp, gz, fx` are unchanged. -/
theorem fix_exec {M w k F : ℕ} {G : List (Equiv.Perm (Fin k))} {z : Fin k}
    (y₀ : Data (48 + M)) (hG : PermListAt w y₀.mem (y₀.regs pG) G F)
    (hnG : y₀.regs nG = G.length) (hzv : y₀.regs zv = z) (hone : y₀.regs one = 1)
    (hzero : y₀.regs zero = 0) (hgi : y₀.regs gi = 0) (hfx : y₀.regs fx = 1) (hfit : Fits w F) :
    ∃ y, ExecWithin w fixLoop y₀ y (G.length * 12 + 2) ∧ y.mem = y₀.mem ∧
      (∀ q, q ≠ gi → q ≠ t → q ≠ gp → q ≠ gz → q ≠ fx → y.regs q = y₀.regs q) ∧
      y.regs fx = if (G.all fun g => decide (g z = z)) = true then 1 else 0 := by
  have hI : FixInv y₀ G z (y₀.regs gi) y₀ := by
    rw [hgi]
    refine ⟨rfl, fun _ _ _ _ _ _ => rfl, ?_⟩
    rw [hfx, List.take_zero, List.all_nil]
    rfl
  obtain ⟨y, hy, ⟨hm, hr, hfx'⟩, -⟩ :=
    ExecWithin.loop_count (index := gi) (limit := nG) (body := fixBody) (FixInv y₀ G z)
      (fun y hy => (hy.2.1 nG (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hnG)
      (fix_step y₀ hG hzv hone hzero hfit) (by omega) hI
  rw [hgi, Nat.sub_zero, List.take_length] at *
  exact ⟨y, by unfold fixLoop; exact hy, hm, hr, hfx'⟩

end Fix

/-! ### The zero fill -/

section Fill

/-- One zero cell. -/
def zBody {M : ℕ} : Code .standard (48 + M) := ram[
  t ← pv + one; t ← t + ci; *t ← zero; ci ← ci + one ]

/-- **The zero fill** of `kk` cells at `pv + 1`. -/
def zLoop {M : ℕ} : Code .standard (48 + M) := .loop (.lt ci kk) zBody

/-- The invariant of the fill after `i` cells. -/
def ZInv {M : ℕ} (y₀ : Data (48 + M)) (V K : ℕ) (i : ℕ) (y : Data (48 + M)) : Prop :=
  (∀ q, q ≠ ci → q ≠ t → y.regs q = y₀.regs q) ∧
    (∀ a, (a < V + 1 ∨ V + 1 + K ≤ a) → y.mem a = y₀.mem a) ∧ ∀ c < i, y.mem (V + 1 + c) = 0

theorem z_step {M w V K : ℕ} (y₀ : Data (48 + M)) (hpv : y₀.regs pv = V)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hfit : Fits w (V + 1 + K))
    (y : Data (48 + M)) (hy : ZInv y₀ V K (y.regs ci) y) (hlt : y.regs ci < K) :
    ∃ y', ExecWithin w zBody y y' 4 ∧ ZInv y₀ V K (y.regs ci + 1) y' ∧
      y'.regs ci = y.regs ci + 1 := by
  obtain ⟨hr, hm, hc⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs ci = j := ⟨_, rfl⟩
  rw [hj] at hc hlt ⊢
  have ypv : y.regs pv = V := (hr pv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hpv
  have yone : y.regs one = 1 :=
    (hr one (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hone
  have yzero : y.regs zero = 0 :=
    (hr zero (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hzero
  have f1 : Fits w (V + 1) := hfit.of_le (by omega)
  have f2 : Fits w (V + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold zBody
  wram_exec [ypv, yone, hj, yzero]
  refine ⟨⟨fun q e1 e2 => by wram_simp; exact hr q e1 e2, fun a ha => ?_, fun i hi => ?_⟩,
    by wram_simp⟩
  · have : a ≠ V + 1 + j := by omega
    wram_simp; exact hm a ha
  · by_cases e : i = j
    · subst e; wram_simp
    · have : V + 1 + i ≠ V + 1 + j := by omega
      wram_simp; exact hc i (by omega)

/-- **The zero fill**: from `ci = 0`, with `V` in `pv` and `K` in `kk`, the loop writes `K` zero
cells at `V + 1` within `K · 6 + 2` instructions; other cells and the registers other than `ci`,
`t` are unchanged. -/
theorem z_exec {M w V K : ℕ} (y₀ : Data (48 + M)) (hpv : y₀.regs pv = V) (hkk : y₀.regs kk = K)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hci : y₀.regs ci = 0)
    (hfit : Fits w (V + 1 + K)) :
    ∃ y, ExecWithin w zLoop y₀ y (K * 6 + 2) ∧ (∀ q, q ≠ ci → q ≠ t → y.regs q = y₀.regs q) ∧
      (∀ a, (a < V + 1 ∨ V + 1 + K ≤ a) → y.mem a = y₀.mem a) ∧
      ∀ c < K, y.mem (V + 1 + c) = 0 := by
  have hI : ZInv y₀ V K (y₀.regs ci) y₀ := by
    rw [hci]
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun c hc => absurd hc (by omega)⟩
  obtain ⟨y, hy, ⟨hr, hm, hc⟩, -⟩ :=
    ExecWithin.loop_count (index := ci) (limit := kk) (body := zBody) (ZInv y₀ V K)
      (fun y hy => (hy.1 kk (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hkk)
      (z_step y₀ hpv hone hzero hfit) (by omega) hI
  rw [hci, Nat.sub_zero] at hy
  exact ⟨y, by unfold zLoop; exact hy, hr, hm, hc⟩

end Fill

/-! ### The directed cycle -/

section Cycle

/-- One edge `(x, σ x)`: the cell `pv + 1 + (x k + σ x)` set, `x ← σ x`. -/
def cBody {M : ℕ} : Code .standard (48 + M) := ram[
  t ← ps + one; t ← t + xx; sx ← *t; t ← xx * nn; t ← t + sx; t ← t + pv; t ← t + one;
  *t ← one; xx ← sx; ci ← ci + one ]

/-- **The directed cycle**: `nn` edges from the point in `xx`. -/
def cLoop {M : ℕ} : Code .standard (48 + M) := .loop (.lt ci nn) cBody

/-- The invariant of the cycle after `i` edges. -/
def CInv {M : ℕ} (y₀ : Data (48 + M)) {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k) (V : ℕ)
    (i : ℕ) (y : Data (48 + M)) : Prop :=
  (∀ q, q ≠ ci → q ≠ t → q ≠ sx → q ≠ xx → y.regs q = y₀.regs q) ∧
    y.regs xx = ((σ ^ i) x : ℕ) ∧
    (∀ a, (a < V + 1 ∨ V + 1 + k * k ≤ a) → y.mem a = y₀.mem a) ∧
    ∀ a b : Fin k, y.mem (V + 1 + ((a : ℕ) * k + b)) = if (a, b) ∈ cycPart σ x i then 1 else 0

theorem c_step {M w k V PS : ℕ} {σ : Equiv.Perm (Fin k)} {x : Fin k} (y₀ : Data (48 + M))
    (hps : y₀.regs ps = PS) (hσ : PermAt w y₀.mem PS σ V) (hnn : y₀.regs nn = k)
    (hpv : y₀.regs pv = V) (hone : y₀.regs one = 1) (hfit : Fits w (V + 1 + k * k))
    (y : Data (48 + M)) (hy : CInv y₀ σ x V (y.regs ci) y) (hlt : y.regs ci < k) :
    ∃ y', ExecWithin w cBody y y' 10 ∧ CInv y₀ σ x V (y.regs ci + 1) y' ∧
      y'.regs ci = y.regs ci + 1 := by
  obtain ⟨hr, hxx, hmo, hcell⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs ci = i := ⟨_, rfl⟩
  rw [hi] at hxx hcell hlt ⊢
  obtain ⟨A', hA'⟩ : ∃ v, (σ ^ i) x = v := ⟨_, rfl⟩
  have hB' : (σ ^ (i + 1)) x = σ A' := by
    rw [pow_succ', Equiv.Perm.mul_apply, hA']
  obtain ⟨X, hX⟩ : ∃ v, (A' : ℕ) = v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ v, ((σ A' : Fin k) : ℕ) = v := ⟨_, rfl⟩
  have hXk : X < k := by rw [← hX]; exact A'.2
  have hBk : B < k := by rw [← hB]; exact (σ A').2
  have hpair : X * k + B < k * k := pairIdx_lt hXk hBk
  rw [hA', hX] at hxx
  have hσf := hσ.1
  have r0 : y₀.mem (PS + 1 + X) = B := by rw [← hX, hσ.2.2 A', hB]
  have r1 : y.mem (PS + 1 + X) = B := by rw [hmo _ (Or.inl (by omega)), r0]
  have yps : y.regs ps = PS :=
    (hr ps (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])).trans hps
  have ynn : y.regs nn = k :=
    (hr nn (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])).trans hnn
  have ypv : y.regs pv = V :=
    (hr pv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])).trans hpv
  have yone : y.regs one = 1 :=
    (hr one (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])).trans hone
  have f1 : Fits w (PS + 1 + X) := hfit.of_le (by omega)
  have f2 : Fits w (X * k + B + V + 1) := hfit.of_le (by omega)
  have hkk : k ≤ k * k := Nat.le_mul_self k
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold cBody
  wram_exec [yps, yone, hxx, r1, ynn, ypv, hi]
  refine ⟨⟨fun q e1 e2 e3 e4 => by wram_simp; exact hr q e1 e2 e3 e4, ?_, fun a ha => ?_,
    fun a b => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hB', hB]
  · have : a ≠ X * k + B + V + 1 := by omega
    wram_simp; exact hmo a ha
  · by_cases hab : (a, b) = (A', σ A')
    · have e1 : (a : ℕ) = X := by rw [← hX]; exact congrArg Fin.val (Prod.ext_iff.1 hab).1
      have e2 : (b : ℕ) = B := by rw [← hB]; exact congrArg Fin.val (Prod.ext_iff.1 hab).2
      have ea : V + 1 + ((a : ℕ) * k + b) = X * k + B + V + 1 := by rw [e1, e2]; omega
      wram_simp
      rw [ite_eq_left ((mem_cycPart_succ σ x i (a, b)).2 (Or.inr (by rw [hab, hA', hB'])))]
    · have ea : V + 1 + ((a : ℕ) * k + b) ≠ X * k + B + V + 1 := by
        intro e
        obtain ⟨h1, h2⟩ := pairIdx_inj b.2 hBk (show (a : ℕ) * k + b = X * k + B by omega)
        exact hab (Prod.ext (Fin.ext (by rw [h1, hX])) (Fin.ext (by rw [h2, hB])))
      wram_simp
      rw [hcell a b]
      have hiff : (a, b) ∈ cycPart σ x (i + 1) ↔ (a, b) ∈ cycPart σ x i := by
        rw [mem_cycPart_succ, hA', hB']
        exact ⟨fun h => h.resolve_right hab, Or.inl⟩
      by_cases hm : (a, b) ∈ cycPart σ x i
      · rw [ite_eq_left hm, ite_eq_left (hiff.2 hm)]
      · rw [ite_eq_right hm, ite_eq_right (mt hiff.1 hm)]

/-- **The directed cycle**: from the zero vector of `k²` cells at `V + 1`, `ci = 0` and `x` in
`xx`, the loop writes the characteristic vector of `cycleEdges σ x` (row-major) within
`k · 12 + 2` instructions; other cells and the registers other than `ci, t, sx, xx` are
unchanged. -/
theorem c_exec {M w k V PS : ℕ} {σ : Equiv.Perm (Fin k)} {x : Fin k} (y₀ : Data (48 + M))
    (hps : y₀.regs ps = PS) (hσ : PermAt w y₀.mem PS σ V) (hnn : y₀.regs nn = k)
    (hpv : y₀.regs pv = V) (hone : y₀.regs one = 1) (hci : y₀.regs ci = 0)
    (hxx : y₀.regs xx = (x : ℕ)) (hz : ∀ c < k * k, y₀.mem (V + 1 + c) = 0)
    (hfit : Fits w (V + 1 + k * k)) :
    ∃ y, ExecWithin w cLoop y₀ y (k * 12 + 2) ∧
      (∀ q, q ≠ ci → q ≠ t → q ≠ sx → q ≠ xx → y.regs q = y₀.regs q) ∧
      (∀ a, (a < V + 1 ∨ V + 1 + k * k ≤ a) → y.mem a = y₀.mem a) ∧
      ∀ a b : Fin k, y.mem (V + 1 + ((a : ℕ) * k + b)) =
        if (a, b) ∈ cycleEdges σ x then 1 else 0 := by
  have hI : CInv y₀ σ x V (y₀.regs ci) y₀ := by
    rw [hci]
    refine ⟨fun _ _ _ _ _ => rfl, by rw [hxx, pow_zero]; rfl, fun _ _ => rfl, fun a b => ?_⟩
    rw [cycPart_zero, hz _ (pairIdx_lt a.2 b.2)]
    simp
  obtain ⟨y, hy, ⟨hr, -, hm, hc⟩, -⟩ :=
    ExecWithin.loop_count (index := ci) (limit := nn) (body := cBody) (CInv y₀ σ x V)
      (fun y hy => (hy.1 nn (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hnn)
      (c_step y₀ hps hσ hnn hpv hone hfit) (by omega) hI
  rw [hci, Nat.sub_zero] at hy
  refine ⟨y, by unfold cLoop; exact hy, hr, hm, fun a b => ?_⟩
  rw [hc a b, cycPart_eq_cycleEdges]

end Cycle

end PnsStep4W

end ShortestVectorLIP.WordRAM.KL90W
