import ShortestVectorLIP.WordRAM.SW19.KeysW4

/-!
# [SW19] on the word RAM: the canonical generating set, level by level (M9, W2, part 5)

The key `cosetKey O (ρ, S) = permCode (lexmin O (ρ, S)) ++ (|canonSGS O S| :: codes)` of stage F2
(`Algorithm/SW19/Keys.lean`) lists the codes of the canonical strong generating set
`Keys.canonSGS O S`, level by level: at the level `i`, for the points `y` of the orbit of `i` under
`G^{(i)}` in increasing order, the code of `Keys.canonRep O S i y`, the greedy search from the level
`i + 1` started at the transversal element of `y`. This file writes these codes on the word RAM,
one level at a time (`EmitLevelW`), into a block reserved by the caller. It proves no numbered
statement of [SW19] or of the paper.

## Level F

* `levelWords O S i`: the codes of the canonical transversal at level `i`, concatenated;
  `levelWordsUpTo O S i y`: those of the points below `y`; `levelWordsUpTo_succ_mem`,
  `levelWordsUpTo_succ_not_mem`, `levelWordsUpTo_end`, `length_levelWordsUpTo`.
* `levelsWords O S k`: the codes of the levels below `k`; `levelsWords_succ`, `levelsWords_end`
  (all levels: the codes of `canonSGS`).
* `orbCount O S k`: the sizes of the orbits of the levels below `k`, added;
  `orbCount_end : orbCount O S N = (canonSGS O S).length`.
* `transElt_levelOrbit_getElem`: the transversal element of the point of an entry is the
  permutation stored for the entry.

## Program

* `EmitLevelW` (64 registers; `FindPtW` in the bank `0, …, 15`, `GreedyW` in `0, …, 39`,
  `ArrayCopy` in `0, …, 6`; interface `tab 40, nn 41, lv 42, op 43, frontier 44`): for each point
  `y < N` in the orbit of the level `i` (`FindPtW`), the greedy search from the level `i + 1`
  (`GreedyW`) and a copy of its code to the cell `op`, which advances. Writes only the codes in the
  reserved block and fresh cells above the frontier.
  `time N = N (FindPtW.time N + GreedyW.time N 0 + 7 N + 34) + 10`, `alloc N = N GreedyW.alloc N 0`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- The points of the orbit of the level `i`. -/
abbrev orbPts (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) :
    List (Fin N) :=
  (Keys.levelOrbit O S i).map Prod.fst

/-- **The codes of the canonical transversal at level `i`**, concatenated. -/
def levelWords (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) : List ℕ :=
  ((Keys.sgsLevel O S i).map Keys.permCode).flatten

/-- The codes of the canonical transversal at level `i` for the points below `y`. -/
def levelWordsUpTo (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) (y : ℕ) :
    List ℕ :=
  (((List.finRange N).take y).filter fun z => decide (z ∈ orbPts O S i)).flatMap
    fun z => Keys.permCode (Keys.canonRep O S i z)

/-- No point yet. -/
theorem levelWordsUpTo_zero (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) :
    levelWordsUpTo O S i 0 = [] := by
  simp [levelWordsUpTo]

/-- The take of `finRange` by one more point. -/
theorem finRange_take_succ {y : ℕ} (hy : y < N) :
    (List.finRange N).take (y + 1) = (List.finRange N).take y ++ [⟨y, hy⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hy)]
  congr 2
  ext
  simp

/-- One more point of the orbit. -/
theorem levelWordsUpTo_succ_mem (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (i : Fin N) {y : ℕ} (hy : y < N) (hm : (⟨y, hy⟩ : Fin N) ∈ orbPts O S i) :
    levelWordsUpTo O S i (y + 1) =
      levelWordsUpTo O S i y ++ Keys.permCode (Keys.canonRep O S i ⟨y, hy⟩) := by
  rw [levelWordsUpTo, levelWordsUpTo, finRange_take_succ hy, List.filter_append,
    List.flatMap_append]
  simp [hm]

/-- One more point, outside the orbit. -/
theorem levelWordsUpTo_succ_not_mem (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (i : Fin N) {y : ℕ} (hy : y < N) (hm : (⟨y, hy⟩ : Fin N) ∉ orbPts O S i) :
    levelWordsUpTo O S i (y + 1) = levelWordsUpTo O S i y := by
  rw [levelWordsUpTo, levelWordsUpTo, finRange_take_succ hy, List.filter_append,
    List.flatMap_append]
  simp [hm]

/-- All points. -/
theorem levelWordsUpTo_end (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) :
    levelWordsUpTo O S i N = levelWords O S i := by
  rw [levelWordsUpTo, levelWords, Keys.sgsLevel, List.take_of_length_le (by simp),
    List.map_map, List.flatMap]
  rfl

/-- A concatenation of codes has `N` words per labeling. -/
theorem length_flatMap_permCode {α : Type*} (l : List α) (g : α → Equiv.Perm (Fin N)) :
    (l.flatMap fun z => Keys.permCode (g z)).length = N * l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.flatMap_cons, List.length_append, ih, Keys.length_permCode, List.length_cons]
    ring

/-- The length of the codes of the points below `y`. -/
theorem length_levelWordsUpTo (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (i : Fin N) (y : ℕ) :
    (levelWordsUpTo O S i y).length =
      N * (((List.finRange N).take y).filter fun z => decide (z ∈ orbPts O S i)).length :=
  length_flatMap_permCode _ _

/-- The orbit is listed without repetitions in increasing order by the filter. -/
theorem length_filter_orbPts (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) :
    ((List.finRange N).filter fun z => decide (z ∈ orbPts O S i)).length =
      (Keys.levelOrbit O S i).length := by
  have hnd : (orbPts O S i).Nodup := PermGroup.nodup_orbitTransversal _ _
  have hnd' : ((List.finRange N).filter fun z => decide (z ∈ orbPts O S i)).Nodup :=
    (List.nodup_finRange N).filter _
  have hp : ((List.finRange N).filter fun z => decide (z ∈ orbPts O S i)).Perm (orbPts O S i) :=
    (List.perm_ext_iff_of_nodup hnd' hnd).2 fun z => by simp
  rw [hp.length_eq, List.length_map]

/-- The codes of the points below `y` have at most as many words as those of the level. -/
theorem length_levelWordsUpTo_le (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (i : Fin N) {y y' : ℕ} (h : y ≤ y') :
    (levelWordsUpTo O S i y).length ≤ (levelWordsUpTo O S i y').length := by
  rw [length_levelWordsUpTo, length_levelWordsUpTo]
  refine Nat.mul_le_mul_left _ ?_
  exact ((List.take_sublist_take_left h).filter _).length_le

/-- The length of the codes of the level `i`. -/
theorem length_levelWords (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) :
    (levelWords O S i).length = N * (Keys.levelOrbit O S i).length := by
  rw [← levelWordsUpTo_end, length_levelWordsUpTo, List.take_of_length_le (by simp),
    length_filter_orbPts]

/-- **The codes of the levels below `k`**, concatenated. -/
def levelsWords (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (k : ℕ) : List ℕ :=
  ((List.finRange N).take k).flatMap (levelWords O S)

/-- One more level. -/
theorem levelsWords_succ (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) {k : ℕ}
    (hk : k < N) : levelsWords O S (k + 1) = levelsWords O S k ++ levelWords O S ⟨k, hk⟩ := by
  rw [levelsWords, levelsWords, finRange_take_succ hk, List.flatMap_append]
  simp

/-- The codes of the canonical generating set are those of the levels. -/
theorem flatten_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (h : β → List ℕ) :
    ((l.flatMap g).map h).flatten = l.flatMap fun a => ((g a).map h).flatten := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **All levels: the codes of `canonSGS`.** -/
theorem levelsWords_end (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    levelsWords O S N = ((Keys.canonSGS O S).map Keys.permCode).flatten := by
  rw [levelsWords, List.take_of_length_le (by simp), Keys.canonSGS, flatten_map_flatMap]
  rfl

/-- **The sizes of the orbits of the levels below `k`**, added. -/
def orbCount (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (k : ℕ) : ℕ :=
  (((List.finRange N).take k).map fun i => (Keys.levelOrbit O S i).length).sum

/-- One more level. -/
theorem orbCount_succ (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) {k : ℕ}
    (hk : k < N) :
    orbCount O S (k + 1) = orbCount O S k + (Keys.levelOrbit O S ⟨k, hk⟩).length := by
  rw [orbCount, orbCount, finRange_take_succ hk, List.map_append, List.sum_append]
  simp

/-- **All levels: the size of `canonSGS`.** -/
theorem orbCount_end (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    orbCount O S N = (Keys.canonSGS O S).length := by
  rw [orbCount, List.take_of_length_le (by simp), Keys.canonSGS, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Keys.sgsLevel, List.length_map, length_filter_orbPts]

/-- The orbit counts are monotone. -/
theorem orbCount_le (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) {k k' : ℕ}
    (h : k ≤ k') : orbCount O S k ≤ orbCount O S k' := by
  rw [orbCount, orbCount]
  exact ((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- The orbit counts are at most `N` per level. -/
theorem orbCount_le_mul (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (k : ℕ) :
    orbCount O S k ≤ k * N := by
  rw [orbCount]
  have h := List.sum_le_length_nsmul (((List.finRange N).take k).map
    fun i => (Keys.levelOrbit O S i).length) N (fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact length_levelOrbit_le O S i)
  rw [List.length_map, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (by simp))

/-- The length of the codes of the levels below `k`. -/
theorem length_levelsWords (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (k : ℕ) :
    (levelsWords O S k).length = N * orbCount O S k := by
  rw [levelsWords, orbCount, List.length_flatMap,
    show (fun a => (levelWords O S a).length) = (fun a => N * (Keys.levelOrbit O S a).length) from
      funext fun a => length_levelWords O S a, List.sum_map_mul_left]

/-- **The transversal element of an orbit point** is the permutation stored for its entry. -/
theorem transElt_levelOrbit_getElem (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (i : Fin N) {j : ℕ} (hj : j < (Keys.levelOrbit O S i).length) :
    PermGroup.transElt (Keys.levelGens O S i) (Keys.levelOrbit O S i)
        (Keys.levelOrbit O S i)[j].1 =
      SLP.eval (Keys.levelGens O S i) (Keys.levelOrbit O S i)[j].2 := by
  have hnd : ((Keys.levelOrbit O S i).map Prod.fst).Nodup := PermGroup.nodup_orbitTransversal _ _
  rw [PermGroup.transElt, PermGroup.transProg_of_mem hnd (List.getElem_mem hj)]

end LevelF

/-! ### `EmitLevelW`: the codes of one level -/

namespace EmitLevelW

/-- Bank register: `FindPtW.po`. -/
abbrev fPo : Fin 64 := 0
/-- Bank register: `FindPtW.yy`. -/
abbrev fYy : Fin 64 := 1
/-- Bank register: `FindPtW.idx`. -/
abbrev fIdx : Fin 64 := 2
/-- Bank register: `GreedyW.tab`. -/
abbrev gTab : Fin 64 := 16
/-- Bank register: `GreedyW.nn`. -/
abbrev gNn : Fin 64 := 17
/-- Bank register: `GreedyW.kk`. -/
abbrev gKk : Fin 64 := 18
/-- Bank register: `GreedyW.pp`. -/
abbrev gPp : Fin 64 := 19
/-- Bank register: `GreedyW.frontier`. -/
abbrev gFr : Fin 64 := 20
/-- Bank register: `GreedyW.res`. -/
abbrev gRes : Fin 64 := 21
/-- Bank register: the source of `ArrayCopy`. -/
abbrev cSrc : Fin 64 := 0
/-- Bank register: the destination of `ArrayCopy`. -/
abbrev cDst : Fin 64 := 1
/-- Bank register: the length of `ArrayCopy`. -/
abbrev cLen : Fin 64 := 2
/-- Input: the address of the table of the levels (preserved). -/
abbrev tab : Fin 64 := 40
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 64 := 41
/-- Input: the level `i` (preserved). -/
abbrev lv : Fin 64 := 42
/-- Input and output: the next cell of the block of codes. -/
abbrev op : Fin 64 := 43
/-- The frontier. -/
abbrev frontier : Fin 64 := 44
/-- The current point. -/
abbrev yv : Fin 64 := 45
/-- The address of the orbit list of the level. -/
abbrev po : Fin 64 := 46
/-- The address of the transversal permutation of the current point. -/
abbrev t : Fin 64 := 47
/-- The address of the result of the greedy search. -/
abbrev u : Fin 64 := 48
/-- Address scratch. -/
abbrev a : Fin 64 := 49
/-- Constant one. -/
abbrev one : Fin 64 := 50
/-- Constant zero. -/
abbrev zero : Fin 64 := 51
/-- The level `i + 1`. -/
abbrev k1 : Fin 64 := 52

/-- One point: its entry (`FindPtW`); if it is in the orbit, the greedy search from the level
`i + 1` at its transversal element (`GreedyW`) and the copy of the code (`ArrayCopy`). -/
def body : Code .standard 64 := ram[
  fPo ← po; fYy ← yv; ⟪FindPtW.program.rename (natBank (by norm_num))⟫;
  if fIdx = zero then [ yv ← yv ] else [
    a ← fIdx + fIdx; a ← a + fIdx; a ← po + a; t ← *a;
    gTab ← tab; gNn ← nn; gKk ← k1; gPp ← t; gFr ← frontier;
    ⟪GreedyW.program.rename (natBank (by norm_num))⟫;
    u ← gRes; frontier ← gFr;
    cSrc ← u + one; cDst ← op; cLen ← nn;
    ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
    op ← op + nn ];
  yv ← yv + one ]

/-- All points `0, …, N - 1`. -/
def loop : Code .standard 64 := .loop (.lt yv nn) body

/-- **The codes of the canonical transversal at the level in `lv`**, written from the cell in
`op`. -/
def program : Code .standard 64 := ram[
  one ← #1; zero ← #0; a ← tab + lv; po ← *a; k1 ← lv + one; yv ← #0; ⟪loop⟫ ]

/-- The instruction bound of one point. -/
def bodyTime (N : ℕ) : ℕ := FindPtW.time N + GreedyW.time N 0 + 7 * N + 24

/-- The instruction bound, for degree `N`. -/
def time (N : ℕ) : ℕ := N * (bodyTime N + 2) + 8

/-- The cells allocated, for degree `N`. -/
def alloc (N : ℕ) : ℕ := N * GreedyW.alloc N 0

/-- A register of the interface is not in the bank of the subroutines. -/
private theorem reg_ne {q : Fin 64} (hq : 40 ≤ q.val) {k : ℕ} (hk : k ≤ 40) (j : Fin k) :
    natBank (k := k) (n := 64) (by omega) j ≠ q :=
  natBank_ne _ (by omega) j

/-- The invariant after the points below `y`. -/
private structure Inv (w : ℕ) (x₀ : Data 64) (O : MembershipOracle) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (i : Fin N) (Op f y : ℕ) (z : Data 64) : Prop where
  keep : ∀ q : Fin 64, 40 ≤ q.val → q ≠ yv → q ≠ op → q ≠ frontier → q ≠ t → q ≠ u → q ≠ a →
    z.regs q = x₀.regs q
  y_le : y ≤ N
  op_eq : z.regs op = Op + (levelWordsUpTo O S i y).length
  words : ∀ c < (levelWordsUpTo O S i y).length,
    z.mem (Op + c) = (levelWordsUpTo O S i y).getD c 0
  low : ∀ c < Op, z.mem c = x₀.mem c
  mid : ∀ c, Op + (levelWords O S i).length ≤ c → c < f → z.mem c = x₀.mem c
  lo : f ≤ z.regs frontier
  hi : z.regs frontier ≤ f + y * GreedyW.alloc N 0

set_option maxHeartbeats 1600000 in
private theorem body_step {w : ℕ} {x₀ : Data 64} {O : MembershipOracle} {N f T B Op Po : ℕ}
    {S : List (Equiv.Perm (Fin N))} {i : Fin N} (htab : x₀.regs tab = T) (hnn : x₀.regs nn = N)
    (hk1 : x₀.regs k1 = (i : ℕ) + 1) (hpo : x₀.regs po = Po) (hone : x₀.regs one = 1)
    (hzero : x₀.regs zero = 0)
    (hT : LevelTabAt w x₀.mem T O S B) (hPo : Po = x₀.mem (T + i)) (hB : B ≤ Op)
    (hOp : Op + (levelWords O S i).length ≤ f) (hfit : Fits w (f + alloc N)) (z : Data 64)
    (hz : Inv w x₀ O S i Op f (z.regs yv) z) (hlt : z.regs yv < N) :
    ∃ z', ExecWithin w body z z' (bodyTime N) ∧ Inv w x₀ O S i Op f (z.regs yv + 1) z' ∧
      z'.regs yv = z.regs yv + 1 := by
  obtain ⟨y, hy⟩ : ∃ y, z.regs yv = y := ⟨_, rfl⟩
  rw [hy] at hz hlt ⊢
  obtain ⟨hkeep, -, hop, hwords, hlow, hmid, hlo, hhi⟩ := hz
  have kp : ∀ q : Fin 64, 40 ≤ q.val → q ≠ yv → q ≠ op → q ≠ frontier → q ≠ t → q ≠ u →
      q ≠ a → z.regs q = x₀.regs q := hkeep
  have ztab : z.regs tab = T := by
    rw [kp tab (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), htab]
  have znn : z.regs nn = N := by
    rw [kp nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hnn]
  have zk1 : z.regs k1 = (i : ℕ) + 1 := by
    rw [kp k1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk1]
  have zpo : z.regs po = Po := by
    rw [kp po (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpo]
  have zone : z.regs one = 1 := by
    rw [kp one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  have zzero : z.regs zero = 0 := by
    rw [kp zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hzero]
  obtain ⟨F, hF⟩ : ∃ v, z.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  have hTB := hT.1
  have hB' : ∀ c < B, z.mem c = x₀.mem c := fun c hc => hlow c (by omega)
  have hTz : LevelTabAt w z.mem T O S B := hT.mono_mem hB'
  have hOz : OrbitListAt w z.mem Po (Keys.levelGens O S i) (Keys.levelOrbit O S i) B := by
    rw [hPo, ← hB' (T + i) (by have := i.2; omega)]
    exact hTz.2 i
  have hOf := hOz.1
  have hBf : Fits w B := hfit.of_le (by unfold alloc; omega)
  have hyA : y * GreedyW.alloc N 0 + GreedyW.alloc N 0 ≤ N * GreedyW.alloc N 0 := by
    have := Nat.mul_le_mul_right (GreedyW.alloc N 0) hlt
    rwa [Nat.succ_mul] at this
  have f1 : Fits w (y + 1) := hfit.of_le (by unfold alloc; omega)
  unfold body
  wram_exec [zpo, hy]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 64, 40 ≤ q.val → x₁.regs q = z.regs q := by
    intro q hq
    have n₁ : q ≠ fPo := fun h => by subst h; simp at hq
    have n₂ : q ≠ fYy := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  wram_call (FindPtW.exec_rename (natBank (k := 16) (n := 64) (by norm_num)) (natBank_injective _)
      x₁ (S := Keys.levelGens O S i) (L := Keys.levelOrbit O S i) (f := B) (Y := y)
      (by show OrbitListAt w x₁.mem (x₁.regs fPo) _ _ B; rw [em₁]; subst hx₁; wram_simp
          exact hOz)
      (by show x₁.regs fYy = y; subst hx₁; wram_simp) hBf)
    with y₂ ⟨hfound, hm₂, -, -, hout₂⟩
  have hfound' : FindPtW.Found (Keys.levelOrbit O S i) y (Keys.levelOrbit O S i).length
      (y₂.regs fIdx) := hfound
  have k₂ : ∀ q : Fin 64, 40 ≤ q.val → y₂.regs q = z.regs q :=
    fun q hq => by rw [hout₂ q (reg_ne hq (by norm_num)), g₁ q hq]
  have em₂ : y₂.mem = z.mem := by rw [hm₂, em₁]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide), zzero]
  have y₂yv : y₂.regs yv = y := by rw [k₂ yv (by decide), hy]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), zone]
  have y₂po : y₂.regs po = Po := by rw [k₂ po (by decide), zpo]
  have y₂tab : y₂.regs tab = T := by rw [k₂ tab (by decide), ztab]
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by decide), znn]
  have y₂k1 : y₂.regs k1 = (i : ℕ) + 1 := by rw [k₂ k1 (by decide), zk1]
  have y₂fr : y₂.regs frontier = F := by rw [k₂ frontier (by decide), hF]
  have hFT : FindPtW.time (Keys.levelOrbit O S i).length ≤ FindPtW.time N := by
    have := length_levelOrbit_le O S i
    unfold FindPtW.time; omega
  rcases hfound' with ⟨h0, hne⟩ | ⟨j, hj, -, hidx, hjy⟩
  · -- `y` is not in the orbit
    have hnot : (⟨y, hlt⟩ : Fin N) ∉ orbPts O S i := by
      intro hm
      obtain ⟨e, he, hey⟩ := List.mem_map.1 hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact hne k hk hk (by rw [hey])
    have hW := levelWordsUpTo_succ_not_mem O S i hlt hnot
    wram_exec [h0, y₂zero, y₂yv, y₂one]
    refine ⟨?_, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by omega, ?_, fun c hc => ?_,
      fun c hc => ?_, fun c h₁ h₂ => ?_, ?_, ?_⟩, by wram_simp [y₂yv]⟩
    · unfold bodyTime; omega
    · wram_simp; rw [k₂ q hq]; exact kp q hq h₁ h₂ h₃ h₄ h₅ h₆
    · wram_simp; rw [k₂ op (by decide), hop, hW]
    · rw [hW] at hc
      wram_simp; rw [em₂, hwords c hc, hW]
    · wram_simp; rw [em₂, hlow c hc]
    · wram_simp; rw [em₂, hmid c h₁ h₂]
    · wram_simp; rw [k₂ frontier (by decide), hF]; exact hlo
    · wram_simp; rw [k₂ frontier (by decide), hF, Nat.succ_mul]; omega
  · -- `y` is the point of the entry `j`
    have hjy' : (Keys.levelOrbit O S i)[j].1 = ⟨y, hlt⟩ := Fin.ext hjy
    have hmem : (⟨y, hlt⟩ : Fin N) ∈ orbPts O S i :=
      List.mem_map.2 ⟨_, List.getElem_mem hj, hjy'⟩
    have hW := levelWordsUpTo_succ_mem O S i hlt hmem
    have hWle := length_levelWordsUpTo_le O S i (show y + 1 ≤ N by omega)
    rw [levelWordsUpTo_end, hW, List.length_append, Keys.length_permCode] at hWle
    obtain ⟨-, -, hperm⟩ := hOz.2.2 j hj
    have hidx0 : ¬(j + 1 = 0) := by omega
    have haddr : Po + (j + 1 + (j + 1) + (j + 1)) = Po + 3 + 3 * j := by omega
    have hperm' : PermAt w z.mem (z.mem (Po + (j + 1 + (j + 1) + (j + 1))))
        (PermGroup.transElt (Keys.levelGens O S i) (Keys.levelOrbit O S i) ⟨y, hlt⟩) B := by
      rw [haddr, ← hjy', transElt_levelOrbit_getElem O S i hj]
      exact hperm
    obtain ⟨Pt, hPt⟩ : ∃ v, z.mem (Po + (j + 1 + (j + 1) + (j + 1))) = v := ⟨_, rfl⟩
    rw [hPt] at hperm'
    have hPtB := hperm'.1
    have f2 : Fits w (j + 1 + (j + 1)) := hBf.of_le (by omega)
    have f3 : Fits w (j + 1 + (j + 1) + (j + 1)) := hBf.of_le (by omega)
    have f4 : Fits w (Po + (j + 1 + (j + 1) + (j + 1))) := hBf.of_le (by omega)
    have hGA := GreedyW.alloc_le_zero N ((i : ℕ) + 1)
    have f5 : Fits w (F + GreedyW.alloc N ((i : ℕ) + 1)) := hfit.of_le (by unfold alloc; omega)
    wram_exec [hidx, y₂zero, hidx0, y₂po, em₂, hPt, y₂tab, y₂nn, y₂k1, y₂fr]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = z.mem := by subst hx₃; rw [← em₂]; rfl
    have g₃ : ∀ q : Fin 64, 40 ≤ q.val → q ≠ a → q ≠ t → x₃.regs q = y₂.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ gTab := fun h => by subst h; simp at hq
      have n₂ : q ≠ gNn := fun h => by subst h; simp at hq
      have n₃ : q ≠ gKk := fun h => by subst h; simp at hq
      have n₄ : q ≠ gPp := fun h => by subst h; simp at hq
      have n₅ : q ≠ gFr := fun h => by subst h; simp at hq
      subst hx₃; wram_simp
    wram_call (GreedyW.exec_rename (natBank (k := 40) (n := 64) (by norm_num))
        (natBank_injective _) x₃ (O := O) (N := N) (k := (i : ℕ) + 1) (f := F) (Pp := Pt) (T := T)
        (S := S) (π₀ := PermGroup.transElt (Keys.levelGens O S i) (Keys.levelOrbit O S i)
          ⟨y, hlt⟩)
        (by show x₃.regs gFr = F; subst hx₃; wram_simp [y₂fr])
        (by show x₃.regs gTab = T; subst hx₃; wram_simp [y₂tab])
        (by show x₃.regs gNn = N; subst hx₃; wram_simp [y₂nn])
        (by show x₃.regs gKk = (i : ℕ) + 1; subst hx₃; wram_simp [y₂k1])
        (by show x₃.regs gPp = Pt; subst hx₃; wram_simp [y₂po, em₂, hPt])
        (by rw [em₃]; exact hTz.mono (by omega))
        (by rw [em₃]; exact hperm'.mono (by omega)) (by omega) f5)
      with y₄ ⟨hπ₄, hcur₄, hlo₄, hhi₄, hmem₄, -, -, -, -, hout₄⟩
    obtain ⟨U, hU⟩ : ∃ v, y₄.regs gRes = v := ⟨_, rfl⟩
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs gFr = v := ⟨_, rfl⟩
    have hπ₄' : PermAt w y₄.mem U (Keys.canonRep O S i ⟨y, hlt⟩) F₄ := by
      rw [← hU, ← hF₄]; exact hπ₄
    have hcur₄' : U = Pt ∨ F ≤ U := by rw [← hU]; exact hcur₄
    have hlo₄' : F ≤ F₄ := by rw [← hF₄]; exact hlo₄
    have hhi₄' : F₄ ≤ F + GreedyW.alloc N ((i : ℕ) + 1) := by rw [← hF₄]; exact hhi₄
    have k₄ : ∀ q : Fin 64, 40 ≤ q.val → y₄.regs q = x₃.regs q :=
      fun q hq => hout₄ q (reg_ne hq (le_refl 40))
    have y₄op : y₄.regs op = Op + (levelWordsUpTo O S i y).length := by
      rw [k₄ op (by decide), g₃ op (by decide) (by decide) (by decide), k₂ op (by decide), hop]
    have y₄one : y₄.regs one = 1 := by
      rw [k₄ one (by decide), g₃ one (by decide) (by decide) (by decide), k₂ one (by decide),
        zone]
    have y₄nn : y₄.regs nn = N := by
      rw [k₄ nn (by decide), g₃ nn (by decide) (by decide) (by decide), k₂ nn (by decide), znn]
    have hUf := hπ₄'.1
    have hdisj : U + 1 + N ≤ Op + (levelWordsUpTo O S i y).length ∨
        Op + (levelWordsUpTo O S i y).length + N ≤ U + 1 := by
      rcases hcur₄' with rfl | hU'
      · left; omega
      · right; omega
    have f6 : Fits w (U + 1 + N) := hfit.of_le (by unfold alloc; omega)
    have f7 : Fits w (Op + (levelWordsUpTo O S i y).length + N) := hfit.of_le (by
      unfold alloc; omega)
    have f8 : Fits w (U + 1) := hfit.of_le (by unfold alloc; omega)
    have f9 : Fits w 1 := hfit.of_le (by unfold alloc; omega)
    wram_exec [hU, hF₄, y₄op, y₄one, y₄nn]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
    have g₅ : ∀ q : Fin 64, 40 ≤ q.val → q ≠ u → q ≠ frontier → x₅.regs q = y₄.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ cSrc := fun h => by subst h; simp at hq
      have n₂ : q ≠ cDst := fun h => by subst h; simp at hq
      have n₃ : q ≠ cLen := fun h => by subst h; simp at hq
      subst hx₅; wram_simp
    wram_call (wordCopy_exec (r := 64) (by norm_num) x₅ (s := U + 1)
        (d := Op + (levelWordsUpTo O S i y).length) (k := N)
        (by subst hx₅; wram_simp [y₄one]) (by subst hx₅; wram_simp [y₄op])
        (by subst hx₅; wram_simp [y₄nn]) f9 f6 f7 hdisj)
      with y₆ ⟨hm₆, hk₆⟩
    have y₆op : y₆.regs op = Op + (levelWordsUpTo O S i y).length := by
      rw [hk₆ op (by decide), g₅ op (by decide) (by decide) (by decide), y₄op]
    have y₆nn : y₆.regs nn = N := by
      rw [hk₆ nn (by decide), g₅ nn (by decide) (by decide) (by decide), y₄nn]
    have y₆one : y₆.regs one = 1 := by
      rw [hk₆ one (by decide), g₅ one (by decide) (by decide) (by decide), y₄one]
    have y₆yv : y₆.regs yv = y := by
      rw [hk₆ yv (by decide), g₅ yv (by decide) (by decide) (by decide), k₄ yv (by decide),
        g₃ yv (by decide) (by decide) (by decide), y₂yv]
    have y₆fr : y₆.regs frontier = F₄ := by
      rw [hk₆ frontier (by decide)]
      subst hx₅; wram_simp [hF₄]
    -- memory below `F` before the copy is that of `z`
    have hm₄ : ∀ c < F, y₄.mem c = z.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
    have f10 : Fits w (Op + (levelWordsUpTo O S i y).length + N) := f7
    wram_exec [y₆op, y₆nn, y₆one, y₆yv]
    refine ⟨?_, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by omega, ?_, fun c hc => ?_,
      fun c hc => ?_, fun c h₁ h₂ => ?_, ?_, ?_⟩, by wram_simp [y₆yv]⟩
    · unfold bodyTime
      have := GreedyW.time_le_zero N ((i : ℕ) + 1)
      have hL := length_levelOrbit_le O S i
      have : FindPtW.time (Keys.levelOrbit O S i).length ≤ FindPtW.time N := by
        unfold FindPtW.time; omega
      omega
    · wram_simp
      rw [hk₆ q (by omega), g₅ q hq h₅ h₃, k₄ q hq, g₃ q hq h₆ h₄, k₂ q hq]
      exact kp q hq h₁ h₂ h₃ h₄ h₅ h₆
    · wram_simp [y₆op]
      rw [hW, List.length_append, Keys.length_permCode]; omega
    · rw [hW, List.length_append, Keys.length_permCode] at hc
      wram_simp
      rw [hm₆, em₅]
      by_cases hcs : c < (levelWordsUpTo O S i y).length
      · rw [ArrayCopy.copyPrefix_outside (by omega), hm₄ _ (by omega), hwords c hcs, hW,
          getD_append_left' hcs]
      · have e : Op + c = Op + (levelWordsUpTo O S i y).length +
            (c - (levelWordsUpTo O S i y).length) := by omega
        rw [e, ArrayCopy.copyPrefix_read (by omega), hW, getD_append_right' (by omega)]
        have hcN : c - (levelWordsUpTo O S i y).length < N := by omega
        have hentry := hπ₄'.2.2 ⟨c - (levelWordsUpTo O S i y).length, hcN⟩
        rw [hentry, List.getD_eq_getElem _ _ (by simp; exact hcN), Keys.getElem_permCode]
    · wram_simp
      rw [hm₆, em₅, ArrayCopy.copyPrefix_outside (by omega), hm₄ _ (by omega), hlow c hc]
    · wram_simp
      rw [hm₆, em₅, ArrayCopy.copyPrefix_outside (by omega), hm₄ _ (by omega), hmid c h₁ h₂]
    · wram_simp [y₆fr]; omega
    · wram_simp [y₆fr]
      rw [Nat.succ_mul]
      omega

/-- **The codes of one level on the word RAM.** With the table of the levels of `⟨S⟩` at `tab`
(`LevelTabAt` below `B`), a level `i < N` in `lv`, `N` in `nn`, the next cell `Op ≥ B` of the block
in `op`, a block `[Op, Op + |levelWords O S i|)` below the frontier `f`, and `f + alloc N` fitting a
word, the program writes `levelWords O S i` from `Op`, leaves `Op + |levelWords O S i|` in `op`, and
allocates at most `alloc N` cells above `f`, within `time N` instructions. It writes no other cell
below `f`; the registers `tab`, `nn`, `lv` are unchanged. -/
theorem exec {w : ℕ} (x : Data 64) {O : MembershipOracle} {N f T B Op i : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hi : i < N) (hf : x.regs frontier = f)
    (htab : x.regs tab = T) (hnn : x.regs nn = N) (hlv : x.regs lv = i) (hop : x.regs op = Op)
    (hT : LevelTabAt w x.mem T O S B) (hB : B ≤ Op)
    (hOp : Op + (levelWords O S ⟨i, hi⟩).length ≤ f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      y.regs op = Op + (levelWords O S ⟨i, hi⟩).length ∧
      (∀ c < (levelWords O S ⟨i, hi⟩).length,
        y.mem (Op + c) = (levelWords O S ⟨i, hi⟩).getD c 0) ∧
      (∀ c < Op, y.mem c = x.mem c) ∧
      (∀ c, Op + (levelWords O S ⟨i, hi⟩).length ≤ c → c < f → y.mem c = x.mem c) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧
      y.regs tab = T ∧ y.regs nn = N ∧ y.regs lv = i := by
  have hTB := hT.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (T + i) := hfit.of_le (by omega)
  have f3 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [htab, hlv]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀yv : x₀.regs yv = 0 := by subst hx₀; wram_simp
  have x₀tab : x₀.regs tab = T := by subst hx₀; wram_simp [htab]
  have x₀nn : x₀.regs nn = N := by subst hx₀; wram_simp [hnn]
  have x₀lv : x₀.regs lv = i := by subst hx₀; wram_simp [hlv]
  have x₀k1 : x₀.regs k1 = i + 1 := by subst hx₀; wram_simp [hlv]
  have x₀po : x₀.regs po = x.mem (T + i) := by subst hx₀; wram_simp [htab, hlv]
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have x₀op : x₀.regs op = Op := by subst hx₀; wram_simp [hop]
  have x₀fr : x₀.regs frontier = f := by subst hx₀; wram_simp [hf]
  have hT₀ : LevelTabAt w x₀.mem T O S B := by rw [em₀]; exact hT
  have hI : Inv w x₀ O S ⟨i, hi⟩ Op f (x₀.regs yv) x₀ := by
    rw [x₀yv]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, Nat.zero_le _, ?_, fun c hc => ?_, fun _ _ => rfl,
      fun _ _ _ => rfl, by rw [x₀fr], by rw [x₀fr]; simp⟩
    · rw [x₀op, levelWordsUpTo_zero]; rfl
    · rw [levelWordsUpTo_zero] at hc; simp at hc
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := yv) (limit := nn) (N := N)
    (T := bodyTime N) (body := body) (Inv w x₀ O S ⟨i, hi⟩ Op f)
    (fun z hz => by
      rw [hz.keep nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x₀nn])
    (fun z hz hlt => body_step x₀tab x₀nn x₀k1 x₀po x₀one x₀zero hT₀ (by rw [em₀]) hB hOp hfit
      z hz hlt) (by omega) hI
  rw [x₀yv, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨hkeep, -, hop', hwords, hlow, hmid, hlo, hhi⟩ := hzI
  rw [levelWordsUpTo_end] at hop' hwords
  refine ⟨by unfold time; omega, hop', hwords, fun c hc => by rw [hlow c hc, em₀],
    fun c h₁ h₂ => by rw [hmid c h₁ h₂, em₀], hlo, by unfold alloc; exact hhi, ?_, ?_, ?_⟩
  · rw [hkeep tab (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₀tab]
  · rw [hkeep nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₀nn]
  · rw [hkeep lv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x₀lv]

/-- **The codes of one level on renamed registers.** `EmitLevelW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 64 → Fin r) (hg : g.Injective) (x : Data r)
    {O : MembershipOracle} {N f T B Op i : ℕ} {S : List (Equiv.Perm (Fin N))} (hi : i < N)
    (hf : x.regs (g frontier) = f) (htab : x.regs (g tab) = T) (hnn : x.regs (g nn) = N)
    (hlv : x.regs (g lv) = i) (hop : x.regs (g op) = Op) (hT : LevelTabAt w x.mem T O S B)
    (hB : B ≤ Op) (hOp : Op + (levelWords O S ⟨i, hi⟩).length ≤ f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      y.regs (g op) = Op + (levelWords O S ⟨i, hi⟩).length ∧
      (∀ c < (levelWords O S ⟨i, hi⟩).length,
        y.mem (Op + c) = (levelWords O S ⟨i, hi⟩).getD c 0) ∧
      (∀ c < Op, y.mem c = x.mem c) ∧
      (∀ c, Op + (levelWords O S ⟨i, hi⟩).length ≤ c → c < f → y.mem c = x.mem c) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N ∧
      y.regs (g tab) = T ∧ y.regs (g nn) = N ∧ y.regs (g lv) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hi hf htab hnn hlv hop hT hB hOp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end EmitLevelW

end ShortestVectorLIP.WordRAM.SW19W
