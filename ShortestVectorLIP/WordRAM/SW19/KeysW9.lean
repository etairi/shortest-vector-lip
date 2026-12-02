import ShortestVectorLIP.WordRAM.SW19.KeysW8

/-!
# [SW19] on the word RAM: the serialization of stored objects (M9, W2, part 9)

`SerW C` computes `ser O X` of stage F2 (`Algorithm/SW19/KeysSer.lean`) exactly, for every stored
hereditarily finite object `X` (`HFObjAt`), on the generic explicit-stack driver
(`WordRAM/Machine/GDriver.lean`) with the transitions of `WordRAM/SW19/KeysW8.lean`; `O` is the
oracle of the membership code `C`, and by `ser_oracle_indep` the output is `ser O' X` for every
membership oracle `O'` (`exec_any`). It proves no numbered statement of [SW19] or of the paper.

## The program

`SerW.program C` (`14 + SerTrans.rT C` registers, those of the driver): the empty word list (the
default answer of the machine) at the frontier `f`, the initial configuration (the request `X` in
`ptr`, the fuel `f`, the empty stack), then the driver. The fuel suffices because the depth of an
object stored below `f` is at most `f` (`depth_le_of_hfObjAt`).

## Costs

The executed call tree has at most `n = Keys.objSize X` nodes (`SerCo.execNodes_le`), and every
executed transition costs at most `transBound C N n` instructions (`start_le`, `resume_le`; the
serializations of the entries have at most `serBound N n = (N³ + N + 3) n` words,
`length_ser_le`). So `time C N n = 2 n (transBound C N n + 34) + 18` and
`alloc C N n = 2 n (transBound C N n + 3) + 1`.

## Main results

* `SerW.exec`: the output is `WordListAt` of `ser O X`;
* `SerW.exec_any`: the same output is `ser O' X` for every membership oracle `O'`;
* monotonicity of the bounds in the size (`time_mono`, `alloc_mono`), and the monotonicity of
  `CosetKeyW.time` and `CosetKeyW.alloc` in the number of generators.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19 RadicalRemovalW

/-! ### Monotonicity in the number of generators -/

section Mono

variable {O : MembershipOracle}

/-- `PStabW.time` is monotone in the number of generators. -/
theorem pstab_time_mono_s (C : MembershipCode O) (N np : ℕ) {s s' : ℕ} (h : s ≤ s') :
    PStabW.time C N s np ≤ PStabW.time C N s' np := by
  unfold PStabW.time PStabW.stepTime PStabInitW.time
  have h1 := OrderW.prune_time_mono C N h
  have hW : PStabW.wordBound N s np ≤ PStabW.wordBound N s' np := by
    unfold PStabW.wordBound; omega
  have h2 := PStabStepW.time_mono C N (le_refl (N * N)) hW
  have : np * (PStabStepW.time C N (N * N) (PStabW.wordBound N s np) + 14 + 2) ≤
      np * (PStabStepW.time C N (N * N) (PStabW.wordBound N s' np) + 14 + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- `PStabW.alloc` is monotone in the number of generators. -/
theorem pstab_alloc_mono_s (C : MembershipCode O) (N np : ℕ) {s s' : ℕ} (h : s ≤ s') :
    PStabW.alloc C N s np ≤ PStabW.alloc C N s' np := by
  unfold PStabW.alloc PStabInitW.alloc
  have h1 := OrderW.prune_alloc_mono C N h
  have hW : PStabW.wordBound N s np ≤ PStabW.wordBound N s' np := by
    unfold PStabW.wordBound; omega
  have h2 := PStabStepW.alloc_mono C N (le_refl (N * N)) hW
  have : np * PStabStepW.alloc C N (N * N) (PStabW.wordBound N s np) ≤
      np * PStabStepW.alloc C N (N * N) (PStabW.wordBound N s' np) := Nat.mul_le_mul_left _ h2
  omega

/-- `LevelsW.time` is monotone in the number of generators. -/
theorem levels_time_mono_s (C : MembershipCode O) (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    LevelsW.time C N s ≤ LevelsW.time C N s' := by
  unfold LevelsW.time LevelsW.stepTime
  have := pstab_time_mono_s C N N h
  have : N * (PStabW.time C N s N + OrbitTransversalW.time N (N * N) + 23 + 2) ≤
      N * (PStabW.time C N s' N + OrbitTransversalW.time N (N * N) + 23 + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- `LevelsW.alloc` is monotone in the number of generators. -/
theorem levels_alloc_mono_s (C : MembershipCode O) (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    LevelsW.alloc C N s ≤ LevelsW.alloc C N s' := by
  unfold LevelsW.alloc LevelsW.stepAlloc
  have := pstab_alloc_mono_s C N N h
  have : N * (PStabW.alloc C N s N + OrbitTransversalW.alloc N + 2) ≤
      N * (PStabW.alloc C N s' N + OrbitTransversalW.alloc N + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- `CosetKeyW.time` is monotone in the number of generators. -/
theorem cosetKey_time_mono_s (C : MembershipCode O) (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    CosetKeyW.time C N s ≤ CosetKeyW.time C N s' := by
  unfold CosetKeyW.time
  have := levels_time_mono_s C N h
  omega

/-- `CosetKeyW.alloc` is monotone in the number of generators. -/
theorem cosetKey_alloc_mono_s (C : MembershipCode O) (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    CosetKeyW.alloc C N s ≤ CosetKeyW.alloc C N s' := by
  unfold CosetKeyW.alloc
  have := levels_alloc_mono_s C N h
  omega

end Mono

namespace SerW

variable {O : MembershipOracle}

/-! ### The transition code -/

/-- **The transitions of the serialization** as a `GTransitionCode` of the coroutine
`SerCo.co O N`. -/
def trans (C : MembershipCode O) (N : ℕ) : GTransitionCode (serRep N) (SerCo.co O N) where
  ArgAt := hfObjRep N
  StateAt := stateRep N
  r := SerTrans.rT C
  startCode := SerTrans.startCode C
  resumeCode := SerTrans.resumeCode C
  pa := SerTrans.pa
  pb := SerTrans.pb
  env := SerTrans.env
  beta := SerTrans.beta
  half := SerTrans.half
  frontier := SerTrans.frontier
  res := SerTrans.res
  roles_nodup := by simp [SerTrans.pa, SerTrans.pb, SerTrans.env, SerTrans.beta, SerTrans.half,
    SerTrans.frontier, SerTrans.res]
  startTime := fun _ X => SerTrans.startTime C X
  resumeTime := fun _ s a => SerTrans.resumeTime s a
  exec_start := fun {_} x {_} {_} hw hbeta hhalf hf _ harg hfit =>
    SerTrans.start_exec C hw x hbeta hhalf hf harg hfit
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf _ hst hans hfit =>
    SerTrans.resume_exec C hw x hbeta hhalf hf hst hans hfit

/-- **One fixed program**: the code part of the transitions does not depend on `N`. -/
theorem codeData_trans (C : MembershipCode O) (N N' : ℕ) :
    (trans C N).codeData = (trans C N').codeData :=
  rfl

/-! ### The program -/

/-- **The serialization**: the default answer and the initial configuration, then the driver
(whose code does not depend on the degree, `codeData_trans`). -/
def program (C : MembershipCode O) : Code .standard (14 + SerTrans.rT C) := ram[
  GMachineDriver.zero ← #0; GMachineDriver.one ← #1;
  GMachineDriver.sp ← GMachineDriver.zero; GMachineDriver.tag ← GMachineDriver.zero;
  GMachineDriver.fuel ← GMachineDriver.frontier; GMachineDriver.pnone ← GMachineDriver.frontier;
  *GMachineDriver.pnone ← GMachineDriver.zero;
  GMachineDriver.frontier ← GMachineDriver.frontier + GMachineDriver.one;
  ⟪GMachineDriver.program (trans C 0)⟫ ]

/-- The driver code is the same for every degree. -/
theorem driver_eq (C : MembershipCode O) (N : ℕ) :
    GMachineDriver.program (trans C N) = GMachineDriver.program (trans C 0) :=
  rfl

/-! ### The bounds -/

/-- The words of the serialization of an object of size at most `n` (`length_ser_le`). -/
def serBound (N n : ℕ) : ℕ := (N * N * N + N + 3) * n

/-- The bound on a start transition. -/
def startBound (C : MembershipCode O) (N n : ℕ) : ℕ :=
  CosetKeyW.time C N n + CosetKeyW.alloc C N n + ConcatW.time 1 (SerTrans.keyBound N) +
    ConcatW.alloc (SerTrans.keyBound N) + 40

/-- The bound on a resume transition. -/
def resumeBound (N n : ℕ) : ℕ :=
  8 * n + ConcatW.time n (serBound N n) + SortDedupW.time n (serBound N n) +
    SortDedupW.alloc n + ConcatW.alloc (serBound N n) + 60

/-- **The bound on every executed transition**, for objects of size at most `n`. -/
def transBound (C : MembershipCode O) (N n : ℕ) : ℕ := startBound C N n + resumeBound N n

/-- **The instruction bound** of the serialization of an object of size `n` and degree `N`. -/
def time (C : MembershipCode O) (N n : ℕ) : ℕ := 2 * n * (transBound C N n + 34) + 18

/-- **The cells allocated** by the serialization of an object of size `n` and degree `N`. -/
def alloc (C : MembershipCode O) (N n : ℕ) : ℕ := 2 * n * (transBound C N n + 3) + 1

/-- `SortDedupW.alloc` is monotone. -/
theorem sortDedup_alloc_mono {n n' : ℕ} (h : n ≤ n') :
    SortDedupW.alloc n ≤ SortDedupW.alloc n' := by
  unfold SortDedupW.alloc
  have : n * (n + 2) ≤ n' * (n' + 2) := Nat.mul_le_mul h (by omega)
  omega

/-- `transBound` is monotone in the size. -/
theorem transBound_mono (C : MembershipCode O) (N : ℕ) {n n' : ℕ} (h : n ≤ n') :
    transBound C N n ≤ transBound C N n' := by
  unfold transBound startBound resumeBound
  have h1 := cosetKey_time_mono_s C N h
  have h2 := cosetKey_alloc_mono_s C N h
  have hs : serBound N n ≤ serBound N n' := Nat.mul_le_mul_left _ h
  have h3 := ConcatW.time_mono h hs
  have h4 := SortDedupW.time_mono h hs
  have h5 := sortDedup_alloc_mono h
  have h6 : ConcatW.alloc (serBound N n) ≤ ConcatW.alloc (serBound N n') := by
    unfold ConcatW.alloc; omega
  omega

/-- `time` is monotone in the size. -/
theorem time_mono (C : MembershipCode O) (N : ℕ) {n n' : ℕ} (h : n ≤ n') :
    time C N n ≤ time C N n' := by
  unfold time
  have := transBound_mono C N h
  have : 2 * n * (transBound C N n + 34) ≤ 2 * n' * (transBound C N n' + 34) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `alloc` is monotone in the size. -/
theorem alloc_mono (C : MembershipCode O) (N : ℕ) {n n' : ℕ} (h : n ≤ n') :
    alloc C N n ≤ alloc C N n' := by
  unfold alloc
  have := transBound_mono C N h
  have : 2 * n * (transBound C N n + 3) ≤ 2 * n' * (transBound C N n' + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ### The executed transitions -/

section Bounds

variable {N : ℕ}

/-- A node with entries is larger than the sum of the sizes of its entries. -/
theorem sum_objSize_children {Y : HFObj N} (h : 0 < (SerCo.children Y).length) :
    ((SerCo.children Y).map Keys.objSize).sum + 1 = Keys.objSize Y := by
  cases Y with
  | vertex v => simp [SerCo.children] at h
  | coset ρ S => simp [SerCo.children] at h
  | tuple l => rw [Keys.objSize, Keys.objListSize_eq_sum]; rfl
  | set l => rw [Keys.objSize, Keys.objListSize_eq_sum]; rfl

/-- The number of entries is at most the sum of their sizes. -/
theorem length_le_sum_objSize (l : List (HFObj N)) : l.length ≤ (l.map Keys.objSize).sum := by
  induction l with
  | nil => simp
  | cons Y l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := Keys.one_le_objSize Y
    omega

/-- The serializations of the entries have at most `serBound` words in all. -/
theorem sum_length_ser_children (O : MembershipOracle) (Y : HFObj N)
    (h : 0 < (SerCo.children Y).length) :
    ((SerCo.children Y).map fun c => (ser O c).length).sum ≤ serBound N (Keys.objSize Y) := by
  have hs := sum_objSize_children h
  have hle : ((SerCo.children Y).map fun c => (ser O c).length).sum ≤
      ((SerCo.children Y).map fun c => (N * N * N + N + 3) * Keys.objSize c).sum :=
    List.sum_le_sum fun c _ => length_ser_le O c
  rw [List.sum_map_mul_left] at hle
  unfold serBound
  have : (N * N * N + N + 3) * ((SerCo.children Y).map Keys.objSize).sum ≤
      (N * N * N + N + 3) * Keys.objSize Y := Nat.mul_le_mul_left _ (by omega)
  omega

end Bounds

/-- **Executed start transitions** cost at most `startBound`. -/
theorem start_le (C : MembershipCode O) {N : ℕ} {X Y : HFObj N} (h : SerCo.Sub Y X) :
    SerTrans.startTime C Y ≤ startBound C N (Keys.objSize X) := by
  have hY := h.objSize_le
  cases Y with
  | coset ρ S =>
    have hS : S.length ≤ Keys.objSize X := by simp only [Keys.objSize] at hY; omega
    show CosetKeyW.time C N S.length + CosetKeyW.alloc C N S.length +
      ConcatW.time 1 (SerTrans.keyBound N) + ConcatW.alloc (SerTrans.keyBound N) + 40 ≤ _
    unfold startBound
    have := cosetKey_time_mono_s C N hS
    have := cosetKey_alloc_mono_s C N hS
    omega
  | vertex v => show 30 ≤ _; unfold startBound; omega
  | tuple l => show 30 ≤ _; unfold startBound; omega
  | set l => show 30 ≤ _; unfold startBound; omega

/-- **Executed resume transitions** cost at most `resumeBound`. -/
theorem resume_le (O : MembershipOracle) {N : ℕ} {X Y : HFObj N} (h : SerCo.Sub Y X) {j : ℕ}
    (hj : j < (SerCo.children Y).length) :
    SerTrans.resumeTime (Y, j, ((SerCo.children Y).take j).map (ser O))
        (ser O (SerCo.children Y)[j]) ≤ resumeBound N (Keys.objSize X) := by
  have hY := h.objSize_le
  have hpos : 0 < (SerCo.children Y).length := by omega
  have hs := sum_objSize_children hpos
  have hlen := length_le_sum_objSize (SerCo.children Y)
  have hW := sum_length_ser_children O Y hpos
  set n := Keys.objSize X
  have hacc : (((SerCo.children Y).take j).map (ser O)).length = j := by simp; omega
  have hn : j + 1 ≤ n := by omega
  have hans : SerTrans.ansWords (((SerCo.children Y).take j).map (ser O))
      (ser O (SerCo.children Y)[j]) ≤ serBound N n := by
    unfold SerTrans.ansWords
    have e : ((SerCo.children Y).take j).map (ser O) ++ [ser O (SerCo.children Y)[j]] =
        ((SerCo.children Y).take (j + 1)).map (ser O) := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]; rfl
    rw [e, List.map_map]
    have hpre : (((SerCo.children Y).take (j + 1)).map (List.length ∘ ser O)).sum ≤
        ((SerCo.children Y).map fun c => (ser O c).length).sum := by
      conv_rhs => rw [← List.take_append_drop (j + 1) (SerCo.children Y)]
      rw [List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    have hYn : serBound N (Keys.objSize Y) ≤ serBound N n := Nat.mul_le_mul_left _ hY
    exact hpre.trans (hW.trans hYn)
  unfold SerTrans.resumeTime resumeBound
  simp only
  rw [hacc]
  have h1 := ConcatW.time_mono hn hans
  have h2 := SortDedupW.time_mono hn hans
  have h3 := sortDedup_alloc_mono hn
  have h4 : ConcatW.alloc (SerTrans.ansWords (((SerCo.children Y).take j).map (ser O))
      (ser O (SerCo.children Y)[j])) ≤ ConcatW.alloc (serBound N n) := by
    unfold ConcatW.alloc; omega
  omega

/-! ### The serialization on the word RAM -/

set_option maxHeartbeats 3200000 in
/-- **The serialization on the word RAM.** With a hereditarily finite object `X` of degree `N` at
`ptr` (`HFObjAt`) below the frontier `f`, `radix w` and `w / 2` in the bank registers `beta`,
`half` of the transitions, `w ≥ 2` and `f + alloc C N (objSize X)` fitting a word, the program
leaves in `ptr` the address of the word list `ser O X` (for the oracle `O` of the membership code
`C`), within `time C N (objSize X)` instructions, allocating at most `alloc C N (objSize X)` cells.
Memory below `f` and the registers `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + SerTrans.rT C))
    {N f : ℕ} {X : HFObj N} (hf : x.regs GMachineDriver.frontier = f)
    (hX : HFObjAt w x.mem (x.regs GMachineDriver.ptr) X f)
    (hbeta : x.regs (GMachineDriver.bank SerTrans.beta) = radix w)
    (hhalf : x.regs (GMachineDriver.bank SerTrans.half) = w / 2)
    (hfit : Fits w (f + alloc C N (Keys.objSize X))) :
    ∃ y, ExecWithin w (program C) x y (time C N (Keys.objSize X)) ∧
      WordListAt w y.mem (y.regs GMachineDriver.ptr) (ser O X) (y.regs GMachineDriver.frontier) ∧
      f ≤ y.regs GMachineDriver.frontier ∧
      y.regs GMachineDriver.frontier ≤ f + alloc C N (Keys.objSize X) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (GMachineDriver.bank SerTrans.beta) = radix w ∧
      y.regs (GMachineDriver.bank SerTrans.half) = w / 2 := by
  have hXf := hfObjAt_lt hX
  have hdepth := depth_le_of_hfObjAt hX
  obtain ⟨n, hn⟩ : ∃ v, Keys.objSize X = v := ⟨_, rfl⟩
  rw [hn] at hfit ⊢
  have hnodes := SerCo.execNodes_le O N X f
  rw [hn] at hnodes
  obtain ⟨E, hE⟩ : ∃ v, GMachine.execNodes (SerCo.co O N) [] SerCo.reqs (SerCo.step O) f X = v :=
    ⟨_, rfl⟩
  rw [hE] at hnodes
  have hstart : ∀ r', GMachine.ExecStart (SerCo.co O N) [] SerCo.reqs (SerCo.step O) f X r' →
      (trans C N).startTime w r' ≤ transBound C N n := by
    intro r' hr'
    have := start_le C (SerCo.execStart_sub O N hdepth hr')
    rw [hn] at this
    show SerTrans.startTime C r' ≤ _
    unfold transBound
    omega
  have hresume : ∀ r'' s a, GMachine.ExecResume (SerCo.co O N) [] SerCo.reqs (SerCo.step O) f X
      r'' s a → (trans C N).resumeTime w s a ≤ transBound C N n := by
    intro r'' s a hr
    obtain ⟨Y, j, hj, hsub, rfl, rfl⟩ := SerCo.execResume_shape O N hdepth hr
    have := resume_le O hsub hj
    rw [hn] at this
    show SerTrans.resumeTime _ _ ≤ _
    unfold transBound
    omega
  have htime := GMachineDriver.time_init_nodes_le_of_exec (trans C N) [] (SerCo.computes O N) w
    hstart hresume
  have halloc := GMachineDriver.alloc_init_nodes_le_of_exec (trans C N) [] (SerCo.computes O N) w
    hstart hresume
  rw [hE] at htime halloc
  have hrun := SerCo.gMachineRun_eq_ser O N X hdepth
  rw [hE] at hrun
  have hEB : 2 * E * (transBound C N n + 34) ≤ 2 * n * (transBound C N n + 34) :=
    Nat.mul_le_mul_right _ (by omega)
  have hEA : 2 * E * (transBound C N n + 3) ≤ 2 * n * (transBound C N n + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program
  apply WP.exists_execWithin
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hrep : GMachineDriver.Rep (trans C N) [] w x₁ (GMachine.Config.init f X) := by
    refine GMachineDriver.Rep.init (trans C N) (by subst hx₁; wram_simp)
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)) ?_ trivial
      ?_ (by subst hx₁; wram_simp; exact hbeta) (by subst hx₁; wram_simp; exact hhalf)
    · show HFObjAt w x₁.mem (x₁.regs GMachineDriver.ptr) X (x₁.regs GMachineDriver.frontier)
      subst hx₁
      exact SerTrans.hfObjAt_transfer hX (by wram_simp) (fun c hc => by keysw_below)
        (by wram_simp [hf]; omega)
    · show WordListAt w x₁.mem (x₁.regs GMachineDriver.pnone) [] (x₁.regs GMachineDriver.frontier)
      subst hx₁
      exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
  have hf₁ : x₁.regs GMachineDriver.frontier = f + 1 := by subst hx₁; wram_simp [hf]
  have hfit₁ : Fits w (f + 1 + GMachineDriver.alloc (trans C N) [] w (2 * E)
      (GMachine.Config.init f X)) := hfit.of_le (by unfold alloc; omega)
  obtain ⟨y, hy, hans, hlo, hhi, hmem, -, -, -, -, hbeta', hhalf'⟩ :=
    GMachineDriver.exec (trans C N) (fun h => h) hw x₁ hrun hrep hf₁ hfit₁
  show WP w (GMachineDriver.program (trans C N)) x₁ _
  refine WP.of_execWithin hy ⟨?_, hans, (Nat.le_succ f).trans hlo, hhi.trans ?_, fun c hc => ?_,
    hbeta', hhalf'⟩
  · unfold time; omega
  · unfold alloc; omega
  · rw [hmem c (by omega)]
    subst hx₁; wram_simp

/-- **The serialization for every oracle.** The output of `SerW C` is `ser O' X` for every
membership oracle `O'` (`ser_oracle_indep`). -/
theorem exec_any (C : MembershipCode O) (O' : MembershipOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (14 + SerTrans.rT C)) {N f : ℕ} {X : HFObj N}
    (hf : x.regs GMachineDriver.frontier = f)
    (hX : HFObjAt w x.mem (x.regs GMachineDriver.ptr) X f)
    (hbeta : x.regs (GMachineDriver.bank SerTrans.beta) = radix w)
    (hhalf : x.regs (GMachineDriver.bank SerTrans.half) = w / 2)
    (hfit : Fits w (f + alloc C N (Keys.objSize X))) :
    ∃ y, ExecWithin w (program C) x y (time C N (Keys.objSize X)) ∧
      WordListAt w y.mem (y.regs GMachineDriver.ptr) (ser O' X) (y.regs GMachineDriver.frontier) ∧
      f ≤ y.regs GMachineDriver.frontier ∧
      y.regs GMachineDriver.frontier ≤ f + alloc C N (Keys.objSize X) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (GMachineDriver.bank SerTrans.beta) = radix w ∧
      y.regs (GMachineDriver.bank SerTrans.half) = w / 2 := by
  rw [← ser_oracle_indep O O' X]
  exact exec C hw x hf hX hbeta hhalf hfit

end SerW

end ShortestVectorLIP.WordRAM.SW19W
