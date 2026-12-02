import ShortestVectorLIP.WordRAM.SW19.CoRelabel2

/-!
# [SW19] on the word RAM: the relabeling of stored objects (M9, W6)

`RelabelObjW` writes `relabelObj π X` ([SW19]'s `X^π`) exactly, for every stored hereditarily
finite object `X` (`HFObjAt`) and stored permutation `π` (`PermAt`), on the generic explicit-stack
driver (`WordRAM/Machine/GDriver.lean`) with the transitions of `WordRAM/SW19/CoRelabel2.lean`. It
proves no numbered statement of [SW19] or of the paper.

## The program

`RelabelObjW.program` (`14 + 68` registers, those of the driver): the empty tuple `[2, 0]` (the
default answer of the machine) at the frontier `f`, the initial configuration (the request `X` in
`ptr`, the fuel `f`, the empty stack), then the driver. `π` is the environment: a pointer to it in
the bank register `env` of the transitions. The fuel suffices because the depth of an object
stored below `f` is at most `f` (`depth_le_of_hfObjAt`). The program does not depend on `π` or on
the degree (`driver_eq`, `codeData_trans`).

## Costs

The executed call tree has at most `n = Keys.objSize X` nodes (`RelabelCo.execNodes_le`), and
every executed transition costs at most `transBound N n` instructions (`start_le`, `resume_le`). So
`time N n = 2 n (transBound N n + 34) + 22` and `alloc N n = 2 n (transBound N n + 3) + 2`. The
relabeled object has the same size (`Keys.objSize_relabelObj`).

## Main results

* `RelabelObjW.exec`: the output is `HFObjAt` of `relabelObj π X`;
* monotonicity of the bounds (`time_mono`, `alloc_mono`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

namespace RelabelObjW

/-! ### The transition code -/

/-- **The transitions of the relabeling** as a `GTransitionCode` of the coroutine
`RelabelCo.co π`. -/
def trans {N : ℕ} (π : Equiv.Perm (Fin N)) :
    GTransitionCode (relabelRep π) (RelabelCo.co π) where
  ArgAt := hfObjRep N
  StateAt := relabelStateRep N
  r := 68
  startCode := RelabelTrans.startCode
  resumeCode := RelabelTrans.resumeCode
  pa := RelabelTrans.pa
  pb := RelabelTrans.pb
  env := RelabelTrans.env
  beta := RelabelTrans.beta
  half := RelabelTrans.half
  frontier := RelabelTrans.frontier
  res := RelabelTrans.res
  roles_nodup := by decide
  startTime := fun _ X => RelabelTrans.startTime X
  resumeTime := fun _ s a => RelabelTrans.resumeTime s a
  exec_start := fun {_} x {_} {_} hw _ _ hf henv harg hfit =>
    RelabelTrans.start_exec hw x hf henv harg hfit
  exec_resume := fun {_} x {_} {_} {_} hw _ _ hf _ hst hans hfit =>
    RelabelTrans.resume_exec hw x hf hst hans hfit

/-- **One fixed program**: the code part of the transitions does not depend on `π`. -/
theorem codeData_trans {N N' : ℕ} (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) :
    (trans π).codeData = (trans π').codeData :=
  rfl

/-! ### The program -/

/-- **The relabeling**: the default answer and the initial configuration, then the driver (whose
code does not depend on `π`, `codeData_trans`). -/
def program : Code .standard (14 + 68) := ram[
  GMachineDriver.zero ← #0; GMachineDriver.one ← #1; GMachineDriver.two ← #2;
  GMachineDriver.sp ← GMachineDriver.zero; GMachineDriver.tag ← GMachineDriver.zero;
  GMachineDriver.fuel ← GMachineDriver.frontier; GMachineDriver.pnone ← GMachineDriver.frontier;
  *GMachineDriver.pnone ← GMachineDriver.two;
  GMachineDriver.tmp ← GMachineDriver.pnone + GMachineDriver.one;
  *GMachineDriver.tmp ← GMachineDriver.zero;
  GMachineDriver.frontier ← GMachineDriver.tmp + GMachineDriver.one;
  ⟪GMachineDriver.program (trans (1 : Equiv.Perm (Fin 0)))⟫ ]

/-- The driver code is the same for every `π`. -/
theorem driver_eq {N : ℕ} (π : Equiv.Perm (Fin N)) :
    GMachineDriver.program (trans π) = GMachineDriver.program (trans (1 : Equiv.Perm (Fin 0))) :=
  rfl

/-! ### The bounds -/

/-- The bound on a start transition, for objects of size at most `n`. -/
def startBound (N n : ℕ) : ℕ := HyperRelCosetW.time N n + HyperRelCosetW.alloc N n + 40

/-- The bound on a resume transition, for objects of size at most `n`. -/
def resumeBound (n : ℕ) : ℕ := 8 * n + 60

/-- **The bound on every executed transition**, for objects of size at most `n`. -/
def transBound (N n : ℕ) : ℕ := startBound N n + resumeBound n

/-- **The instruction bound** of the relabeling of an object of size `n` and degree `N`. -/
def time (N n : ℕ) : ℕ := 2 * n * (transBound N n + 34) + 22

/-- **The cells allocated** by the relabeling of an object of size `n` and degree `N`. -/
def alloc (N n : ℕ) : ℕ := 2 * n * (transBound N n + 3) + 2

/-- `transBound` is monotone. -/
theorem transBound_mono {N N' n n' : ℕ} (hN : N ≤ N') (h : n ≤ n') :
    transBound N n ≤ transBound N' n' := by
  unfold transBound startBound resumeBound
  have h1 := HyperRelCosetW.time_mono hN h
  have h2 := HyperRelCosetW.alloc_mono hN h
  omega

/-- `time` is monotone. -/
theorem time_mono {N N' n n' : ℕ} (hN : N ≤ N') (h : n ≤ n') : time N n ≤ time N' n' := by
  unfold time
  have := transBound_mono hN h
  have : 2 * n * (transBound N n + 34) ≤ 2 * n' * (transBound N' n' + 34) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {N N' n n' : ℕ} (hN : N ≤ N') (h : n ≤ n') : alloc N n ≤ alloc N' n' := by
  unfold alloc
  have := transBound_mono hN h
  have : 2 * n * (transBound N n + 3) ≤ 2 * n' * (transBound N' n' + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The cells are at most the instructions. -/
theorem alloc_le_time (N n : ℕ) : alloc N n ≤ time N n := by
  unfold alloc time
  have : 2 * n * (transBound N n + 3) ≤ 2 * n * (transBound N n + 34) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### The executed transitions -/

/-- **Executed start transitions** cost at most `startBound`. -/
theorem start_le {N : ℕ} {X Y : HFObj N} (h : SerCo.Sub Y X) :
    RelabelTrans.startTime Y ≤ startBound N (Keys.objSize X) := by
  have hY := h.objSize_le
  cases Y with
  | coset ρ S =>
    have hS : S.length ≤ Keys.objSize X := by simp only [Keys.objSize] at hY; omega
    show HyperRelCosetW.time N S.length + HyperRelCosetW.alloc N S.length + 40 ≤ _
    unfold startBound
    have := HyperRelCosetW.time_mono (le_refl N) hS
    have := HyperRelCosetW.alloc_mono (le_refl N) hS
    omega
  | vertex v => show 30 ≤ _; unfold startBound; omega
  | tuple l => show 30 ≤ _; unfold startBound; omega
  | set l => show 30 ≤ _; unfold startBound; omega

/-- **Executed resume transitions** cost at most `resumeBound`. -/
theorem resume_le {N : ℕ} (π : Equiv.Perm (Fin N)) {X Y : HFObj N} (h : SerCo.Sub Y X) {j : ℕ}
    (hj : j < (SerCo.children Y).length) :
    RelabelTrans.resumeTime (Y, j, ((SerCo.children Y).take j).map (CanonTransporter.relabelObj π))
        (CanonTransporter.relabelObj π (SerCo.children Y)[j]) ≤ resumeBound (Keys.objSize X) := by
  have hY := h.objSize_le
  have hpos : 0 < (SerCo.children Y).length := by omega
  have hs := SerW.sum_objSize_children hpos
  have hlen := SerW.length_le_sum_objSize (SerCo.children Y)
  have hacc : (((SerCo.children Y).take j).map (CanonTransporter.relabelObj π)).length = j := by
    simp; omega
  show 8 * (((SerCo.children Y).take j).map (CanonTransporter.relabelObj π)).length + 60 ≤ _
  rw [hacc]
  unfold resumeBound
  omega

/-! ### The relabeling on the word RAM -/

set_option maxHeartbeats 3200000 in
/-- **The relabeling on the word RAM.** With a hereditarily finite object `X` of degree `N` at
`ptr` (`HFObjAt`) and a permutation `π` of `Fin N` at the bank register `env` (`PermAt`), below the
frontier `f`, `radix w` and `w / 2` in the bank registers `beta`, `half` of the transitions, `w ≥ 2`
and `f + alloc N (objSize X)` fitting a word, the program leaves in `ptr` the address of the stored
object `relabelObj π X`, within `time N (objSize X)` instructions, allocating at most
`alloc N (objSize X)` cells. Memory below `f` and the registers `env`, `beta`, `half` of the bank
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + 68)) {N f : ℕ} {X : HFObj N}
    {π : Equiv.Perm (Fin N)} (hf : x.regs GMachineDriver.frontier = f)
    (hX : HFObjAt w x.mem (x.regs GMachineDriver.ptr) X f)
    (henv : PermAt w x.mem (x.regs (GMachineDriver.bank RelabelTrans.env)) π f)
    (hbeta : x.regs (GMachineDriver.bank RelabelTrans.beta) = radix w)
    (hhalf : x.regs (GMachineDriver.bank RelabelTrans.half) = w / 2)
    (hfit : Fits w (f + alloc N (Keys.objSize X))) :
    ∃ y, ExecWithin w program x y (time N (Keys.objSize X)) ∧
      HFObjAt w y.mem (y.regs GMachineDriver.ptr) (CanonTransporter.relabelObj π X)
        (y.regs GMachineDriver.frontier) ∧
      f ≤ y.regs GMachineDriver.frontier ∧
      y.regs GMachineDriver.frontier ≤ f + alloc N (Keys.objSize X) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (GMachineDriver.bank RelabelTrans.env) = x.regs (GMachineDriver.bank RelabelTrans.env) ∧
      y.regs (GMachineDriver.bank RelabelTrans.beta) = radix w ∧
      y.regs (GMachineDriver.bank RelabelTrans.half) = w / 2 := by
  have hXf := hfObjAt_lt hX
  have hdepth := depth_le_of_hfObjAt hX
  obtain ⟨n, hn⟩ : ∃ v, Keys.objSize X = v := ⟨_, rfl⟩
  rw [hn] at hfit ⊢
  have hnodes := RelabelCo.execNodes_le π X f
  rw [hn] at hnodes
  obtain ⟨E, hE⟩ : ∃ v, GMachine.execNodes (RelabelCo.co π) RelabelCo.ans₀ RelabelCo.reqs
      (RelabelCo.step π) f X = v := ⟨_, rfl⟩
  rw [hE] at hnodes
  have hstart : ∀ r', GMachine.ExecStart (RelabelCo.co π) RelabelCo.ans₀ RelabelCo.reqs
      (RelabelCo.step π) f X r' → (trans π).startTime w r' ≤ transBound N n := by
    intro r' hr'
    have := start_le (RelabelCo.execStart_sub π hdepth hr')
    rw [hn] at this
    show RelabelTrans.startTime r' ≤ _
    unfold transBound
    omega
  have hresume : ∀ r'' s a, GMachine.ExecResume (RelabelCo.co π) RelabelCo.ans₀ RelabelCo.reqs
      (RelabelCo.step π) f X r'' s a → (trans π).resumeTime w s a ≤ transBound N n := by
    intro r'' s a hr
    obtain ⟨Y, j, hj, hsub, rfl, rfl⟩ := RelabelCo.execResume_shape π hdepth hr
    have := resume_le π hsub hj
    rw [hn] at this
    exact le_trans this (by unfold transBound; omega)
  have htime := GMachineDriver.time_init_nodes_le_of_exec (trans π) RelabelCo.ans₀
    (RelabelCo.computes π) w hstart hresume
  have halloc := GMachineDriver.alloc_init_nodes_le_of_exec (trans π) RelabelCo.ans₀
    (RelabelCo.computes π) w hstart hresume
  rw [hE] at htime halloc
  have hrun := RelabelCo.gMachineRun_eq_relabelObj π X hdepth
  rw [hE] at hrun
  have hEB : 2 * E * (transBound N n + 34) ≤ 2 * n * (transBound N n + 34) :=
    Nat.mul_le_mul_right _ (by omega)
  have hEA : 2 * E * (transBound N n + 3) ≤ 2 * n * (transBound N n + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have f1 : Fits w 1 := f2.of_le (by omega)
  have f3 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  have f4 : Fits w (f + 1 + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program
  apply WP.exists_execWithin
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hlow₁ : ∀ c < f, x₁.mem c = x.mem c := fun c hc => by
    subst hx₁; wram_simp
  have hrep : GMachineDriver.Rep (trans π) RelabelCo.ans₀ w x₁ (GMachine.Config.init f X) := by
    refine GMachineDriver.Rep.init (trans π) (by subst hx₁; wram_simp)
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)) ?_ ?_
      ?_ (by subst hx₁; wram_simp; exact hbeta) (by subst hx₁; wram_simp; exact hhalf)
    · show HFObjAt w x₁.mem (x₁.regs GMachineDriver.ptr) X (x₁.regs GMachineDriver.frontier)
      have e₁ : x₁.regs GMachineDriver.ptr = x.regs GMachineDriver.ptr := by subst hx₁; wram_simp
      have e₂ : x₁.regs GMachineDriver.frontier = f + 1 + 1 := by subst hx₁; wram_simp [hf]
      rw [e₁, e₂]
      exact SerTrans.hfObjAt_transfer hX rfl hlow₁ (by omega)
    · show PermAt w x₁.mem (x₁.regs (GMachineDriver.bank RelabelTrans.env)) π
        (x₁.regs GMachineDriver.frontier)
      have e₁ : x₁.regs (GMachineDriver.bank RelabelTrans.env) =
          x.regs (GMachineDriver.bank RelabelTrans.env) := by subst hx₁; wram_simp
      have e₂ : x₁.regs GMachineDriver.frontier = f + 1 + 1 := by subst hx₁; wram_simp [hf]
      rw [e₁, e₂]
      exact (henv.mono_mem hlow₁).mono (by omega)
    · show HFObjAt w x₁.mem (x₁.regs GMachineDriver.pnone) (.tuple [])
        (x₁.regs GMachineDriver.frontier)
      subst hx₁
      exact HFObjAt.tuple [] (by keysw_fin) (by keysw_fin) (by keysw_fin)
        (fun i hi => absurd hi (by simp))
  have hf₁ : x₁.regs GMachineDriver.frontier = f + 1 + 1 := by subst hx₁; wram_simp [hf]
  have henv₁ : x₁.regs (GMachineDriver.bank RelabelTrans.env) =
      x.regs (GMachineDriver.bank RelabelTrans.env) := by subst hx₁; wram_simp
  have hfit₁ : Fits w (f + 1 + 1 + GMachineDriver.alloc (trans π) RelabelCo.ans₀ w (2 * E)
      (GMachine.Config.init f X)) := hfit.of_le (by unfold alloc; omega)
  obtain ⟨y, hy, hans, hlo, hhi, hmem, -, -, -, henv', hbeta', hhalf'⟩ :=
    GMachineDriver.exec (trans π) (fun h => h) hw x₁ hrun hrep hf₁ hfit₁
  show WP w (GMachineDriver.program (trans π)) x₁ _
  refine WP.of_execWithin hy ⟨?_, hans, le_trans (by omega : f ≤ f + 1 + 1) hlo, hhi.trans ?_,
    fun c hc => ?_,
    henv'.trans henv₁, hbeta', hhalf'⟩
  · unfold time; omega
  · unfold alloc; omega
  · rw [hmem c (by omega)]
    exact hlow₁ c hc

end RelabelObjW

end ShortestVectorLIP.WordRAM.SW19W
