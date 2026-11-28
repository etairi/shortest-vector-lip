import SingleExponentialLIP.Algorithm.AssemblyCo
import SingleExponentialLIP.WordRAM.Machine.GDriver

/-!
# The assembly (Lemma 18) on the generic word-RAM driver

`Algorithm/AssemblyCo.lean` presents one node of the first-order assembly of indexed point sets
`assemblyTabF` (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*, §5.2) as a coroutine `asmCo Bs F O H G G'` and shows that the generic machine
computes `assemblyTabF` (`gMachineRun_asmCo`), with Lemma 18's call count `2^{3(c+2) w} M²` as the
node bound (`asmCoNodes_le`). `WordRAM/Machine/GDriver.lean` is the generic word-RAM driver of that
machine. This module combines them, as `Cost/DriverCost.lean` does for the recursion of Algorithm
1.1 (`time_lipMachine_le`): for every transition code `T` of `asmCo` (to be built from the
representations of `WordRAM/Machine/Step4Co.lean`), the driver `GMachineDriver.program T` computes
`assemblyTabF Bs F O H fuel G G' T₀` from a representation of the initial configuration with fuel
`fuel + 1`, within the time of the generic bound.

## Main results

* **`exec_asmCo`** (no hypothesis on `T₀`): with the gas `2 · asmCoNodes … (fuel + 1) T₀` (twice
  the number of executed calls), the driver halts with a pointer to
  `assemblyTabF Bs F O H fuel G G' T₀`, within `time T none w gas (Config.init (fuel + 1) T₀)`
  instructions; `time_asmCo_le`: at most `gas · (B + 34) + 10` if every executed start and resume
  transition (`AsmExecStart`, `AsmExecResume`) costs at most `B`; `alloc_asmCo_le`: at most
  `gas · (B + 3)` cells.
* **`exec_asmCo_of_size`**, **`time_asmCo_le_of_size`**, `alloc_asmCo_le_of_size`: the same with the
  explicit gas `asmGas Bs.c T₀ = 2 · 2^{3(c+2) w} · M²` (`w = T₀.w`, `M = T₀.pts.dedup.length`,
  `c = Bs.c`) under the hypotheses of `asmTabTree_size_le`: the driver runs within
  `2 · 2^{3(c+2) w} M² · (B + 34) + 10` instructions.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm
open scoped RealInnerProductSpace

namespace GMachineDriver

variable {n n' : ℕ}

/-- **The executed start transitions of the assembly** from `T₀` with fuel `fuel + 1`: the
instances whose node the machine starts. -/
abbrev AsmExecStart (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fuel : ℕ) (T₀ : AsmTab n n') : AsmTab n n' → Prop :=
  GMachine.ExecStart (asmCo Bs F O H G G') none (asmCoFuel Bs H G) (asmTabStep Bs F O H G G')
    (fuel + 1) T₀

/-- **The executed resume transitions of the assembly** from `T₀` with fuel `fuel + 1`, as
(request, state, answer) triples. -/
abbrev AsmExecResume (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fuel : ℕ) (T₀ : AsmTab n n') :
    AsmTab n n' → (asmCo Bs F O H G G').σ → Option (CosetF n n') → Prop :=
  GMachine.ExecResume (asmCo Bs F O H G G') none (asmCoFuel Bs H G) (asmTabStep Bs F O H G G')
    (fuel + 1) T₀

/-- **The gas of Lemma 18's call count**: `2 · 2^{3(c+2) w} · M²` for an instance with label
dimension `w = T.w` and `M = T.pts.dedup.length` points. -/
def asmGas (c : ℕ) (T : AsmTab n n') : ℕ :=
  2 * (2 ^ (3 * (c + 2) * T.w) * T.pts.dedup.length ^ 2)

variable {R : GCoRep (AsmTab n n') (Option (CosetF n n'))} {Bs : BalancedSplit}
  {F : PointFilter} {O : MembershipOracle} {H : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The driver computes the assembly** (no hypothesis on the instance): for a transition code
`T` of `asmCo`, from a representation of the initial configuration of `T₀` with fuel `fuel + 1`
and the default answer `none` at `pnone`, the driver with the gas `2 · asmCoNodes … (fuel + 1) T₀`
halts with a pointer `ptr` to `assemblyTabF Bs F O H fuel G G' T₀`, within `time` instructions,
allocating at most `alloc` cells above `f`, with memory below `f` unchanged. -/
theorem exec_asmCo (T : GTransitionCode R (asmCo Bs F O H G G'))
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (14 + T.r)) {f fuel : ℕ} {T₀ : AsmTab n n'}
    (hrep : Rep T none w x (GMachine.Config.init (fuel + 1) T₀)) (hf : x.regs frontier = f)
    (hfit : Fits w (f + alloc T none w (2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀)
      (GMachine.Config.init (fuel + 1) T₀))) :
    ∃ y, ExecWithin w (program T) x y (time T none w (2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀)
        (GMachine.Config.init (fuel + 1) T₀)) ∧
      R.AnsAt.At w y.mem (y.regs ptr) (assemblyTabF Bs F O H fuel G G' T₀) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc T none w (2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀)
        (GMachine.Config.init (fuel + 1) T₀) ∧
      (∀ b < f, y.mem b = x.mem b) ∧ y.regs pnone = x.regs pnone ∧
      y.regs (bank T.env) = x.regs (bank T.env) ∧ y.regs (bank T.beta) = radix w ∧
      y.regs (bank T.half) = w / 2 := by
  obtain ⟨y, hy, hans, hlo, hhi, hmem, -, -, hnone, henv, hbeta, hhalf⟩ :=
    exec T hreq hw x (gMachineRun_asmCo Bs F O H G G' fuel T₀ le_rfl) hrep hf hfit
  exact ⟨y, hy, hans, hlo, hhi, hmem, hnone, henv, hbeta, hhalf⟩

/-- **The running time of the driver on the assembly**: if every executed start and resume
transition costs at most `B`, the driver with the gas `2 · asmCoNodes … (fuel + 1) T₀` from the
initial configuration of `T₀` takes at most `2 · asmCoNodes … (fuel + 1) T₀ · (B + 34) + 10`
instructions. -/
theorem time_asmCo_le (T : GTransitionCode R (asmCo Bs F O H G G')) (w : ℕ) {fuel : ℕ}
    {T₀ : AsmTab n n'} {B : ℕ}
    (hstart : ∀ r', AsmExecStart Bs F O H G G' fuel T₀ r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, AsmExecResume Bs F O H G G' fuel T₀ r'' s a →
      T.resumeTime w s a ≤ B) :
    time T none w (2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀)
        (GMachine.Config.init (fuel + 1) T₀) ≤
      2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀ * (B + 34) + 10 :=
  time_init_nodes_le_of_exec T none (asmCo_computes Bs F O H G G') w hstart hresume

/-- **The cells allocated by the driver on the assembly**: under the hypotheses of
`time_asmCo_le`, at most `2 · asmCoNodes … (fuel + 1) T₀ · (B + 3)`. -/
theorem alloc_asmCo_le (T : GTransitionCode R (asmCo Bs F O H G G')) (w : ℕ) {fuel : ℕ}
    {T₀ : AsmTab n n'} {B : ℕ}
    (hstart : ∀ r', AsmExecStart Bs F O H G G' fuel T₀ r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, AsmExecResume Bs F O H G G' fuel T₀ r'' s a →
      T.resumeTime w s a ≤ B) :
    alloc T none w (2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀)
        (GMachine.Config.init (fuel + 1) T₀) ≤
      2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀ * (B + 3) :=
  alloc_init_nodes_le_of_exec T none (asmCo_computes Bs F O H G G') w hstart hresume

section Size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Qr : Submodule ℚ E} {b : Fin n → E}

/-- The gas of Lemma 18's call count suffices: under the hypotheses of `asmTabTree_size_le`,
`2 · asmCoNodes … (fuel + 1) T₀ ≤ asmGas Bs.c T₀`. -/
theorem two_mul_asmCoNodes_le_asmGas (hQ : IsRationalForm Qr)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b)
    {fuel : ℕ} {T₀ : AsmTab n n'} (hw : T₀.w ≤ fuel) (hL : T₀.toInst.LabelsOK G)
    (hP : T₀.toInst.PiecesOK) (hM : 1 ≤ T₀.pts.dedup.length) :
    2 * asmCoNodes Bs F O H G G' (fuel + 1) T₀ ≤ asmGas Bs.c T₀ :=
  Nat.mul_le_mul_left 2 (asmCoNodes_le Bs F O H G' hQ hb hbQ hbli hw hL hP hM)

/-- **The driver computes the assembly with the gas of Lemma 18's call count**: under the
hypotheses of `asmTabTree_size_le` (`T₀.w ≤ fuel`, valid label data, nonempty pairwise disjoint
pieces, `M ≥ 1`), the driver with the gas `asmGas Bs.c T₀ = 2 · 2^{3(c+2) w} M²` halts with a
pointer `ptr` to `assemblyTabF Bs F O H fuel G G' T₀`, within `time` instructions. -/
theorem exec_asmCo_of_size (T : GTransitionCode R (asmCo Bs F O H G G'))
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr)
    (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T₀ : AsmTab n n'} (hw : T₀.w ≤ fuel)
    (hL : T₀.toInst.LabelsOK G) (hP : T₀.toInst.PiecesOK) (hM : 1 ≤ T₀.pts.dedup.length)
    {w : ℕ} (hw2 : 2 ≤ w) (x : Data (14 + T.r)) {f : ℕ}
    (hrep : Rep T none w x (GMachine.Config.init (fuel + 1) T₀)) (hf : x.regs frontier = f)
    (hfit : Fits w (f + alloc T none w (asmGas Bs.c T₀) (GMachine.Config.init (fuel + 1) T₀))) :
    ∃ y, ExecWithin w (program T) x y
        (time T none w (asmGas Bs.c T₀) (GMachine.Config.init (fuel + 1) T₀)) ∧
      R.AnsAt.At w y.mem (y.regs ptr) (assemblyTabF Bs F O H fuel G G' T₀) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc T none w (asmGas Bs.c T₀) (GMachine.Config.init (fuel + 1) T₀) ∧
      (∀ b < f, y.mem b = x.mem b) ∧ y.regs pnone = x.regs pnone ∧
      y.regs (bank T.env) = x.regs (bank T.env) ∧ y.regs (bank T.beta) = radix w ∧
      y.regs (bank T.half) = w / 2 := by
  obtain ⟨y, hy, hans, hlo, hhi, hmem, -, -, hnone, henv, hbeta, hhalf⟩ :=
    exec T hreq hw2 x (gMachineRun_asmCo Bs F O H G G' fuel T₀
      (two_mul_asmCoNodes_le_asmGas hQ hb hbQ hbli hw hL hP hM)) hrep hf hfit
  exact ⟨y, hy, hans, hlo, hhi, hmem, hnone, henv, hbeta, hhalf⟩

/-- **The running time of the driver on the assembly, explicitly** (Lemma 18's call count with the
per-transition bound): under the hypotheses of `asmTabTree_size_le`, if every executed start and
resume transition costs at most `B`, the driver with the gas `asmGas Bs.c T₀ = 2 · 2^{3(c+2) w} M²`
takes at most `2 · 2^{3(c+2) w} M² · (B + 34) + 10` instructions. -/
theorem time_asmCo_le_of_size (T : GTransitionCode R (asmCo Bs F O H G G'))
    (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr)
    (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T₀ : AsmTab n n'} (hw : T₀.w ≤ fuel)
    (hL : T₀.toInst.LabelsOK G) (hP : T₀.toInst.PiecesOK) (hM : 1 ≤ T₀.pts.dedup.length)
    (w : ℕ) {B : ℕ}
    (hstart : ∀ r', AsmExecStart Bs F O H G G' fuel T₀ r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, AsmExecResume Bs F O H G G' fuel T₀ r'' s a →
      T.resumeTime w s a ≤ B) :
    time T none w (asmGas Bs.c T₀) (GMachine.Config.init (fuel + 1) T₀) ≤
      asmGas Bs.c T₀ * (B + 34) + 10 :=
  time_init_le_of_exec T none (asmCo_computes Bs F O H G G') w
    (two_mul_asmCoNodes_le_asmGas hQ hb hbQ hbli hw hL hP hM) hstart hresume

/-- **The cells allocated by the driver on the assembly, explicitly**: under the hypotheses of
`time_asmCo_le_of_size`, at most `2 · 2^{3(c+2) w} M² · (B + 3)`. -/
theorem alloc_asmCo_le_of_size (T : GTransitionCode R (asmCo Bs F O H G G'))
    (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr)
    (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T₀ : AsmTab n n'} (hw : T₀.w ≤ fuel)
    (hL : T₀.toInst.LabelsOK G) (hP : T₀.toInst.PiecesOK) (hM : 1 ≤ T₀.pts.dedup.length)
    (w : ℕ) {B : ℕ}
    (hstart : ∀ r', AsmExecStart Bs F O H G G' fuel T₀ r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, AsmExecResume Bs F O H G G' fuel T₀ r'' s a →
      T.resumeTime w s a ≤ B) :
    alloc T none w (asmGas Bs.c T₀) (GMachine.Config.init (fuel + 1) T₀) ≤
      asmGas Bs.c T₀ * (B + 3) :=
  alloc_init_le_of_exec T none (asmCo_computes Bs F O H G G') w
    (two_mul_asmCoNodes_le_asmGas hQ hb hbQ hbli hw hL hP hM) hstart hresume

end Size

end GMachineDriver

end SingleExponentialLIP.WordRAM
