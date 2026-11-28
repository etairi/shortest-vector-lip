import SingleExponentialLIP.Cost.PointFilterClosedTailFinal
import SingleExponentialLIP.Cost.ShellStepClosed

/-!
# The point filter's bound on the executed recursion, and Theorem 3 without `PB`

The cost analysis of the driver of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (Theorem 3, Lemma 20) bounds the executed transitions
under hypotheses on the point filter's time at the arguments of the recursion:
`LatticeStepBounds.PointFilterTimeLe` (the backward pass of the lattice step),
`ShellPointFilterTimeLe` (the end of Step 3) and their common form `PointFilterTimeLeAll`
(`Cost/ShellStepBounds2.lean`). With Corollary 1's bound `time_P_le`
(`Cost/PointFilterClosedTailFinal.lean`), this file discharges them for the point filter `h.P` of
the final theorem with an explicit bound `PB = pfAllPB h n n' c b₀`, proves that this bound is
single-exponential, and removes `PB` from the lattice transitions, from all transitions and from
the driver's running time.

## Main definitions

* `pfAllHt c n n' b₀`: the height bound of the arguments (`b₀`, the answers' `answerHt`, and the
  relevant vectors' `relHt … + shellHt …`).
* `pfAllPB h n n' c b₀`:
  `pfConst h (2^n pfSize n n' n (pfAllHt …) (blockA (max n n')) 1 (4^{n+1} + 4 n²))^{pfExp h}`.
* `seSz (c, n, n', b₀) = 2^{n + n' + c + 1} (b₀ + 1)`: the size of the single-exponential form.
* `pfAllExp h`, `latticePExp h cV cH`, `lipPExp h cG cV cH cS cO`: exponents depending only on `h`
  and on the constants of the codes.

## Main results

* **`pointFilterTimeLeAll_P`**: `PointFilterTimeLeAll h.P w G G' c b₀ (pfAllPB h n n' c b₀)` for
  positive definite `G` with entries of height at most `b₀`; hence **`pointFilterTimeLe_P`** (the
  lattice step at rank `max n n'`) and **`shellPointFilterTimeLe_P`** (Step 3).
* **`pfAllPB_le`**: `pfAllPB h n n' c b₀ ≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E`, `E = pfAllExp h`
  (`pfAllPB` is polynomial in `seSz`, through `lipCallHt_add_one_le` and
  `latticeStepHt_add_one_le`).
* **`lipCode_resumeTime_inl_le_P`**: every executed resume transition of a suspended lattice step
  of `lipCode … h.P S` costs at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E` instructions,
  `E = latticePExp h CV.c CH.c`. (The start transitions of the lattice step need no point filter
  bound: `lipCode_startTime_lattice_le_closedForm_add` holds for every `PB`, e.g. `0`.)
* **`lipCode_transition_le_P`**: every executed start and resume transition costs at most
  `2^{E (n + n' + c + 1)} (b₀ + 1)^E + 2 B4 + 2 B5`, `E = lipPExp h CG.c CV.c CH.c CS.c SO.c`.
* **`time_lipCode_le_closedForm_P`**: the driver's running time is at most
  `2 · 2^{2^199 n} (2^{E (n + n' + c + 1)} (b₀ + 1)^E + 2 B4 + 2 B5 + 34) + 10`, with no
  hypothesis on the point filter (`c = SO.c`).
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm SingleExponentialLIP.ShellStepBounds WordRAM.ShellStepBounds

/-! ### The bound on the arguments of the recursion -/

section Bound

/-- **The height bound of the point filter's arguments in the executed recursion**: the entries of
`G` (`b₀`), the answers (`answerHt`), and the relevant vectors with the shells of Step 3. -/
def pfAllHt (c n n' b₀ : ℕ) : ℕ :=
  max b₀ (max (answerHt c n n' b₀)
    (max (LatticeCoW.relHt n (max n n') (latticeStepHt c n n' b₀) + shellHt c n n' b₀)
      (LatticeCoW.relHt n' (max n n') (latticeStepHt c n n' b₀) + shellHt c n n' b₀)))

/-- **The point filter's bound `PB` on the executed recursion** (`time_P_le` at rank `n`, the
height bound `pfAllHt`, at most `blockA (max n n')` singleton records and `4^{n+1} + 4 n²`
generators). -/
noncomputable def pfAllPB (h : CitedResults) (n n' c b₀ : ℕ) : ℕ :=
  pfConst h * (2 ^ n * pfSize n n' n (pfAllHt c n n' b₀) (blockA (max n n')) 1
    (4 ^ (n + 1) + 4 * (n * n))) ^ pfExp h

variable {n n' : ℕ}

/-- **`PointFilterTimeLeAll` for the point filter of the final theorem** with the explicit bound
`pfAllPB`, for positive definite `G` with entries of height at most `b₀`. -/
theorem pointFilterTimeLeAll_P (h : CitedResults) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    (G' : Matrix (Fin n') (Fin n') ℚ) (hG : G.PosDef) {c b₀ : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ b₀) :
    PointFilterTimeLeAll h.P w G G' c b₀ (pfAllPB h n n' c b₀) := by
  intro C L L' hd hg hC hL hL' hLH hL'H
  have hb₀ : b₀ ≤ pfAllHt c n n' b₀ := le_max_left _ _
  have hA : answerHt c n n' b₀ ≤ pfAllHt c n n' b₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h1 : LatticeCoW.relHt n (max n n') (latticeStepHt c n n' b₀) + shellHt c n n' b₀ ≤
      pfAllHt c n n' b₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : LatticeCoW.relHt n' (max n n') (latticeStepHt c n n' b₀) + shellHt c n n' b₀ ≤
      pfAllHt c n n' b₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hP := time_P_le h w G' (C := C) (X := singletonRecords L) (Y := singletonRecords L')
    (H := pfAllHt c n n' b₀) (R := blockA (max n n')) (K := 1) (k := 4 ^ (n + 1) + 4 * (n * n))
    hG (fun i j => (hGH i j).trans hb₀) (hC.trans hA)
    (fun r hr v hv i => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      rw [List.mem_singleton] at hv
      subst hv
      exact (hLH v hx i).trans h1)
    (fun r hr v hv i => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      rw [List.mem_singleton] at hv
      subst hv
      exact (hL'H v hx i).trans h2)
    (by unfold singletonRecords; rw [List.length_map]; exact hL)
    (by unfold singletonRecords; rw [List.length_map]; exact hL')
    (fun r hr => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr; simp)
    (fun r hr => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr; simp) hg
  refine hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  have h3 : 2 ^ C.d ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hd
  have h4 : pfSize n n' C.d (pfAllHt c n n' b₀) (blockA (max n n')) 1 (4 ^ (n + 1) + 4 * (n * n)) ≤
      pfSize n n' n (pfAllHt c n n' b₀) (blockA (max n n')) 1 (4 ^ (n + 1) + 4 * (n * n)) := by
    unfold pfSize; omega
  exact Nat.mul_le_mul h3 h4

/-- **`PointFilterTimeLe` for the point filter of the final theorem** (the lattice step's backward
pass at rank `max n n'`). -/
theorem pointFilterTimeLe_P (h : CitedResults) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    (G' : Matrix (Fin n') (Fin n') ℚ) (hG : G.PosDef) {c b₀ : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ b₀) :
    LatticeStepBounds.PointFilterTimeLe h.P w G G' c b₀ (max n n') (pfAllPB h n n' c b₀) :=
  (pointFilterTimeLeAll_P h w G' hG hGH).lattice

/-- **`ShellPointFilterTimeLe` for the point filter of the final theorem** (the end of Step 3). -/
theorem shellPointFilterTimeLe_P (h : CitedResults) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    (G' : Matrix (Fin n') (Fin n') ℚ) (hG : G.PosDef) {c b₀ : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ b₀) :
    ShellPointFilterTimeLe h.P w G G' c b₀ (pfAllPB h n n' c b₀) :=
  (pointFilterTimeLeAll_P h w G' hG hGH).shell

end Bound

/-! ### The bound in single-exponential form -/

section SingleExp

/-- The size of the single-exponential form at `x = (c, n, n', b₀)`: `2^{n + n' + c + 1} (b₀ + 1)`.
A function polynomial in it (`PolyB seSz`) is at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E`
(`le_expPoly_of_le_seSz`). -/
def seSz (x : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 ^ (x.2.1 + x.2.2.1 + x.1 + 1) * (x.2.2.2 + 1)

/-- `2^{n + n' + c + 1} ≤ seSz (c, n, n', b₀)`. -/
theorem two_pow_le_seSz (x : ℕ × ℕ × ℕ × ℕ) : 2 ^ (x.2.1 + x.2.2.1 + x.1 + 1) ≤ seSz x :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The rank `n` is logarithmic in `seSz`. -/
theorem logB_seSz_n : LogB seSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) :=
  LogB.of_two_pow_le fun x =>
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (two_pow_le_seSz x)

/-- The rank `n'` is logarithmic in `seSz`. -/
theorem logB_seSz_n' : LogB seSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
  LogB.of_two_pow_le fun x =>
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (two_pow_le_seSz x)

/-- The constant `c` is logarithmic in `seSz`. -/
theorem logB_seSz_c : LogB seSz (fun x : ℕ × ℕ × ℕ × ℕ => x.1) :=
  LogB.of_two_pow_le fun x =>
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (two_pow_le_seSz x)

/-- The height bound `b₀` is polynomial in `seSz`. -/
theorem polyB_seSz_b : PolyB seSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
  PolyB.of_le_size fun _ =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

/-- A function at most `2^{k (n + n' + c + 1)} (b₀ + 1)` is polynomial in `seSz`. -/
theorem polyB_seSz_of_le {f : ℕ × ℕ × ℕ × ℕ → ℕ} (k : ℕ)
    (hf : ∀ c n n' b₀, f (c, n, n', b₀) ≤ 2 ^ (k * (n + n' + c + 1)) * (b₀ + 1)) :
    PolyB seSz f := by
  refine ⟨1, k + 1, ?_⟩
  rintro ⟨c, n, n', b₀⟩
  have e : seSz (c, n, n', b₀) = 2 ^ (n + n' + c + 1) * (b₀ + 1) := rfl
  rw [e, one_mul]
  have h1 : 2 ^ (k * (n + n' + c + 1)) ≤ (2 ^ (n + n' + c + 1)) ^ (k + 1) := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [Nat.mul_comm k]
    exact Nat.mul_le_mul_left _ (Nat.le_succ k)
  have h2 : b₀ + 1 ≤ (b₀ + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
  calc f (c, n, n', b₀) ≤ 2 ^ (k * (n + n' + c + 1)) * (b₀ + 1) := hf c n n' b₀
    _ ≤ (2 ^ (n + n' + c + 1)) ^ (k + 1) * (b₀ + 1) ^ (k + 1) := Nat.mul_le_mul h1 h2
    _ = (2 ^ (n + n' + c + 1) * (b₀ + 1)) ^ (k + 1) := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (n + n' + c + 1) * (b₀ + 1) + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _

/-- `lipCallHt` is polynomial in `seSz` (`lipCallHt_add_one_le`). -/
theorem polyB_seSz_lipCallHt :
    PolyB seSz (fun x : ℕ × ℕ × ℕ × ℕ => lipCallHt x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  polyB_seSz_of_le 2000 fun c n n' b₀ => (Nat.le_succ _).trans (lipCallHt_add_one_le c n n' b₀)

/-- `latticeStepHt` is polynomial in `seSz` (`latticeStepHt_add_one_le`). -/
theorem polyB_seSz_latticeStepHt :
    PolyB seSz (fun x : ℕ × ℕ × ℕ × ℕ => latticeStepHt x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  polyB_seSz_of_le 2030 fun c n n' b₀ =>
    (Nat.le_succ _).trans (latticeStepHt_add_one_le c n n' b₀)

/-- The height bound `pfAllHt` is polynomial in `seSz`. -/
theorem polyB_seSz_pfAllHt :
    PolyB seSz (fun x : ℕ × ℕ × ℕ × ℕ => pfAllHt x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hn := logB_seSz_n
  have hn' := logB_seSz_n'
  have hc := logB_seSz_c
  have hnP := logB_seSz_n.polyB
  have hn'P := logB_seSz_n'.polyB
  have hcP := logB_seSz_c.polyB
  have hb := polyB_seSz_b
  have hU := polyB_seSz_lipCallHt
  have hV := polyB_seSz_latticeStepHt
  unfold pfAllHt answerHt shellHt shellT LatticeCoW.relHt RelevantW.hCB
  fun_prop

/-- The bound `pfAllPB h` is polynomial in `seSz`. -/
theorem polyB_seSz_pfAllPB (h : CitedResults) :
    PolyB seSz (fun x : ℕ × ℕ × ℕ × ℕ => pfAllPB h x.2.1 x.2.2.1 x.1 x.2.2.2) := by
  have hn := logB_seSz_n
  have hn' := logB_seSz_n'
  have hnP := logB_seSz_n.polyB
  have hn'P := logB_seSz_n'.polyB
  have hH := polyB_seSz_pfAllHt
  unfold pfAllPB pfSize blockA
  fun_prop

/-- **A function polynomial in `seSz` is single-exponential**: `f ≤ A (seSz + 1)^e` gives
`f (c, n, n', b₀) ≤ 2^{(A + 2 e) (n + n' + c + 1)} (b₀ + 1)^{A + 2 e}`. -/
theorem le_expPoly_of_le_seSz {f : ℕ × ℕ × ℕ × ℕ → ℕ} {A e : ℕ}
    (hf : ∀ x, f x ≤ A * (seSz x + 1) ^ e) (c n n' b₀ : ℕ) :
    f (c, n, n', b₀) ≤ 2 ^ ((A + 2 * e) * (n + n' + c + 1)) * (b₀ + 1) ^ (A + 2 * e) := by
  set s := n + n' + c + 1 with hs
  have hs1 : 1 ≤ s := by omega
  have e0 : seSz (c, n, n', b₀) = 2 ^ s * (b₀ + 1) := rfl
  have h1 : seSz (c, n, n', b₀) + 1 ≤ 2 ^ (s + 1) * (b₀ + 1) := by
    rw [e0, pow_succ 2 s]
    have : 1 ≤ 2 ^ s * (b₀ + 1) := Nat.mul_pos (Nat.two_pow_pos s) (Nat.succ_pos b₀)
    have e1 : 2 ^ s * 2 * (b₀ + 1) = 2 ^ s * (b₀ + 1) + 2 ^ s * (b₀ + 1) := by ring
    omega
  have h2 : (seSz (c, n, n', b₀) + 1) ^ e ≤ 2 ^ ((s + 1) * e) * (b₀ + 1) ^ e := by
    calc (seSz (c, n, n', b₀) + 1) ^ e ≤ (2 ^ (s + 1) * (b₀ + 1)) ^ e := Nat.pow_le_pow_left h1 e
      _ = 2 ^ ((s + 1) * e) * (b₀ + 1) ^ e := by rw [mul_pow, ← pow_mul]
  have h3 : A ≤ 2 ^ (A * s) :=
    (Nat.lt_two_pow_self (n := A)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right A hs1))
  have h4 : 2 ^ ((s + 1) * e) ≤ 2 ^ (2 * e * s) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : (s + 1) * e ≤ (2 * s) * e := Nat.mul_le_mul_right _ (by omega)
    calc (s + 1) * e ≤ (2 * s) * e := this
      _ = 2 * e * s := by ring
  have h5 : (b₀ + 1) ^ e ≤ (b₀ + 1) ^ (A + 2 * e) :=
    Nat.pow_le_pow_right (Nat.succ_pos b₀) (by omega)
  have e2 : 2 ^ ((A + 2 * e) * s) = 2 ^ (A * s) * 2 ^ (2 * e * s) := by
    rw [← pow_add, add_mul]
  calc f (c, n, n', b₀) ≤ A * (seSz (c, n, n', b₀) + 1) ^ e := hf _
    _ ≤ 2 ^ (A * s) * (2 ^ (2 * e * s) * (b₀ + 1) ^ (A + 2 * e)) :=
        Nat.mul_le_mul h3 (h2.trans (Nat.mul_le_mul h4 h5))
    _ = 2 ^ ((A + 2 * e) * s) * (b₀ + 1) ^ (A + 2 * e) := by
        rw [e2, Nat.mul_assoc (2 ^ (A * s))]

/-- **The point filter's bound `PB` is single-exponential**: there is `E` with
`pfAllPB h n n' c b₀ ≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E` for all `n`, `n'`, `c`, `b₀`. -/
theorem pfAllPB_closedForm (h : CitedResults) : ∃ E : ℕ, ∀ n n' c b₀ : ℕ,
    pfAllPB h n n' c b₀ ≤ 2 ^ (E * (n + n' + c + 1)) * (b₀ + 1) ^ E := by
  obtain ⟨A, e, hA⟩ := polyB_seSz_pfAllPB h
  exact ⟨A + 2 * e, fun n n' c b₀ => le_expPoly_of_le_seSz hA c n n' b₀⟩

/-- The exponent of `pfAllPB_closedForm`. -/
noncomputable def pfAllExp (h : CitedResults) : ℕ := (pfAllPB_closedForm h).choose

/-- **`pfAllPB` in single-exponential form** with the named exponent `pfAllExp h`. -/
theorem pfAllPB_le (h : CitedResults) (n n' c b₀ : ℕ) :
    pfAllPB h n n' c b₀ ≤ 2 ^ (pfAllExp h * (n + n' + c + 1)) * (b₀ + 1) ^ pfAllExp h :=
  (pfAllPB_closedForm h).choose_spec n n' c b₀

end SingleExp

/-! ### The lattice transitions and the driver without `PB` -/

section Driver

/-- `2^{a s} b^a + m 2^{f s} b^f ≤ 2^{(a + f + 2) s} b^{a + f + 2}` for `m ≤ 2^s`, `1 ≤ s`,
`1 ≤ b`. -/
theorem two_pow_add_mul_le {a f s b m : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) (hm : m ≤ 2 ^ s) :
    2 ^ (a * s) * b ^ a + m * (2 ^ (f * s) * b ^ f) ≤ 2 ^ ((a + f + 2) * s) * b ^ (a + f + 2) := by
  have h1 : 2 ^ (a * s) * b ^ a ≤ 2 ^ ((a + f + 1) * s) * b ^ (a + f + 2) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
      (Nat.pow_le_pow_right hb (by omega))
  have h2 : m * (2 ^ (f * s) * b ^ f) ≤ 2 ^ ((a + f + 1) * s) * b ^ (a + f + 2) := by
    calc m * (2 ^ (f * s) * b ^ f) ≤ 2 ^ s * (2 ^ (f * s) * b ^ f) := Nat.mul_le_mul_right _ hm
      _ = 2 ^ ((f + 1) * s) * b ^ f := by
          rw [← Nat.mul_assoc, ← pow_add, add_mul, one_mul, Nat.add_comm s]
      _ ≤ 2 ^ ((a + f + 1) * s) * b ^ (a + f + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
            (Nat.pow_le_pow_right hb (by omega))
  have h3 : 2 * (2 ^ ((a + f + 1) * s) * b ^ (a + f + 2)) ≤
      2 ^ ((a + f + 2) * s) * b ^ (a + f + 2) := by
    have h4 : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    have e : 2 ^ ((a + f + 2) * s) = 2 ^ s * 2 ^ ((a + f + 1) * s) := by
      rw [← pow_add]
      congr 1
      ring
    rw [e, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h4
  omega

/-- `n + 1 ≤ 2^{n + n' + c + 1}`. -/
theorem succ_le_two_pow_add (n n' c : ℕ) : n + 1 ≤ 2 ^ (n + n' + c + 1) :=
  (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

open Cslib.WordRAM

variable {n n' : ℕ} {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The exponent of the lattice transitions with the point filter of the final theorem. -/
noncomputable def latticePExp (h : CitedResults) (cV cH : ℕ) : ℕ :=
  WordRAM.LatticeStepBounds.latticeTransExp cV cH + pfAllExp h + 2

/-- **Theorem 3, the resume transitions of the lattice step, for the point filter of the final
theorem, without `PB`**: for positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`,
every executed resume transition of a suspended lattice step of
`lipCode BS MO CV CH CS CG h.P S` costs at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E` instructions,
`c = SO.c`, `E = latticePExp h CV.c CH.c` (`lipCode_resumeTime_inl_le_closedForm_add` at
`ρ = max n n'` with `pointFilterTimeLe_P` and `pfAllPB_le`). -/
theorem lipCode_resumeTime_inl_le_P (h : CitedResults) (BS : BalancedSplit) (MO : MembershipOracle)
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS h.PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co h.PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {r'' : Req n n'} {s : LatticeCoState n n'}
    {a : Ans n n'}
    (hex : LipExecResume h.PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) a) :
    (TopLevelW.lipCode BS MO CV CH CS CG h.P S).resumeTime w (Sum.inl s) a ≤
      2 ^ (latticePExp h CV.c CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ latticePExp h CV.c CH.c := by
  have h1 := WordRAM.LatticeStepBounds.lipCode_resumeTime_inl_le_closedForm_add BS MO CV CH CS CG
    h.P S h.PF_validOut h.PF_pruned hG hG' h2 hGH hGH' w (le_max_left n n')
    (max_le (Nat.le_add_right n n') (Nat.le_add_left n' n)) (pointFilterTimeLe_P h w G' hG hGH) hex
  have h3 := Nat.mul_le_mul_left n (pfAllPB_le h n n' SO.c b₀)
  have h4 := two_pow_add_mul_le (a := WordRAM.LatticeStepBounds.latticeTransExp CV.c CH.c)
    (f := pfAllExp h) (s := n + n' + SO.c + 1) (b := b₀ + 1) (m := n) (by omega) (by omega)
    ((Nat.le_succ n).trans (succ_le_two_pow_add n n' SO.c))
  unfold latticePExp
  omega

/-- The exponent of the driver's running time with the point filter of the final theorem. -/
noncomputable def lipPExp (h : CitedResults) (cG cV cH cS cO : ℕ) : ℕ :=
  lipStepExp cG cV cH cS cO + pfAllExp h + 2

/-- **Theorem 3, the running time of the driver for the point filter of the final theorem, without
`PB`**: for positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2` and the bounds
`B4`, `B5` of Steps 4 and 5 (`SubTimeLe`), the driver of `lipCode BS MO CV CH CS CG h.P S` run with
gas `2 · 2^{2^199 n}` takes at most
`2 · 2^{2^199 n} (2^{E (n + n' + c + 1)} (b₀ + 1)^E + 2 B4 + 2 B5 + 34) + 10` instructions,
`c = SO.c`, `E = lipPExp h CG.c CV.c CH.c CS.c SO.c` (`time_lipCode_le_closedForm` with
`pointFilterTimeLeAll_P` and `pfAllPB_le`). -/
theorem time_lipCode_le_closedForm_P (h : CitedResults) (BS : BalancedSplit)
    (MO : MembershipOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS h.PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co h.PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {B4 B5 : ℕ} (hsub : SubTimeLe S VO GO w B4 B5) :
    MachineDriver.time (TopLevelW.lipCode BS MO CV CH CS CG h.P S) w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) *
        (2 ^ (lipPExp h CG.c CV.c CH.c CS.c SO.c * (n + n' + SO.c + 1)) *
            (b₀ + 1) ^ lipPExp h CG.c CV.c CH.c CS.c SO.c + 2 * B4 + 2 * B5 + 34) + 10 := by
  have h1 := time_lipCode_le_closedForm (CV := CV) (CH := CH) (CS := CS) (CG := CG) h.P S
    h.PF_validOut h.PF_pruned hG hG' h2 hGH hGH' w (pointFilterTimeLeAll_P h w G' hG hGH) hsub
  have h3 := Nat.mul_le_mul_left (n + 1) (pfAllPB_le h n n' SO.c b₀)
  have h4 := two_pow_add_mul_le (a := lipStepExp CG.c CV.c CH.c CS.c SO.c) (f := pfAllExp h)
    (s := n + n' + SO.c + 1) (b := b₀ + 1) (m := n + 1) (by omega) (by omega)
    (succ_le_two_pow_add n n' SO.c)
  refine h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 10)
  unfold lipPExp
  omega

/-- **`lipStepBound` at the point filter's bound, without `PB`**: with
`E = lipPExp h CG.c cV cH cS cO`,
`lipStepBound CG cV cH cS cO n n' b₀ (pfAllPB h n n' cO b₀) B4 B5 ≤
2^{E (n + n' + cO + 1)} (b₀ + 1)^E + 2 B4 + 2 B5`. -/
theorem lipStepBound_pfAllPB_le (h : CitedResults) (CG : GraphIsoCode GO)
    (cV cH cS cO n n' b₀ B4 B5 : ℕ) :
    lipStepBound CG cV cH cS cO n n' b₀ (pfAllPB h n n' cO b₀) B4 B5 ≤
      2 ^ (lipPExp h CG.c cV cH cS cO * (n + n' + cO + 1)) * (b₀ + 1) ^ lipPExp h CG.c cV cH cS cO +
        2 * B4 + 2 * B5 := by
  have h1 := lipStepBound_le_closedForm CG cV cH cS cO n n' b₀ (pfAllPB h n n' cO b₀) B4 B5
  have h3 := Nat.mul_le_mul_left (n + 1) (pfAllPB_le h n n' cO b₀)
  have h4 := two_pow_add_mul_le (a := lipStepExp CG.c cV cH cS cO) (f := pfAllExp h)
    (s := n + n' + cO + 1) (b := b₀ + 1) (m := n + 1) (by omega) (by omega)
    (succ_le_two_pow_add n n' cO)
  unfold lipPExp
  omega

/-- **Theorem 3, every executed transition for the point filter of the final theorem, without
`PB`**: under the hypotheses of `ShellStepBounds.lipCode_transition_le` for `P = h.P`, every
executed start and every executed resume transition of `lipCode BS MO CV CH CS CG h.P S` costs at
most `2^{E (n + n' + c + 1)} (b₀ + 1)^E + 2 B4 + 2 B5` instructions, `c = SO.c`,
`E = lipPExp h CG.c CV.c CH.c CS.c SO.c`. -/
theorem lipCode_transition_le_P (h : CitedResults) (BS : BalancedSplit)
    (MO : MembershipOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS h.PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co h.PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {B4 B5 : ℕ} (hsub : SubTimeLe S VO GO w B4 B5) :
    (∀ r', LipExecStart h.PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r' →
      (TopLevelW.lipCode BS MO CV CH CS CG h.P S).startTime w r' ≤
        2 ^ (lipPExp h CG.c CV.c CH.c CS.c SO.c * (n + n' + SO.c + 1)) *
          (b₀ + 1) ^ lipPExp h CG.c CV.c CH.c CS.c SO.c + 2 * B4 + 2 * B5) ∧
    (∀ r'' s a, LipExecResume h.PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' s a →
      (TopLevelW.lipCode BS MO CV CH CS CG h.P S).resumeTime w s a ≤
        2 ^ (lipPExp h CG.c CV.c CH.c CS.c SO.c * (n + n' + SO.c + 1)) *
          (b₀ + 1) ^ lipPExp h CG.c CV.c CH.c CS.c SO.c + 2 * B4 + 2 * B5) := by
  obtain ⟨hs, hr⟩ := lipCode_transition_le (CV := CV) (CH := CH) (CS := CS) (CG := CG) h.P S
    h.PF_validOut h.PF_pruned hG hG' h2 hGH hGH' w (pointFilterTimeLe_P h w G' hG hGH)
    (shellPointFilterTimeLe_P h w G' hG hGH) hsub
  have hB := lipStepBound_pfAllPB_le h CG CV.c CH.c CS.c SO.c n n' b₀ B4 B5
  exact ⟨fun r' hx => (hs r' hx).trans hB, fun r'' s a hx => (hr r'' s a hx).trans hB⟩

end Driver

end SingleExponentialLIP.WordRAM.PointFilterClosed
