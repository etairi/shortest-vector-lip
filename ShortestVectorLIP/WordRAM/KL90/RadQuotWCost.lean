import ShortestVectorLIP.WordRAM.KL90.RadQuotWTop2
import ShortestVectorLIP.WordRAM.KL90.CostW
import ShortestVectorLIP.Cost.PolyB.Step5Groups
import ShortestVectorLIP.Algorithm.KL90.SocleBridge
import ShortestVectorLIP.Tools.ExtractWitness

/-!
# [KL90] stage W9 on the word RAM: the running time of RadQ and `QuotientSolvableRadicalCode`

A polynomial bound on the instruction count `RadTopW.topTime C R Z F w gG gK` of P16(i) for every
normal `K` on the word RAM (`RadQuotWTop2.lean`), and the contract
`QuotientSolvableRadicalCode` of `WordRAM/OracleContracts.lean` for the oracle
`kl90SolvableRadicalOracle O hS sf hsf` (whose procedure is `radQuot O sf`). No result of the paper
is proved here.

## Method

* Level F (`radExecCall_len`, `radSusp_spec`, `radExecResume_bound`): every executed request
  `(S, K)` of RadQ from `(gG', gK')` has `|S| ≤ max |gG| L` and `|K| = |gK|`, `L = (2D)²`; every
  suspended state holds `S`, `T = radImages O S`, `C` with `|C| ≤ L` and `π(C)`; answers have at
  most `L` generators.
* The transition bounds are explicit functions of the sizes (`startG`, `resumeG`, `topG`). They are
  `PolyB` in **all** their size arguments jointly (`fun_prop`, from the `PolyB` lemmas of the toolkit
  and the cited bounds of `R`, `Z`, `F`), so no monotonicity of the toolkit costs is needed: the
  sizes along the run are bounded by polynomials in `N`, `|gG|`, `|gK|`.
* The driver takes at most `2 (N² + 2) (B + 34) + 10` instructions
  (`GMachineDriver.time_init_nodes_le_of_exec`, `execNodes_radCo_le`).

## Main results

* `exists_radQuot_bound`: one constant `c` with `topTime ≤ citedPolyBound c (N + |gG| + |gK|)` and
  `|radQuot O sf gG gK| ≤ citedPolyBound c (N + |gG| + |gK|)`, given cited bounds on the codes `R`
  (radical chain), `Z` (centralizers), `F` (socle factors) and the factor-length bound `SfLenOK sf`;
  its constant `radQuotConst …`, read off the proof by `extract_witness`
  (`Tools/ExtractWitness.lean`), and `radQuotConst_spec`.
* **`radQuotCode C R Z F hS hsf hR hZ hF hsfl : QuotientSolvableRadicalCode
  (kl90SolvableRadicalOracle O hS sf hsf)`**, with `radQuotCode_code` (proof `rfl`): the program is
  `RadTopW.program C R Z F`, which mentions only `C` and the code part of the transitions.
* `radQuotCodeCited`: the same for `kl90SolvableRadicalOracleCited O hFT hS` (the socle factors
  `kl90SocleFactors O` meet `SfLenOK` by `length_le_of_mem_sfRec`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F: sizes along the executed call tree -/

section LevelF

variable {O : MembershipOracle} {sf : SocleFactorsFn} {n : ℕ}

/-- **Executed requests** of RadQ: the group has at most `max |S₀| (2D)²` generators, the normal
subgroup exactly `|K₀|`. -/
theorem radExecCall_len {k k' : ℕ}
    {r₀ r : List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n))}
    (h : GMachine.ExecCall (radCo O sf) [] (fun _ => 1) (radQStep O sf) k r₀ k' r) :
    r.1.length ≤ max r₀.1.length ((n + n) * (n + n)) ∧ r.2.length = r₀.2.length := by
  induction h with
  | root => exact ⟨le_max_left _ _, rfl⟩
  | child _ hr ih =>
    rw [GMachine.execCalls, callsOf_radCo] at hr
    split_ifs at hr with htr
    · exact absurd hr List.not_mem_nil
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨(length_radReq_fst_le O sf _ _).trans (le_max_right _ _),
        (length_radReq_snd O sf _ _).trans ih.2⟩

/-- **Suspended states** of one level from `r = (S, K)`: `⟨S, radImages O S, radC O S K, π(C)⟩`. -/
theorem radSusp_spec
    (f : List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n)) → List (Equiv.Perm (Fin n)))
    (r : List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n)))
    {q : List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n))} {st : RadState n}
    (h : (q, st) ∈ GYield.suspensions (radResume O) f 1 (radStart O sf r)) :
    st.S = r.1 ∧ st.T = radImages O r.1 ∧ st.C = radC O r.1 r.2 ∧
      st.Cπ = (radC O r.1 r.2).map (radPi O sf r.1 r.2) := by
  unfold radStart at h
  split_ifs at h with htr
  · rw [GYield.suspensions_done] at h
    exact absurd h List.not_mem_nil
  · simp only [GYield.suspensions_succ_call, radResume, GYield.suspensions_done,
      List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Executed resume transitions**: the sizes of the state and of the answer. -/
theorem radExecResume_bound {k : ℕ} {r₀ r'' : List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n))}
    {st : RadState n} {a : List (Equiv.Perm (Fin n))}
    (h : GMachine.ExecResume (radCo O sf) [] (fun _ => 1) (radQStep O sf) k r₀ r'' st a) :
    st.S.length ≤ max r₀.1.length ((n + n) * (n + n)) ∧ st.T.length = st.S.length ∧
      st.C.length ≤ (n + n) * (n + n) ∧ st.Cπ.length = st.C.length ∧
      a.length ≤ (n + n) * (n + n) := by
  obtain ⟨k', r', hc, hs, ha⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ :=
    radSusp_spec (O := O) (sf := sf) (GMachine.fuelRec [] (radQStep O sf) k') r' hs
  refine ⟨by rw [h1]; exact (radExecCall_len hc).1, by rw [h2, h1, length_radImages],
    by rw [h3]; exact length_radC_le O _ _, by rw [h4, h3, List.length_map], ?_⟩
  rw [ha]
  exact length_radQ_le O sf k' r''

end LevelF

/-- **The factor-length bound** of a socle-factor procedure: every factor of `sf d S` has at most
`max |S| (2d)²` generators (true for `kl90SocleFactors O`, `kl90SocleFactors_len`). -/
def SfLenOK (sf : SocleFactorsFn) : Prop :=
  ∀ (d : ℕ) (S : List (Equiv.Perm (Fin d))), ∀ L ∈ sf d S, L.length ≤ max S.length ((d + d) * (d + d))

/-- The socle factors of stage S3 meet the factor-length bound. -/
theorem kl90SocleFactors_len (O : MembershipOracle) : SfLenOK (kl90SocleFactors O) :=
  fun d S L hL => length_le_of_mem_sfRec O (pnsFn O) (d * d + 1) S S L hL

/-! ### `PolyB` lemmas -/

section PolyBLemmas

variable {O : MembershipOracle} {α : Type*} {sz : SizeFun α}

/-- `FactFindW.time` is `PolyB`. -/
@[fun_prop]
theorem FactFindW.time_polyB (C : MembershipCode O) {N s l k : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) (hl : PolyB sz l) (hk : PolyB sz k) :
    PolyB sz (fun a => FactFindW.time C (N a) (s a) (l a) (k a)) := by
  unfold FactFindW.time FactFindW.bodyTime; fun_prop

/-- `FactFunW.time` is `PolyB`. -/
@[fun_prop]
theorem FactFunW.time_polyB (C : MembershipCode O) {n l : α → ℕ} (hn : PolyB sz n)
    (hl : PolyB sz l) : PolyB sz (fun a => FactFunW.time C (n a) (l a)) := by
  unfold FactFunW.time FactFunW.bodyTime FactFunW.workTime; fun_prop

/-- `FactFunW.scratch` is `PolyB`. -/
@[fun_prop]
theorem FactFunW.scratch_polyB (C : MembershipCode O) {n l : α → ℕ} (hn : PolyB sz n)
    (hl : PolyB sz l) : PolyB sz (fun a => FactFunW.scratch C (n a) (l a)) := by
  unfold FactFunW.scratch; fun_prop

/-- `FactPermListW.time` is `PolyB`. -/
@[fun_prop]
theorem FactPermListW.time_polyB (C : MembershipCode O) {n l k : α → ℕ} (hn : PolyB sz n)
    (hl : PolyB sz l) (hk : PolyB sz k) :
    PolyB sz (fun a => FactPermListW.time C (n a) (l a) (k a)) := by
  unfold FactPermListW.time FactPermListW.stepTime PermFnW.time; fun_prop

/-- `FactPermListW.alloc` is `PolyB`. -/
@[fun_prop]
theorem FactPermListW.alloc_polyB {n k : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) :
    PolyB sz (fun a => FactPermListW.alloc (n a) (k a)) := by
  unfold FactPermListW.alloc; fun_prop

/-- A cited bound on the radical chain code makes its time `PolyB`. -/
theorem radQ_R_polyB {R : RadImagesCodeW O} {cR : ℕ}
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s)) {n s : α → ℕ} (hn : PolyB sz n)
    (hs : PolyB sz s) : PolyB sz (fun a => R.time (n a) (s a)) :=
  (citedPolyBound_polyB cR (hn.add hs)).mono fun _ => hR _ _

/-- A cited bound on the centralizer code makes its time `PolyB`. -/
theorem radQ_Z_polyB {Z : CentralizerCodeW O} {cZ : ℕ}
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h)) {n s h : α → ℕ}
    (hn : PolyB sz n) (hs : PolyB sz s) (hh : PolyB sz h) :
    PolyB sz (fun a => Z.time (n a) (s a) (h a)) :=
  (citedPolyBound_polyB cZ ((hn.add hs).add hh)).mono fun _ => hZ _ _ _

/-- A cited bound on the socle-factor code makes its time `PolyB`. -/
theorem radQ_F_polyB {sf : SocleFactorsFn} {F : SocleFactorsCodeW O sf} {cF : ℕ}
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) {d s : α → ℕ} (hd : PolyB sz d)
    (hs : PolyB sz s) : PolyB sz (fun a => F.time (d a) (s a)) :=
  (citedPolyBound_polyB cF (hd.add hs)).mono fun _ => hF _ _

end PolyBLemmas

/-- A polynomial bound `A (x + 1)^e` is a bound `citedPolyBound c x`. -/
theorem radQ_le_citedPolyBound_of_le {A e x y : ℕ} (h : y ≤ A * (x + 1) ^ e) :
    y ≤ citedPolyBound (max 1 (max A e)) x := by
  unfold citedPolyBound
  set c := max 1 (max A e) with hc
  have h1 : 1 ≤ c := le_max_left _ _
  have hA : A ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : e ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  calc y ≤ A * (x + 1) ^ e := h
    _ ≤ c ^ c * (x + 1) ^ c := by
      gcongr
      · exact le_trans hA (by
          calc c = c ^ 1 := (pow_one c).symm
            _ ≤ c ^ c := Nat.pow_le_pow_right h1 h1)
    _ = (c * (x + 1)) ^ c := (mul_pow c (x + 1) c).symm

/-- Raising the instruction bound of a contract in the `CitedRun` shape. -/
theorem radQ_citedRun_mono {r w : ℕ} {code : Code .standard r} {x : Data r} {fr : Fin r}
    {keep : List (Fin r)} {f T T' : ℕ} {out : Data r → Prop}
    (h : CitedRun w code x fr keep f T out) (hT : T ≤ T') : CitedRun w code x fr keep f T' out := by
  obtain ⟨y, ⟨k, hk, he⟩, hout, h1, h2, h3, h4⟩ := h
  exact ⟨y, ⟨k, hk.trans hT, he⟩, hout, h1, by omega, h3, h4⟩

/-- The size of the input of P16 in closed form. -/
theorem radQ_permListsSize {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gK] = N + gG.length + gK.length := by
  simp only [permListsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-! ### The transition bounds in the sizes -/

section Bounds

variable {O : MembershipOracle} {sf : SocleFactorsFn} (C : MembershipCode O)
  (R : RadImagesCodeW O) (Z : CentralizerCodeW O) (F : SocleFactorsCodeW O sf)

/-- The bound of the start transition in the degree `D`, `|S| = s`, `|K| = k`, `|C_X(Y)| = cy`,
`|C| = c` and the factor length `l`. -/
def startG (D s k cy c l : ℕ) : ℕ :=
  RadW.preTime C R D s k + RadW.preAlloc C R D s k + TrivBW.time D k + RadW.trivTime C D s +
    RadW.trivAlloc C D s + (Z.time D s k + Z.time D s cy + F.time D c + 30) +
    RadW.factTime C D l c k + RadW.factAlloc D c k + FactFunW.scratch C D l + 10

theorem startTime_eq {D : ℕ} (S K : List (Equiv.Perm (Fin D))) :
    RadW.startTime C R Z F S K = startG C R Z F D S.length K.length (radCY O S K).length
      (radC O S K).length (RadW.factLen (sf D (radC O S K))) := by
  unfold RadW.startTime RadW.zzfTime RadW.zzfAlloc startG
  rw [length_radImages, length_radPsiK]

/-- The bound of the resume transition in the degree `D` and the sizes of `C`, `π(C)`, the answer,
`S`, `T` and the two pullbacks. -/
def resumeG (D c cp u s t v q : ℕ) : ℕ :=
  PreimageGensW.time C D D c cp u + PreimageGensW.alloc C D D c cp u +
    PreimageGensW.time C D D s t v + PreimageGensW.alloc C D D s t v +
    PruneW.time C D q + PruneW.alloc C D q + 60

theorem resumeTime_eq {D : ℕ} (st : RadState D) (Rl : List (Equiv.Perm (Fin D))) :
    RadW.resumeTime C st Rl = resumeG C D st.C.length st.Cπ.length Rl.length st.S.length
      st.T.length (preimageGens O st.C st.Cπ Rl).length
      (preimageGens O st.S st.T (preimageGens O st.C st.Cπ Rl)).length := rfl

/-- The bound of the top level without the driver, in `N`, `|gG|`, `|gK|` and the size `u` of the
answer. -/
def topG (N g k u : ℕ) : ℕ :=
  RadTopW.embTime C N g k + RadTopW.embAlloc C N g k + PreimageGensW.time C N (N + N * N) g g u +
    PreimageGensW.alloc C N (N + N * N) g g u + N * N + 80

/-- The size of a six-tuple. -/
def radSz6 : SizeFun (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2

/-- The size of an eight-tuple. -/
def radSz8 : SizeFun (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + p.2.2.2.2.2.2.1 +
    p.2.2.2.2.2.2.2

/-- The size of a four-tuple. -/
def radSz4 : SizeFun (ℕ × ℕ × ℕ × ℕ) := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2

/-- The size of a triple. -/
def radSz3 : SizeFun (ℕ × ℕ × ℕ) := fun p => p.1 + p.2.1 + p.2.2

variable {C R Z F}

theorem startG_polyB {cR cZ cF : ℕ} (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) :
    PolyB radSz6 (fun p => startG C R Z F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have h1 : PolyB radSz6 (fun p => p.1) := PolyB.of_le_size fun p => by simp only [radSz6]; omega
  have h2 : PolyB radSz6 (fun p => p.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz6]; omega
  have h3 : PolyB radSz6 (fun p => p.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz6]; omega
  have h4 : PolyB radSz6 (fun p => p.2.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz6]; omega
  have h5 : PolyB radSz6 (fun p => p.2.2.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz6]; omega
  have h6 : PolyB radSz6 (fun p => p.2.2.2.2.2) :=
    PolyB.of_le_size fun p => by simp only [radSz6]; omega
  have hRt := radQ_R_polyB hR h1 h2
  have hZ1 := radQ_Z_polyB hZ h1 h2 h3
  have hZ2 := radQ_Z_polyB hZ h1 h2 h4
  have hFt := radQ_F_polyB hF h1 h5
  unfold startG RadW.preTime RadW.preAlloc RadW.trivTime RadW.trivAlloc RadW.factTime
    RadW.factAlloc
  fun_prop

theorem resumeG_polyB :
    PolyB radSz8 (fun p => resumeG C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  have h1 : PolyB radSz8 (fun p => p.1) := PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h2 : PolyB radSz8 (fun p => p.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h3 : PolyB radSz8 (fun p => p.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h4 : PolyB radSz8 (fun p => p.2.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h5 : PolyB radSz8 (fun p => p.2.2.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h6 : PolyB radSz8 (fun p => p.2.2.2.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h7 : PolyB radSz8 (fun p => p.2.2.2.2.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  have h8 : PolyB radSz8 (fun p => p.2.2.2.2.2.2.2) :=
    PolyB.of_le_size fun p => by simp only [radSz8]; omega
  unfold resumeG
  fun_prop

theorem topG_polyB : PolyB radSz4 (fun p => topG C p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h1 : PolyB radSz4 (fun p => p.1) := PolyB.of_le_size fun p => by simp only [radSz4]; omega
  have h2 : PolyB radSz4 (fun p => p.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz4]; omega
  have h3 : PolyB radSz4 (fun p => p.2.2.1) :=
    PolyB.of_le_size fun p => by simp only [radSz4]; omega
  have h4 : PolyB radSz4 (fun p => p.2.2.2) :=
    PolyB.of_le_size fun p => by simp only [radSz4]; omega
  unfold topG RadTopW.embTime RadTopW.embAlloc
  fun_prop

end Bounds

/-! ### The closed bound -/

/-- `D = N + N²`. -/
def radD (N : ℕ) : ℕ := N + N * N

/-- `L = (2D)²`. -/
def radLL (N : ℕ) : ℕ := (radD N + radD N) * (radD N + radD N)

/-- The uniform bound on the executed transitions, for the constants of `startG` and `resumeG`. -/
def radB (A1 e1 A2 e2 N g k : ℕ) : ℕ :=
  A1 * (radD N + g + k + 4 * radLL N + 1) ^ e1 + A2 * (radD N + 2 * g + 10 * radLL N + 1) ^ e2

/-- **The closed bound of P16** in `N`, `|gG| = g`, `|gK| = k`: the top level, the driver with at
most `N² + 2` executed calls, and the output size. -/
def radPhi (A1 e1 A2 e2 A3 e3 N g k : ℕ) : ℕ :=
  A3 * (N + g + k + radLL N + 1) ^ e3 + 2 * (N * N + 2) * (radB A1 e1 A2 e2 N g k + 34) + 10 +
    (radLL N + (N + radD N) * (N + radD N))

section Final

variable {O : MembershipOracle} {sf : SocleFactorsFn} {C : MembershipCode O}
  {R : RadImagesCodeW O} {Z : CentralizerCodeW O} {F : SocleFactorsCodeW O sf}

/-- **Output size** of `radQuot`: at most `(2D)² + (N + D)²` generators. -/
theorem radQuot_length_le {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    (radQuot O sf gG gK).length ≤ radLL N + (N + radD N) * (N + radD N) := by
  unfold radQuot preimageGens
  rw [List.length_append, List.length_map]
  have h1 := length_radQ_le O sf (N * N + 1) (gG.map (radEmb N), gK.map (radEmb N))
  have h2 := length_kernelGens_le O gG (gG.map (radEmb N))
  exact Nat.add_le_add h1 h2

set_option maxHeartbeats 4000000 in
/-- **The running time of P16 on the word RAM** is at most `radPhi … N |gG| |gK|`, at every width,
for the constants of the `PolyB` bounds of `startG`, `resumeG`, `topG`. -/
theorem topTime_le_radPhi (hsfl : SfLenOK sf) {A1 e1 A2 e2 A3 e3 : ℕ}
    (h1 : ∀ p, (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      startG C R Z F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) p ≤
        A1 * (radSz6 p + 1) ^ e1)
    (h2 : ∀ p, (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => resumeG C p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) p ≤ A2 * (radSz8 p + 1) ^ e2)
    (h3 : ∀ p, (fun p : ℕ × ℕ × ℕ × ℕ => topG C p.1 p.2.1 p.2.2.1 p.2.2.2) p ≤
      A3 * (radSz4 p + 1) ^ e3)
    (w : ℕ) {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    RadTopW.topTime C R Z F w gG gK ≤ radPhi A1 e1 A2 e2 A3 e3 N gG.length gK.length := by
  have hLL : radLL N = (N + N * N + (N + N * N)) * (N + N * N + (N + N * N)) := rfl
  have hD : radD N = N + N * N := rfl
  have hstart : ∀ r', GMachine.ExecStart (radCo O sf) [] (fun _ => 1) (radQStep O sf)
      (N * N + 1) (RadTopW.radTopReq gG gK) r' →
      (RadW.radTrans C R Z F (N + N * N)).startTime w r' ≤
        radB A1 e1 A2 e2 N gG.length gK.length := by
    rintro ⟨S, K⟩ ⟨k', hc⟩
    obtain ⟨hl1, hl2⟩ := radExecCall_len hc
    simp only [List.length_map] at hl1 hl2
    have hl1' : S.length ≤ gG.length + radLL N :=
      hl1.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    show RadW.startTime C R Z F S K ≤ _
    rw [startTime_eq]
    have hcy := length_radCY_le O S K
    have hcc := length_radC_le O S K
    have hl : RadW.factLen (sf (N + N * N) (radC O S K)) ≤ radLL N :=
      RadW.factLen_le _ fun L hL => (hsfl _ _ L hL).trans (max_le hcc le_rfl)
    have hp := h1 (N + N * N, S.length, K.length, (radCY O S K).length, (radC O S K).length,
      RadW.factLen (sf (N + N * N) (radC O S K)))
    simp only [radSz6] at hp
    refine hp.trans (le_trans ?_ (Nat.le_add_right _ _))
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    omega
  have hresume : ∀ r'' st a, GMachine.ExecResume (radCo O sf) [] (fun _ => 1) (radQStep O sf)
      (N * N + 1) (RadTopW.radTopReq gG gK) r'' st a →
      (RadW.radTrans C R Z F (N + N * N)).resumeTime w st a ≤
        radB A1 e1 A2 e2 N gG.length gK.length := by
    intro r'' st a hr
    obtain ⟨hS, hT, hC, hCp, ha⟩ := radExecResume_bound hr
    simp only [List.length_map] at hS
    have hS' : st.S.length ≤ gG.length + radLL N :=
      hS.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    show RadW.resumeTime C st a ≤ _
    refine le_trans (le_of_eq (resumeTime_eq C st a)) ?_
    have hv : (preimageGens O st.C st.Cπ a).length ≤ a.length + radLL N := by
      unfold preimageGens
      rw [List.length_append, List.length_map]
      have := length_kernelGens_le O st.C st.Cπ
      omega
    have hq := length_radPull_input_le O st.S st.T st.C st.Cπ a
    have hp := h2 (N + N * N, st.C.length, st.Cπ.length, a.length, st.S.length, st.T.length,
      (preimageGens O st.C st.Cπ a).length,
      (preimageGens O st.S st.T (preimageGens O st.C st.Cπ a)).length)
    simp only [radSz8] at hp
    refine hp.trans (le_trans ?_ (Nat.le_add_left _ _))
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    omega
  have hdrv := GMachineDriver.time_init_nodes_le_of_exec (RadW.radTrans C R Z F (N + N * N)) []
    (radCo_computes (O := O) (sf := sf)) w hstart hresume
  have hN := execNodes_radCo_le (O := O) (sf := sf) (N * N + 1) (RadTopW.radTopReq gG gK)
  have hmul : 2 * GMachine.execNodes (radCo O sf) [] (fun _ => 1) (radQStep O sf) (N * N + 1)
      (RadTopW.radTopReq gG gK) * (radB A1 e1 A2 e2 N gG.length gK.length + 34) ≤
      2 * (N * N + 2) * (radB A1 e1 A2 e2 N gG.length gK.length + 34) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdrv' : RadTopW.drvTime C R Z F w gG gK ≤
      2 * GMachine.execNodes (radCo O sf) [] (fun _ => 1) (radQStep O sf) (N * N + 1)
        (RadTopW.radTopReq gG gK) * (radB A1 e1 A2 e2 N gG.length gK.length + 34) + 10 := hdrv
  have hu := length_radQ_le O sf (N * N + 1) (RadTopW.radTopReq gG gK)
  have hp := h3 (N, gG.length, gK.length, (radQ O sf (N * N + 1) (RadTopW.radTopReq gG gK)).length)
  simp only [radSz4] at hp
  have hp' : A3 * (N + gG.length + gK.length +
      (radQ O sf (N * N + 1) (RadTopW.radTopReq gG gK)).length + 1) ^ e3 ≤
      A3 * (N + gG.length + gK.length + radLL N + 1) ^ e3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have htop : RadTopW.topTime C R Z F w gG gK = topG C N gG.length gK.length
      (radQ O sf (N * N + 1) (RadTopW.radTopReq gG gK)).length +
      RadTopW.drvTime C R Z F w gG gK := by
    unfold RadTopW.topTime RadTopW.runTime topG
    omega
  unfold radPhi
  omega

/-- **The polynomial bound of P16**: one constant `c` bounding the instruction count and the
output size by `citedPolyBound c (N + |gG| + |gK|)`, given cited bounds on `R`, `Z`, `F` and the
factor-length bound. -/
theorem exists_radQuot_bound (C : MembershipCode O) (R : RadImagesCodeW O)
    (Z : CentralizerCodeW O) (F : SocleFactorsCodeW O sf) {cR cZ cF : ℕ}
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) (hsfl : SfLenOK sf) :
    ∃ c, ∀ (w N : ℕ) (gG gK : List (Equiv.Perm (Fin N))),
      RadTopW.topTime C R Z F w gG gK ≤ citedPolyBound c (N + gG.length + gK.length) ∧
      (radQuot O sf gG gK).length ≤ citedPolyBound c (N + gG.length + gK.length) := by
  obtain ⟨A1, e1, h1⟩ := startG_polyB (C := C) (R := R) (Z := Z) (F := F) hR hZ hF
  obtain ⟨A2, e2, h2⟩ := resumeG_polyB (C := C)
  obtain ⟨A3, e3, h3⟩ := topG_polyB (C := C)
  have hΦ : PolyB radSz3 (fun p => radPhi A1 e1 A2 e2 A3 e3 p.1 p.2.1 p.2.2) := by
    have q1 : PolyB radSz3 (fun p => p.1) :=
      PolyB.of_le_size fun p => by simp only [radSz3]; omega
    have q2 : PolyB radSz3 (fun p => p.2.1) :=
      PolyB.of_le_size fun p => by simp only [radSz3]; omega
    have q3 : PolyB radSz3 (fun p => p.2.2) :=
      PolyB.of_le_size fun p => by simp only [radSz3]; omega
    unfold radPhi radB radLL radD
    fun_prop
  obtain ⟨A, e, hA⟩ := hΦ
  refine ⟨max 1 (max A e), fun w N gG gK => ?_⟩
  have hb := hA (N, gG.length, gK.length)
  simp only [radSz3] at hb
  have hc := radQ_le_citedPolyBound_of_le hb
  refine ⟨(topTime_le_radPhi hsfl h1 h2 h3 w gG gK).trans hc, ?_⟩
  refine (radQuot_length_le gG gK).trans (le_trans ?_ hc)
  unfold radPhi
  omega

/-- **The constant of the polynomial bound of P16**: the witness of
`exists_radQuot_bound C R Z F hR hZ hF hsfl`, read off its proof by `extract_witness` (a computable
term in the codes and the constants of their bounds); `radQuotConst_spec` is its bound. -/
extract_witness radQuotConst (C : MembershipCode O) (R : RadImagesCodeW O)
    (Z : CentralizerCodeW O) (F : SocleFactorsCodeW O sf) {cR cZ cF : ℕ}
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) (hsfl : SfLenOK sf) :=
  exists_radQuot_bound C R Z F hR hZ hF hsfl

end Final

/-! ### The contract -/

section Contract

variable {O : MembershipOracle} {sf : SocleFactorsFn}

/-- **[KL90, P16(i)] for every normal `K` on the word RAM** (`QuotientSolvableRadicalCode`), for the
oracle `kl90SolvableRadicalOracle O hS sf hsf` (procedure `radQuot O sf`), from the membership code
`C`, the radical chain code `R`, the centralizer code `Z` and the socle-factor code `F` with cited
polynomial bounds, and the factor-length bound of `sf`. The constant `c` is `radQuotConst …`, read
off the proof of `exists_radQuot_bound`; the program `RadTopW.program C R Z F` does not depend on
it. -/
def radQuotCode (C : MembershipCode O) (R : RadImagesCodeW O)
    (Z : CentralizerCodeW O) (F : SocleFactorsCodeW O sf) (hS : SchreierConjecture)
    (hsf : SocleFactorsSpec sf) {cR cZ cF : ℕ}
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) (hsfl : SfLenOK sf) :
    QuotientSolvableRadicalCode (kl90SolvableRadicalOracle O hS sf hsf) where
  r := 14 + (RadW.radCodeData C R Z F).r + 32 + (16 + PreimageGensW.bk C)
  code := RadTopW.program C R Z F
  pG := RadTopW.pG
  pK := RadTopW.pK
  beta := RadTopW.beta
  half := RadTopW.half
  frontier := RadTopW.frontier
  res := RadTopW.res
  roles_nodup := by simp
  c := radQuotConst C R Z F hR hZ hF hsfl
  run_size := fun gG gK => by
    rw [radQ_permListsSize]
    exact (radQuotConst_spec C R Z F hR hZ hF hsfl 0 _ gG gK).2
  exec := fun {w} x {N f} {gG gK} hw hbeta hhalf hf hG hK hfit => by
    have hb := (radQuotConst_spec C R Z F hR hZ hF hsfl w N gG gK).1
    rw [radQ_permListsSize] at hfit ⊢
    exact radQ_citedRun_mono
      (RadTopW.exec C R Z F x hw hbeta hhalf hf hG hK (hfit.of_le (by omega))) hb

/-- **One fixed program**: the program of `radQuotCode` is `RadTopW.programOf` of the membership
code and the code part of the transitions (proof `rfl`); it does not depend on the constant `c`,
the certificates or any instance data. -/
theorem radQuotCode_code (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)
    (F : SocleFactorsCodeW O sf) (hS : SchreierConjecture) (hsf : SocleFactorsSpec sf)
    {cR cZ cF : ℕ} (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) (hsfl : SfLenOK sf) :
    (radQuotCode C R Z F hS hsf hR hZ hF hsfl).code =
      RadTopW.programOf C (RadW.radCodeData C R Z F) :=
  rfl

/-- **[KL90, P16(i)] for every normal `K` on the word RAM**, for the oracle
`kl90SolvableRadicalOracleCited O hFT hS` (socle factors `kl90SocleFactors O`, given Feit–Thompson
and Schreier's conjecture). -/
def radQuotCodeCited (O : MembershipOracle) (hFT : FeitThompson)
    (hS : SchreierConjecture) (C : MembershipCode O) (R : RadImagesCodeW O)
    (Z : CentralizerCodeW O) (F : SocleFactorsCodeW O (kl90SocleFactors O)) {cR cZ cF : ℕ}
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) :
    QuotientSolvableRadicalCode (kl90SolvableRadicalOracleCited O hFT hS) :=
  radQuotCode C R Z F hS (kl90SocleFactors_spec O hFT hS) hR hZ hF (kl90SocleFactors_len O)

/-- The program of `radQuotCodeCited` (proof `rfl`). -/
theorem radQuotCodeCited_code (O : MembershipOracle) (hFT : FeitThompson)
    (hS : SchreierConjecture) (C : MembershipCode O) (R : RadImagesCodeW O)
    (Z : CentralizerCodeW O) (F : SocleFactorsCodeW O (kl90SocleFactors O)) {cR cZ cF : ℕ}
    (hR : ∀ n s, R.time n s ≤ citedPolyBound cR (n + s))
    (hZ : ∀ n s h, Z.time n s h ≤ citedPolyBound cZ (n + s + h))
    (hF : ∀ d s, F.time d s ≤ citedPolyBound cF (d + s)) :
    (radQuotCodeCited O hFT hS C R Z F hR hZ hF).code =
      RadTopW.programOf C (RadW.radCodeData C R Z F) :=
  rfl

end Contract

end ShortestVectorLIP.WordRAM.KL90W
