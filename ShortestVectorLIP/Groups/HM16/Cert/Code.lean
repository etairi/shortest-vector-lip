import ShortestVectorLIP.Groups.HM16.Cert.Count

/-!
# The orbit-product certificate: a verified checker over `𝔽_p^n`

A kernel-evaluable checker for the orbit-product certificates of `Cert/Count.lean`, with its
soundness proof. Vectors of `𝔽_p^n` are coded by natural numbers `x < p ^ n` (base-`p` digits,
coordinate `i` is digit `i`). Matrices are lists of rows. All functions use structural recursion
only, so that `decide +kernel` evaluates them with the kernel's GMP arithmetic on `Nat`.

* `certMulVec p n rows x` is the code of `M x`; `certMulVec_spec` proves it correct
  against `Matrix.mulVec`.
* `certOrbit f gens fuel v` is a depth-first orbit search with a bitset (a `Nat`) of the points
  seen. `certOrbit_sound`: it returns a duplicate-free list of points, each reachable from `v`.
* `CertData3.check` checks a size-3 certificate and `CertData3.sound` turns a successful check
  into bases and pairwise non-equivalence of `(v₁, v₂, wₖ)` for every subgroup
  `G ≤ GL(𝔽_p^n)` that contains the generators and has `|G| ≤ n₁ n₂ m`.
* `CertData2.check`, `CertData2.sound`: the size-2 version.
-/

namespace ShortestVectorLIP.HM16

open Matrix

/-! ### Codes of vectors and matrices -/

/-- The first `k` base-`p` digits of `x`, least significant first. -/
def certDigits (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % p :: certDigits p k (x / p)

/-- `∑ aᵢ bᵢ` over two lists (truncated to the shorter one). -/
def certDot : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + certDot as bs
  | _, _ => 0

/-- `d₀ + p d₁ + p² d₂ + ⋯`. -/
def certOfDigits (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + p * certOfDigits p ds

/-- Matrix–vector product on codes. The matrix is the list of its rows. -/
def certMulVec (p n : ℕ) (rows : List (List ℕ)) (x : ℕ) : ℕ :=
  certOfDigits p (rows.map fun r => certDot r (certDigits p n x) % p)

/-- The vector of `𝔽_p^n` with code `x`. -/
def certVec (p n x : ℕ) : Fin n → ZMod p := fun i => ((x / p ^ (i : ℕ) % p : ℕ) : ZMod p)

/-- The matrix with rows `rows`. -/
def certMat (p n : ℕ) (rows : List (List ℕ)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (((rows.getD i []).getD j 0 : ℕ) : ZMod p)

/-- `rows` is an `n × n` matrix. -/
def certShape (n : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.length == n && rows.all fun r => r.length == n

theorem certDigits_length (p k x : ℕ) : (certDigits p k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [certDigits, ih]

theorem certDigits_getD (p k x j : ℕ) (hj : j < k) :
    (certDigits p k x).getD j 0 = x / p ^ j % p := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [certDigits]
    | succ j =>
      rw [certDigits, List.getD_cons_succ, ih _ _ (by omega), Nat.div_div_eq_div_mul,
        pow_succ']

theorem certDot_eq (k : ℕ) (r ds : List ℕ) (hr : r.length = k) (hds : ds.length = k) :
    certDot r ds = ∑ j : Fin k, r.getD j 0 * ds.getD j 0 := by
  induction k generalizing r ds with
  | zero =>
    rw [List.length_eq_zero_iff.1 hr]
    simp [certDot]
  | succ k ih =>
    match r, ds, hr, hds with
    | a :: as, b :: bs, hr, hds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hr hds
      rw [Fin.sum_univ_succ, certDot, ih as bs hr hds]
      simp

theorem certOfDigits_lt (p : ℕ) (ds : List ℕ) (hds : ∀ d ∈ ds, d < p) :
    certOfDigits p ds < p ^ ds.length := by
  induction ds with
  | nil => simp [certOfDigits]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hR := ih fun e he => hds e (by simp [he])
    rw [certOfDigits, List.length_cons, pow_succ']
    calc d + p * certOfDigits p ds < p * (certOfDigits p ds + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ p * p ^ ds.length := Nat.mul_le_mul_left _ hR

theorem certOfDigits_digit (p : ℕ) (hp : 0 < p) (ds : List ℕ) (hds : ∀ d ∈ ds, d < p)
    (j : ℕ) : certOfDigits p ds / p ^ j % p = ds.getD j 0 := by
  induction ds generalizing j with
  | nil => simp [certOfDigits]
  | cons d ds ih =>
    have hd := hds d (by simp)
    have ih' := ih (fun e he => hds e (by simp [he]))
    cases j with
    | zero =>
      simp only [certOfDigits, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ j =>
      rw [certOfDigits, List.getD_cons_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hd, Nat.zero_add, ih']

/-- Two codes below `p ^ n` with the same first `n` digits are equal. -/
theorem certCode_eq_of_digits (p : ℕ) (hp : 0 < p) (n : ℕ) (x y : ℕ) (hx : x < p ^ n)
    (hy : y < p ^ n) (h : ∀ i < n, x / p ^ i % p = y / p ^ i % p) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : x / p = y / p := by
      refine ih _ _ ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]; exact hx
      · rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]; exact hy
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, hq, h0]

theorem certVec_injOn (p : ℕ) [NeZero p] (n x y : ℕ) (hx : x < p ^ n) (hy : y < p ^ n)
    (h : certVec p n x = certVec p n y) : x = y := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  refine certCode_eq_of_digits p hp n x y hx hy fun i hi => ?_
  have := congrFun h ⟨i, hi⟩
  simp only [certVec] at this
  have := congrArg ZMod.val this
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at this

theorem certShape_spec {n : ℕ} {rows : List (List ℕ)} (h : certShape n rows = true) :
    rows.length = n ∧ ∀ r ∈ rows, r.length = n := by
  simp only [certShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

/-- **Correctness of `certMulVec`.** -/
theorem certMulVec_spec (p n : ℕ) [NeZero p] (rows : List (List ℕ))
    (hrows : certShape n rows = true) (x : ℕ) :
    certMulVec p n rows x < p ^ n ∧
      certVec p n (certMulVec p n rows x) = certMat p n rows *ᵥ certVec p n x := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨hlen, hrow⟩ := certShape_spec hrows
  set f : List ℕ → ℕ := fun r => certDot r (certDigits p n x) % p
  have hds : ∀ d ∈ rows.map f, d < p := by
    intro d hd
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hd
    exact Nat.mod_lt _ hp
  refine ⟨?_, ?_⟩
  · have := certOfDigits_lt p _ hds
    rwa [List.length_map, hlen] at this
  · funext i
    have hi : (i : ℕ) < rows.length := by rw [hlen]; exact i.2
    have hi' : (i : ℕ) < (rows.map f).length := by rw [List.length_map]; exact hi
    show ((certOfDigits p (rows.map f) / p ^ (i : ℕ) % p : ℕ) : ZMod p) =
      ∑ j, certMat p n rows i j * certVec p n x j
    rw [certOfDigits_digit p hp _ hds, List.getD_eq_getElem _ _ hi', List.getElem_map]
    show ((certDot rows[(i : ℕ)] (certDigits p n x) % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, certDot_eq n _ _ (hrow _ (List.getElem_mem hi))
      (certDigits_length p n x), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, certDigits_getD p n x j j.2]
    simp only [certMat, Matrix.of_apply, certVec, List.getD_eq_getElem _ _ hi]

/-! ### Orbit search -/

/-- Insert `y` into the search state `(seen, found, stack)` if it is new. -/
def certIns (y seen : ℕ) (found stack : List ℕ) : ℕ × List ℕ × List ℕ :=
  bif seen.testBit y then (seen, found, stack) else (seen ||| 2 ^ y, y :: found, y :: stack)

/-- Insert the images of `x` under all generators. -/
def certPush {α : Type*} (f : α → ℕ → ℕ) (x : ℕ) :
    List α → ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ
  | [], st => st
  | g :: gs, (seen, found, stack) => certPush f x gs (certIns (f g x) seen found stack)

/-- The main loop of the orbit search, with `fuel` steps. -/
def certLoop {α : Type*} (f : α → ℕ → ℕ) (gens : List α) :
    ℕ → ℕ × List ℕ × List ℕ → List ℕ
  | 0, (_, found, _) => found
  | _ + 1, (_, found, []) => found
  | k + 1, (seen, found, x :: stack) => certLoop f gens k (certPush f x gens (seen, found, stack))

/-- Depth-first orbit search from `v` under the maps `f g`, `g ∈ gens`. -/
def certOrbit {α : Type*} (f : α → ℕ → ℕ) (gens : List α) (fuel v : ℕ) : List ℕ :=
  certLoop f gens fuel (2 ^ v, [v], [v])

section Orbit

variable {α : Type*} (f : α → ℕ → ℕ) (P : ℕ → Prop)

/-- Invariant of the orbit search. -/
def CertInv (st : ℕ × List ℕ × List ℕ) : Prop :=
  st.2.1.Nodup ∧ (∀ y ∈ st.2.1, P y ∧ st.1.testBit y = true) ∧ ∀ y ∈ st.2.2, P y

theorem certIns_inv (y seen : ℕ) (found stack : List ℕ) (hy : P y)
    (h : CertInv P (seen, found, stack)) : CertInv P (certIns y seen found stack) := by
  obtain ⟨hnd, hfound, hstack⟩ := h
  unfold certIns
  cases hb : seen.testBit y with
  | true => exact ⟨hnd, hfound, hstack⟩
  | false =>
    refine ⟨List.nodup_cons.2 ⟨fun hmem => ?_, hnd⟩, fun z hz => ?_, fun z hz => ?_⟩
    · have := (hfound y hmem).2; rw [hb] at this; exact Bool.false_ne_true this
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hy, by simp [Nat.testBit_or]⟩
      · exact ⟨(hfound z hz).1, by simp [Nat.testBit_or, (hfound z hz).2]⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact hstack z hz

theorem certPush_inv (x : ℕ) (gens : List α) (hgen : ∀ g ∈ gens, P (f g x))
    (st : ℕ × List ℕ × List ℕ) (h : CertInv P st) : CertInv P (certPush f x gens st) := by
  induction gens generalizing st with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨seen, found, stack⟩ := st
    exact ih (fun g' hg' => hgen g' (by simp [hg'])) _
      (certIns_inv P _ _ _ _ (hgen g (by simp)) h)

theorem certLoop_inv (gens : List α) (hgen : ∀ g ∈ gens, ∀ x, P x → P (f g x)) (fuel : ℕ)
    (st : ℕ × List ℕ × List ℕ) (h : CertInv P st) :
    (certLoop f gens fuel st).Nodup ∧ ∀ y ∈ certLoop f gens fuel st, P y := by
  induction fuel generalizing st with
  | zero =>
    obtain ⟨seen, found, stack⟩ := st
    exact ⟨h.1, fun y hy => (h.2.1 y hy).1⟩
  | succ k ih =>
    obtain ⟨seen, found, stack⟩ := st
    cases stack with
    | nil => exact ⟨h.1, fun y hy => (h.2.1 y hy).1⟩
    | cons x stack =>
      have hx : P x := h.2.2 x (by simp)
      refine ih _ (certPush_inv f P x gens (fun g hg => hgen g hg x hx) _ ?_)
      exact ⟨h.1, h.2.1, fun y hy => h.2.2 y (by simp [hy])⟩

/-- **Soundness of the orbit search**: if `P v` and every generator map preserves `P`, the
result is a duplicate-free list of points satisfying `P`. -/
theorem certOrbit_sound (gens : List α) (hgen : ∀ g ∈ gens, ∀ x, P x → P (f g x))
    (fuel v : ℕ) (hv : P v) :
    (certOrbit f gens fuel v).Nodup ∧ ∀ y ∈ certOrbit f gens fuel v, P y :=
  certLoop_inv f P gens hgen fuel _
    ⟨List.nodup_singleton v, fun y hy => by
      rw [List.mem_singleton.1 hy]; exact ⟨hv, Nat.testBit_two_pow_self⟩,
      fun y hy => by rw [List.mem_singleton.1 hy]; exact hv⟩

end Orbit

/-! ### Certificates over `𝔽_p^n` -/

section Linear

variable (p n : ℕ)

/-- The coordinate space `𝔽_p^n`. -/
abbrev CertV : Type := Fin n → ZMod p

instance certV_linearEquiv_finite [NeZero p] : Finite (CertV p n ≃ₗ[ZMod p] CertV p n) :=
  Finite.of_injective (fun g : CertV p n ≃ₗ[ZMod p] CertV p n => (g : CertV p n → CertV p n))
    DFunLike.coe_injective

/-- The matrix `rows` acts as an element of `G`. -/
def CertActs (G : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n)) (rows : List (List ℕ)) : Prop :=
  ∃ g ∈ G, ∀ v, g v = certMat p n rows *ᵥ v

/-- Data of a size-3 orbit-product certificate over `𝔽_p^n`. -/
structure CertData3 where
  /-- generators of (a subgroup of) `G`, for the orbit of `v₁` -/
  gens₁ : List (List (List ℕ))
  /-- elements of `G` fixing `v₁`, for the orbit of `v₂` -/
  gens₂ : List (List (List ℕ))
  /-- elements of `G` fixing `v₁` and `v₂`, for the orbits of the `wₖ` -/
  gens₃ : List (List (List ℕ))
  /-- first base point (code) -/
  v₁ : ℕ
  /-- second base point (code) -/
  v₂ : ℕ
  /-- third base points (codes) -/
  w : List ℕ
  /-- lower bound for the orbit of `v₁` -/
  n₁ : ℕ
  /-- lower bound for the orbit of `v₂` -/
  n₂ : ℕ
  /-- lower bound for the orbits of the `wₖ` -/
  m : ℕ

/-- Level-3 check: every orbit has at least `m` points and contains no other `wⱼ`. -/
def certLevel3 (orb : ℕ → List ℕ) (m : ℕ) (ws : List ℕ) : Bool :=
  ws.all fun wi =>
    let O := orb wi
    decide (m ≤ O.length) && ws.all fun wj => wj == wi || !(O.contains wj)

/-- The checker for `CertData3`. -/
def CertData3.check (d : CertData3) : Bool :=
  (d.gens₁ ++ d.gens₂ ++ d.gens₃).all (certShape n) &&
  decide (d.v₁ < p ^ n) && decide (d.v₂ < p ^ n) && d.w.all (fun x => decide (x < p ^ n)) &&
  decide d.w.Nodup &&
  d.gens₂.all (fun g => certMulVec p n g d.v₁ == d.v₁) &&
  d.gens₃.all (fun g => certMulVec p n g d.v₁ == d.v₁ && certMulVec p n g d.v₂ == d.v₂) &&
  decide (d.n₁ ≤ (certOrbit (certMulVec p n) d.gens₁ (p ^ n) d.v₁).length) &&
  decide (d.n₂ ≤ (certOrbit (certMulVec p n) d.gens₂ (p ^ n) d.v₂).length) &&
  certLevel3 (certOrbit (certMulVec p n) d.gens₃ (p ^ n)) d.m d.w

/-- Data of a size-2 orbit-product certificate over `𝔽_p^n`. -/
structure CertData2 where
  /-- generators of (a subgroup of) `G`, for the orbit of `v₁` -/
  gens₁ : List (List (List ℕ))
  /-- elements of `G` fixing `v₁`, for the orbit of `v₂` -/
  gens₂ : List (List (List ℕ))
  /-- first base point (code) -/
  v₁ : ℕ
  /-- second base point (code) -/
  v₂ : ℕ
  /-- lower bound for the orbit of `v₁` -/
  n₁ : ℕ
  /-- lower bound for the orbit of `v₂` -/
  n₂ : ℕ

/-- The checker for `CertData2`. -/
def CertData2.check (d : CertData2) : Bool :=
  (d.gens₁ ++ d.gens₂).all (certShape n) &&
  decide (d.v₁ < p ^ n) && decide (d.v₂ < p ^ n) &&
  d.gens₂.all (fun g => certMulVec p n g d.v₁ == d.v₁) &&
  decide (d.n₁ ≤ (certOrbit (certMulVec p n) d.gens₁ (p ^ n) d.v₁).length) &&
  decide (d.n₂ ≤ (certOrbit (certMulVec p n) d.gens₂ (p ^ n) d.v₂).length)

variable {p n}

theorem certAct_apply [NeZero p]
    {rows : List (List ℕ)} (hrows : certShape n rows = true) {g : CertV p n ≃ₗ[ZMod p] CertV p n}
    (hg : ∀ v, g v = certMat p n rows *ᵥ v) (x : ℕ) :
    g (certVec p n x) = certVec p n (certMulVec p n rows x) := by
  rw [hg, (certMulVec_spec p n rows hrows x).2]

/-- The points found by an orbit search, as a `Finset` of vectors, have as many elements as
the search found. -/
theorem certOrbit_card [NeZero p] (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ y ∈ L, y < p ^ n) :
    (L.map (certVec p n)).toFinset.card = L.length := by
  rw [List.toFinset_card_of_nodup, List.length_map]
  exact hnd.map_on fun x hx y hy h => certVec_injOn p n x y (hlt x hx) (hlt y hy) h

/-- One level of the certificate: every point of the search from `v` is the image of `v` under
an element of `G` satisfying `Q`, provided the generators act as elements of `G` satisfying `Q`
and `Q` is closed under products. -/
theorem certOrbit_reach [NeZero p] (G : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n))
    (Q : (CertV p n ≃ₗ[ZMod p] CertV p n) → Prop) (hQ1 : Q 1)
    (hQmul : ∀ g h, Q g → Q h → Q (g * h)) (gens : List (List (List ℕ)))
    (hshape : ∀ M ∈ gens, certShape n M = true)
    (hgen : ∀ M ∈ gens, ∃ g ∈ G, Q g ∧ ∀ v, g v = certMat p n M *ᵥ v) (fuel v : ℕ)
    (hv : v < p ^ n) :
    (certOrbit (certMulVec p n) gens fuel v).Nodup ∧
      ∀ y ∈ certOrbit (certMulVec p n) gens fuel v,
        y < p ^ n ∧ ∃ g ∈ G, Q g ∧ g (certVec p n v) = certVec p n y := by
  refine certOrbit_sound (certMulVec p n)
    (fun y => y < p ^ n ∧ ∃ g ∈ G, Q g ∧ g (certVec p n v) = certVec p n y) gens ?_ fuel v
    ⟨hv, 1, G.one_mem, hQ1, rfl⟩
  rintro M hM x ⟨-, g, hg, hQg, hgx⟩
  obtain ⟨h, hh, hQh, hhM⟩ := hgen M hM
  refine ⟨(certMulVec_spec p n M (hshape M hM) x).1, h * g, G.mul_mem hh hg, hQmul _ _ hQh hQg,
    ?_⟩
  rw [mul_apply_eq_comp, hgx, certAct_apply (hshape M hM) hhM]

theorem certLevel3_spec {orb : ℕ → List ℕ} {m : ℕ} {ws : List ℕ}
    (h : certLevel3 orb m ws = true) :
    ∀ wi ∈ ws, m ≤ (orb wi).length ∧ ∀ wj ∈ ws, wj ≠ wi → wj ∉ orb wi := by
  intro wi hwi
  simp only [certLevel3, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨(h wi hwi).1, fun wj hwj hne hmem => ?_⟩
  rcases (h wi hwi).2 wj hwj with h' | h'
  · exact hne h'
  · simp_all

/-- **Soundness of the size-3 checker.** For every subgroup `G` of `GL(𝔽_p^n)` that contains
the certificate's matrices and has order at most `n₁ n₂ m`, the triples `(v₁, v₂, wₖ)` are
bases of `G`, pairwise non-equivalent under `G`. -/
theorem CertData3.sound [NeZero p] (d : CertData3) (hd : CertData3.check p n d = true)
    (G : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n))
    (hgen : ∀ M ∈ d.gens₁ ++ d.gens₂ ++ d.gens₃, CertActs p n G M)
    (hG : Nat.card G ≤ d.n₁ * d.n₂ * d.m) :
    (∀ k : Fin d.w.length, ∀ g ∈ G, (∀ i : Fin 3,
        g (![certVec p n d.v₁, certVec p n d.v₂, certVec p n d.w[(k : ℕ)]] i) =
          ![certVec p n d.v₁, certVec p n d.v₂, certVec p n d.w[(k : ℕ)]] i) → g = 1) ∧
    Pairwise fun k k' : Fin d.w.length => ¬ ∃ g ∈ G, ∀ i : Fin 3,
        g (![certVec p n d.v₁, certVec p n d.v₂, certVec p n d.w[(k : ℕ)]] i) =
          ![certVec p n d.v₁, certVec p n d.v₂, certVec p n d.w[(k' : ℕ)]] i := by
  simp only [CertData3.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc] at hd
  obtain ⟨hshape, hv₁, hv₂, hw, hwnd, hfix₂, hfix₃, h₁, h₂, h₃⟩ := hd
  set V₁ := certVec p n d.v₁
  set V₂ := certVec p n d.v₂
  set fuel := p ^ n
  -- the three levels
  have hshape' : ∀ M ∈ d.gens₁ ++ d.gens₂ ++ d.gens₃, certShape n M = true := hshape
  obtain ⟨o₁nd, o₁⟩ := certOrbit_reach G (fun _ => True) trivial (fun _ _ _ _ => trivial)
    d.gens₁ (fun M hM => hshape' M (by simp [hM]))
    (fun M hM => by
      obtain ⟨g, hg, hgM⟩ := hgen M (by simp [hM])
      exact ⟨g, hg, trivial, hgM⟩) fuel d.v₁ hv₁
  obtain ⟨o₂nd, o₂⟩ := certOrbit_reach G (fun g => g V₁ = V₁) rfl
    (fun g h hg hh => by rw [mul_apply_eq_comp, hh, hg])
    d.gens₂ (fun M hM => hshape' M (by simp [hM]))
    (fun M hM => by
      obtain ⟨g, hg, hgM⟩ := hgen M (by simp [hM])
      refine ⟨g, hg, ?_, hgM⟩
      rw [certAct_apply (hshape' M (by simp [hM])) hgM, hfix₂ M hM]) fuel d.v₂ hv₂
  have hQ₃mul : ∀ g h : CertV p n ≃ₗ[ZMod p] CertV p n, (g V₁ = V₁ ∧ g V₂ = V₂) →
      (h V₁ = V₁ ∧ h V₂ = V₂) → ((g * h) V₁ = V₁ ∧ (g * h) V₂ = V₂) := by
    intro g h hg hh
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hh.1, hg.1, hh.2, hg.2]
    exact ⟨rfl, rfl⟩
  have hgen₃ : ∀ M ∈ d.gens₃, ∃ g ∈ G, (g V₁ = V₁ ∧ g V₂ = V₂) ∧
      ∀ v, g v = certMat p n M *ᵥ v := by
    intro M hM
    obtain ⟨g, hg, hgM⟩ := hgen M (by simp [hM])
    refine ⟨g, hg, ⟨?_, ?_⟩, hgM⟩
    · rw [certAct_apply (hshape' M (by simp [hM])) hgM, (hfix₃ M hM).1]
    · rw [certAct_apply (hshape' M (by simp [hM])) hgM, (hfix₃ M hM).2]
  have hO₃ := fun x (hx : x < p ^ n) =>
    certOrbit_reach G (fun g => g V₁ = V₁ ∧ g V₂ = V₂) ⟨rfl, rfl⟩ hQ₃mul
      d.gens₃ (fun M hM => hshape' M (by simp [hM])) hgen₃ fuel x hx
  have hL3 := certLevel3_spec h₃
  set orb := certOrbit (certMulVec p n) d.gens₃ fuel
  -- apply the abstract counting theorem
  have key := cert_three_of_orbits G V₁ V₂ (fun k : Fin d.w.length => certVec p n d.w[(k : ℕ)])
    (((certOrbit (certMulVec p n) d.gens₁ fuel d.v₁).map (certVec p n)).toFinset)
    (((certOrbit (certMulVec p n) d.gens₂ fuel d.v₂).map (certVec p n)).toFinset)
    (fun k => ((orb d.w[(k : ℕ)]).map (certVec p n)).toFinset) d.n₁ d.n₂ d.m
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨-, g, hg, -, hgx⟩ := o₁ x hx
      exact ⟨g, hg, hgx⟩)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨-, g, hg, hg₁, hgx⟩ := o₂ x hx
      exact ⟨g, hg, hg₁, hgx⟩)
    (by
      intro k y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨-, g, hg, ⟨hg₁, hg₂⟩, hgx⟩ := (hO₃ _ (hw _ (List.getElem_mem _))).2 x hx
      exact ⟨g, hg, hg₁, hg₂, hgx⟩)
    (by rw [certOrbit_card _ o₁nd fun y hy => (o₁ y hy).1]; exact h₁)
    (by rw [certOrbit_card _ o₂nd fun y hy => (o₂ y hy).1]; exact h₂)
    (by
      intro k
      have hk := hw _ (List.getElem_mem k.2)
      rw [certOrbit_card _ (hO₃ _ hk).1 fun y hy => ((hO₃ _ hk).2 y hy).1]
      exact (hL3 _ (List.getElem_mem k.2)).1)
    hG
  refine ⟨fun k g hg hfix => key.1 k g hg (by simpa using hfix 0) (by simpa using hfix 1)
    (by simpa using hfix 2), fun k k' hne ⟨g, hg, hmap⟩ => ?_⟩
  have hne' : d.w[(k' : ℕ)] ≠ d.w[(k : ℕ)] := fun h =>
    hne (Fin.ext ((List.Nodup.getElem_inj_iff hwnd).1 h).symm)
  refine key.2 k k' ?_ ⟨g, hg, by simpa using hmap 0, by simpa using hmap 1,
    by simpa using hmap 2⟩
  intro hmem
  obtain ⟨x, hx, hxw⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
  have hxlt := ((hO₃ _ (hw _ (List.getElem_mem k.2))).2 x hx).1
  have := certVec_injOn p n x _ hxlt (hw _ (List.getElem_mem k'.2)) hxw
  subst this
  exact (hL3 _ (List.getElem_mem k.2)).2 _ (List.getElem_mem k'.2) hne' hx

/-- `CertData3.sound` in the shape of the second clause of `SeressConclusion` (plan §3.0): `k`
triples that are bases and pairwise non-equivalent. -/
theorem CertData3.exists_bases [NeZero p] (d : CertData3) (hd : CertData3.check p n d = true)
    {k : ℕ} (hk : d.w.length = k) (G : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n))
    (hgen : ∀ M ∈ d.gens₁ ++ d.gens₂ ++ d.gens₃, CertActs p n G M)
    (hG : Nat.card G ≤ d.n₁ * d.n₂ * d.m) :
    ∃ B : Fin k → Fin 3 → CertV p n, (∀ m, ∀ g ∈ G, (∀ i, g (B m i) = B m i) → g = 1) ∧
      Pairwise fun m m' => ¬ ∃ g ∈ G, ∀ i, g (B m i) = B m' i := by
  subst hk
  obtain ⟨h1, h2⟩ := CertData3.sound d hd G hgen hG
  exact ⟨fun m => ![certVec p n d.v₁, certVec p n d.v₂, certVec p n d.w[(m : ℕ)]], h1, h2⟩

/-- **Soundness of the size-2 checker.** For every subgroup `G` of `GL(𝔽_p^n)` that contains
the certificate's matrices and has order at most `n₁ n₂`, `(v₁, v₂)` is a base of `G`. -/
theorem CertData2.sound [NeZero p] (d : CertData2) (hd : CertData2.check p n d = true)
    (G : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n))
    (hgen : ∀ M ∈ d.gens₁ ++ d.gens₂, CertActs p n G M)
    (hG : Nat.card G ≤ d.n₁ * d.n₂) :
    ∀ g ∈ G, (∀ i : Fin 2, g (![certVec p n d.v₁, certVec p n d.v₂] i) =
        ![certVec p n d.v₁, certVec p n d.v₂] i) → g = 1 := by
  simp only [CertData2.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc] at hd
  obtain ⟨hshape, hv₁, hv₂, hfix₂, h₁, h₂⟩ := hd
  set V₁ := certVec p n d.v₁
  have hshape' : ∀ M ∈ d.gens₁ ++ d.gens₂, certShape n M = true := hshape
  obtain ⟨o₁nd, o₁⟩ := certOrbit_reach G (fun _ => True) trivial (fun _ _ _ _ => trivial)
    d.gens₁ (fun M hM => hshape' M (by simp [hM]))
    (fun M hM => by
      obtain ⟨g, hg, hgM⟩ := hgen M (by simp [hM])
      exact ⟨g, hg, trivial, hgM⟩) (p ^ n) d.v₁ hv₁
  obtain ⟨o₂nd, o₂⟩ := certOrbit_reach G (fun g => g V₁ = V₁) rfl
    (fun g h hg hh => by rw [mul_apply_eq_comp, hh, hg])
    d.gens₂ (fun M hM => hshape' M (by simp [hM]))
    (fun M hM => by
      obtain ⟨g, hg, hgM⟩ := hgen M (by simp [hM])
      refine ⟨g, hg, ?_, hgM⟩
      rw [certAct_apply (hshape' M (by simp [hM])) hgM, hfix₂ M hM]) (p ^ n) d.v₂ hv₂
  intro g hg hfix
  exact cert_two_of_orbits G V₁ (certVec p n d.v₂)
    (((certOrbit (certMulVec p n) d.gens₁ (p ^ n) d.v₁).map (certVec p n)).toFinset)
    (((certOrbit (certMulVec p n) d.gens₂ (p ^ n) d.v₂).map (certVec p n)).toFinset) d.n₁ d.n₂
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨-, g, hg, -, hgx⟩ := o₁ x hx
      exact ⟨g, hg, hgx⟩)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨-, g, hg, hg₁, hgx⟩ := o₂ x hx
      exact ⟨g, hg, hg₁, hgx⟩)
    (by rw [certOrbit_card _ o₁nd fun y hy => (o₁ y hy).1]; exact h₁)
    (by rw [certOrbit_card _ o₂nd fun y hy => (o₂ y hy).1]; exact h₂)
    hG g hg (by simpa using hfix 0) (by simpa using hfix 1)

/-- `CertData2.sound` in the shape of the first clause of `SeressConclusion` (plan §3.0). -/
theorem CertData2.exists_base [NeZero p] (d : CertData2) (hd : CertData2.check p n d = true)
    (G : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n))
    (hgen : ∀ M ∈ d.gens₁ ++ d.gens₂, CertActs p n G M) (hG : Nat.card G ≤ d.n₁ * d.n₂) :
    ∃ v : Fin 2 → CertV p n, ∀ g ∈ G, (∀ i, g (v i) = v i) → g = 1 :=
  ⟨![certVec p n d.v₁, certVec p n d.v₂], CertData2.sound d hd G hgen hG⟩

end Linear

end ShortestVectorLIP.HM16
