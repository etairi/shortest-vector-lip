import Mathlib

/-!
# Register programs for kernel-checked prime-normalizer certificates

The sporadic degree bounds (`docs/notes/M10-data-plan.md`, §6; work package D6) use certificates
`g` of prime order `q` and `h` with `h * g * h⁻¹ = g ^ k` in explicit models of the sporadic groups
(the native models of AxiomMath/CFSG: permutation groups and matrix groups over prime fields given
by their two ATLAS standard generators). The elements are given by short *register programs* (the
ATLAS straight-line programs for maximal subgroups, compiled to multiplications only): register
`0` holds the identity, registers `1, 2` the generators, and an instruction `(i, j)` appends the
product of registers `i` and `j`. The programs are evaluated by the kernel on packed encodings of
the group elements (natural numbers), sharing every intermediate result.

This file is classification-free and representation-agnostic:

* `regRun`, `regPNCheck`: the kernel-friendly evaluator and the Boolean certificate check
  (`g ^ q = 1`, `g ≠ 1` and `h * g = g ^ k * h` on the encodings), written with explicit
  recursors and a strict-evaluation combinator `regStrictB` so that each register is computed
  once;
* `regPNCheck_sound`, `exists_pn_of_regPNCheck`: soundness for any monoid/group `G` and any
  relation `R : ℕ → G → Prop` between encodings and elements that is compatible with the
  multiplication, deterministic, and has a sound non-identity test;
* `PermRep`, `permComp`, `permNe`: an encoding of permutations of `Fin n` (`n ≤ 256`) as base-`256`
  digit tables, with its soundness (`permRep_comp`, `permRep_det`, `permNe_sound`), used for the
  Mathieu groups.

The matrix encoding (AxiomMath/CFSG's packed matrices over `ZMod p`) is instantiated in
`ShortestVectorLIPWithCFSG/Degree/Sporadic/Packed.lean`.
-/

namespace ShortestVectorLIP.Degree

/-! ## Kernel-friendly primitives -/

/-- Strict evaluation: `regStrictB y k = k y`, but the kernel reduces `y` to a literal first. -/
noncomputable def regStrictB (y : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun n _ => k (Nat.succ n)) y

/-- `regStrictB` is application. -/
theorem regStrictB_eq (y : ℕ) (k : ℕ → Bool) : regStrictB y k = k y := by
  cases y <;> rfl

/-- Strict evaluation with a numeric continuation. -/
noncomputable def regStrictN (y : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (k 0) (fun n _ => k (Nat.succ n)) y

/-- `regStrictN` is application. -/
theorem regStrictN_eq (y : ℕ) (k : ℕ → ℕ) : regStrictN y k = k y := by
  cases y <;> rfl

/-- `l.getD i d`, by explicit recursion. -/
noncomputable def regGet (l : List ℕ) (i d : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => d)
    (fun x _ ih i => Nat.rec (motive := fun _ => ℕ) x (fun j _ => ih j) i) l i

/-- `regGet` is `List.getD`. -/
theorem regGet_eq (l : List ℕ) (i d : ℕ) : regGet l i d = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ j =>
      change regGet l j d = _
      rw [ih]
      rfl

/-- `l ++ [v]`, by explicit recursion. -/
noncomputable def regSnoc (l : List ℕ) (v : ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [v] (fun x _ ih => x :: ih) l

/-- `regSnoc` is appending a singleton. -/
theorem regSnoc_eq (l : List ℕ) (v : ℕ) : regSnoc l v = l ++ [v] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x :: regSnoc l v = _
    rw [ih]
    rfl

/-! ## Register programs -/

/-- **The evaluator** (continuation-passing): run the program `prog` on the registers `regs`, each
instruction `(i, j)` appending `mul (regs i) (regs j)` (missing registers read as `one`), and pass
the final registers to `k`. -/
noncomputable def regRun (mul : ℕ → ℕ → ℕ) (one : ℕ) (prog : List (ℕ × ℕ)) :
    List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun regs k => k regs)
    (fun ins _ ih regs k =>
      regStrictB (mul (regGet regs ins.1 one) (regGet regs ins.2 one)) fun v =>
        ih (regSnoc regs v) k)
    prog

/-- The registers computed by a program on encodings (specification of `regRun`). -/
def regRunList (mul : ℕ → ℕ → ℕ) (one : ℕ) (prog : List (ℕ × ℕ)) (regs : List ℕ) : List ℕ :=
  prog.foldl (fun regs ins => regs ++ [mul (regs.getD ins.1 one) (regs.getD ins.2 one)]) regs

/-- One step of the evaluator. -/
theorem regRun_cons (mul : ℕ → ℕ → ℕ) (one : ℕ) (ins : ℕ × ℕ) (prog : List (ℕ × ℕ))
    (regs : List ℕ) (k : List ℕ → Bool) :
    regRun mul one (ins :: prog) regs k =
      regStrictB (mul (regGet regs ins.1 one) (regGet regs ins.2 one)) fun v =>
        regRun mul one prog (regSnoc regs v) k := rfl

/-- **The evaluator computes `regRunList`** and passes it to the continuation. -/
theorem regRun_eq (mul : ℕ → ℕ → ℕ) (one : ℕ) (prog : List (ℕ × ℕ)) (regs : List ℕ)
    (k : List ℕ → Bool) : regRun mul one prog regs k = k (regRunList mul one prog regs) := by
  induction prog generalizing regs with
  | nil => rfl
  | cons ins prog ih =>
    rw [regRun_cons, regStrictB_eq, ih, regGet_eq, regGet_eq, regSnoc_eq]
    rfl

/-- The registers computed by a program in a monoid. -/
def regRunG {G : Type*} [Monoid G] (prog : List (ℕ × ℕ)) (regs : List G) : List G :=
  prog.foldl (fun regs ins => regs ++ [regs.getD ins.1 1 * regs.getD ins.2 1]) regs

/-- `List.getD` of two related lists (with related defaults) gives related values. -/
theorem forall₂_getD_reg {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {d₁ : α} {d₂ : β} (hd : R d₁ d₂) (i : ℕ) :
    R (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction h generalizing i with
  | nil => exact hd
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ j => exact ih j

/-- Appending related elements to related lists. -/
theorem forall₂_append_singleton_reg {α β : Type*} {R : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {x : α} {y : β} (hxy : R x y) :
    List.Forall₂ R (l₁ ++ [x]) (l₂ ++ [y]) := by
  induction h with
  | nil => exact List.Forall₂.cons hxy List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- **Simulation**: a relation between encodings and monoid elements that is compatible with the
multiplication is preserved by running a program. -/
theorem forall₂_regRun {G : Type*} [Monoid G] {R : ℕ → G → Prop} {mul : ℕ → ℕ → ℕ} {one : ℕ}
    (hone : R one 1) (hmul : ∀ X Y a b, R X a → R Y b → R (mul X Y) (a * b))
    (prog : List (ℕ × ℕ)) {Ps : List ℕ} {Gs : List G} (h : List.Forall₂ R Ps Gs) :
    List.Forall₂ R (regRunList mul one prog Ps) (regRunG prog Gs) := by
  induction prog generalizing Ps Gs with
  | nil => exact h
  | cons ins prog ih =>
    refine ih (forall₂_append_singleton_reg h ?_)
    exact hmul _ _ _ _ (forall₂_getD_reg h hone _) (forall₂_getD_reg h hone _)

/-- `X ^ n` on encodings, by repeated (strict) multiplication. -/
noncomputable def regPow (mul : ℕ → ℕ → ℕ) (one X : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) one (fun _ acc => regStrictN acc fun a => mul a X) n

/-- `regPow` at `0`. -/
theorem regPow_zero (mul : ℕ → ℕ → ℕ) (one X : ℕ) : regPow mul one X 0 = one := rfl

/-- `regPow` at `n + 1`. -/
theorem regPow_succ (mul : ℕ → ℕ → ℕ) (one X n : ℕ) :
    regPow mul one X (n + 1) = regStrictN (regPow mul one X n) fun a => mul a X := rfl

/-- **Powers are simulated**: if `X` encodes `a`, then `regPow mul one X n` encodes `a ^ n`. -/
theorem regPow_rel {G : Type*} [Monoid G] {R : ℕ → G → Prop} {mul : ℕ → ℕ → ℕ} {one : ℕ}
    (hone : R one 1) (hmul : ∀ X Y a b, R X a → R Y b → R (mul X Y) (a * b)) {X : ℕ} {a : G}
    (hX : R X a) (n : ℕ) : R (regPow mul one X n) (a ^ n) := by
  induction n with
  | zero =>
    rw [regPow_zero, pow_zero]
    exact hone
  | succ n ih =>
    rw [regPow_succ, regStrictN_eq, pow_succ]
    exact hmul _ _ _ _ ih hX

/-- **The certificate check**: run `prog` on `regs`; with `G` the register `ig` and `H` the register
`ih`, check `G ^ q = 1`, `ne G` (a sound "not the identity" test) and `H * G = G ^ k * H`. -/
noncomputable def regPNCheck (mul : ℕ → ℕ → ℕ) (one : ℕ) (ne : ℕ → Bool) (prog : List (ℕ × ℕ))
    (regs : List ℕ) (ig ih q k : ℕ) : Bool :=
  regRun mul one prog regs fun R =>
    regStrictB (regGet R ig one) fun G =>
      regStrictB (regGet R ih one) fun H =>
        Nat.beq (regPow mul one G q) one &&
          (ne G && Nat.beq (mul H G) (mul (regPow mul one G k) H))

/-- **Soundness of the certificate check** in a monoid. -/
theorem regPNCheck_sound {G : Type*} [Monoid G] {R : ℕ → G → Prop} {mul : ℕ → ℕ → ℕ} {one : ℕ}
    {ne : ℕ → Bool} (hone : R one 1) (hmul : ∀ X Y a b, R X a → R Y b → R (mul X Y) (a * b))
    (hdet : ∀ X a b, R X a → R X b → a = b) (hne : ∀ X a, R X a → ne X = true → a ≠ 1)
    {prog : List (ℕ × ℕ)} {Ps : List ℕ} {Gs : List G} (hPG : List.Forall₂ R Ps Gs)
    {ig ih q k : ℕ} (h : regPNCheck mul one ne prog Ps ig ih q k = true) :
    ((regRunG prog Gs).getD ig 1) ^ q = 1 ∧ (regRunG prog Gs).getD ig 1 ≠ 1 ∧
      (regRunG prog Gs).getD ih 1 * (regRunG prog Gs).getD ig 1 =
        ((regRunG prog Gs).getD ig 1) ^ k * (regRunG prog Gs).getD ih 1 := by
  unfold regPNCheck at h
  rw [regRun_eq, regStrictB_eq, regStrictB_eq, regGet_eq, regGet_eq] at h
  have hsim := forall₂_regRun hone hmul prog hPG
  have hg := forall₂_getD_reg hsim hone ig
  have hh := forall₂_getD_reg hsim hone ih
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, hne _ _ hg h2, ?_⟩
  · have hp := regPow_rel hone hmul hg q
    rw [Nat.eq_of_beq_eq_true h1] at hp
    exact hdet _ _ _ hp hone
  · have hl := hmul _ _ _ _ hh hg
    have hr := hmul _ _ _ _ (regPow_rel hone hmul hg k) hh
    rw [Nat.eq_of_beq_eq_true h3] at hl
    exact hdet _ _ _ hl hr

/-- **A PN certificate from a register program**: in a group, a successful `regPNCheck` with `q`
prime gives `g` of order `q` and `h` with `h * g * h⁻¹ = g ^ k`. -/
theorem exists_pn_of_regPNCheck {G : Type*} [Group G] {R : ℕ → G → Prop} {mul : ℕ → ℕ → ℕ}
    {one : ℕ} {ne : ℕ → Bool} (hone : R one 1)
    (hmul : ∀ X Y a b, R X a → R Y b → R (mul X Y) (a * b))
    (hdet : ∀ X a b, R X a → R X b → a = b) (hne : ∀ X a, R X a → ne X = true → a ≠ 1)
    {prog : List (ℕ × ℕ)} {Ps : List ℕ} {Gs : List G} (hPG : List.Forall₂ R Ps Gs)
    {ig ih q k : ℕ} [Fact q.Prime] (h : regPNCheck mul one ne prog Ps ig ih q k = true) :
    ∃ g h : G, orderOf g = q ∧ h * g * h⁻¹ = g ^ k := by
  obtain ⟨h1, h2, h3⟩ := regPNCheck_sound hone hmul hdet hne hPG h
  refine ⟨(regRunG prog Gs).getD ig 1, (regRunG prog Gs).getD ih 1, orderOf_eq_prime h1 h2, ?_⟩
  rw [h3, mul_inv_cancel_right]

/-! ## Permutations as digit tables -/

/-- Digit `i` (base `256`) of `X`: the image of `i` under the encoded permutation. -/
noncomputable def permGet (X i : ℕ) : ℕ := X / 256 ^ i % 256

/-- The encoding `∑_{i<n} f i · 256^i` of the table `f` on `{0, …, n − 1}`. -/
noncomputable def permPack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + f i * 256 ^ i) n

/-- `permPack` at `n + 1`. -/
theorem permPack_succ (n : ℕ) (f : ℕ → ℕ) :
    permPack (n + 1) f = permPack n f + f n * 256 ^ n := rfl

/-- A table with digits `< 256` packs into a number `< 256 ^ n`. -/
theorem permPack_lt {f : ℕ → ℕ} : ∀ n, (∀ j < n, f j < 256) → permPack n f < 256 ^ n
  | 0, _ => by
    change 0 < 256 ^ 0
    norm_num
  | n + 1, hf => by
    rw [permPack_succ, pow_succ]
    have h1 := permPack_lt n fun j hj => hf j (by omega)
    have h2 : f n ≤ 255 := by have := hf n (by omega); omega
    nlinarith [Nat.mul_le_mul_right (256 ^ n) h2]

/-- **Digits of a packed table**: digit `i < n` of `permPack n f` is `f i` (digits `< 256`). -/
theorem permGet_permPack {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j < 256) → ∀ i, i < n → permGet (permPack n f) i = f i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, hf, i, hi => by
    unfold permGet
    rw [permPack_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
      have e : f (i + (m + 1)) * 256 ^ (i + (m + 1)) =
          f (i + (m + 1)) * 256 ^ m * 256 * 256 ^ i := by ring
      rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact permGet_permPack (i + (m + 1)) (fun j hj => hf j (by omega)) i hi
    · rw [Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (permPack_lt i fun j hj => hf j (by omega)), zero_add,
        Nat.mod_eq_of_lt (hf i (by omega))]

/-- Composition of encoded permutations: digit `i` of `permComp n X Y` is `X (Y i)`. -/
noncomputable def permComp (n X Y : ℕ) : ℕ := permPack n fun i => permGet X (permGet Y i)

/-- The encoding of the identity of `Fin n`. -/
noncomputable def permId (n : ℕ) : ℕ := permPack n fun i => i

/-- The (sound) test "the encoded permutation moves some point of `{0, …, n − 1}`". -/
noncomputable def permNe (n X : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i acc => acc || !(Nat.beq (permGet X i) i)) n

/-- `X` encodes the permutation `σ` of `Fin n`. -/
def PermRep (n X : ℕ) (σ : Equiv.Perm (Fin n)) : Prop := ∀ i : Fin n, permGet X i = σ i

/-- **Composition is simulated**: `permComp n X Y` encodes `σ * τ`. -/
theorem permRep_comp {n X Y : ℕ} {σ τ : Equiv.Perm (Fin n)} (hX : PermRep n X σ)
    (hY : PermRep n Y τ) : PermRep n (permComp n X Y) (σ * τ) := by
  intro i
  unfold permComp
  rw [permGet_permPack (f := fun i => permGet X (permGet Y i)) n
    (fun j _ => Nat.mod_lt _ (by norm_num)) i i.isLt, hY i, hX (τ i), Equiv.Perm.mul_apply]

/-- `permId n` encodes the identity (`n ≤ 256`). -/
theorem permRep_id {n : ℕ} (hn : n ≤ 256) : PermRep n (permId n) 1 := by
  intro i
  unfold permId
  rw [permGet_permPack (f := fun i => i) n (fun j hj => by omega) i i.isLt,
    Equiv.Perm.one_apply]

/-- An encoding determines the permutation. -/
theorem permRep_det {n X : ℕ} {σ τ : Equiv.Perm (Fin n)} (hσ : PermRep n X σ)
    (hτ : PermRep n X τ) : σ = τ :=
  Equiv.ext fun i => Fin.ext (by rw [← hσ i, ← hτ i])

/-- **The non-identity test is sound.** -/
theorem permNe_sound {n X : ℕ} {σ : Equiv.Perm (Fin n)} (hX : PermRep n X σ)
    (h : permNe n X = true) : σ ≠ 1 := by
  rintro rfl
  have key : ∀ m ≤ n, Nat.rec (motive := fun _ => Bool) false
      (fun i acc => acc || !(Nat.beq (permGet X i) i)) m = false := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : permGet X m = m := by
        have := hX ⟨m, by omega⟩
        rwa [Equiv.Perm.one_apply] at this
      change (Nat.rec (motive := fun _ => Bool) false
        (fun i acc => acc || !(Nat.beq (permGet X i) i)) m || !(Nat.beq (permGet X m) m)) = false
      rw [ih (by omega), hm', Nat.beq_refl]
      rfl
  unfold permNe at h
  rw [key n le_rfl] at h
  exact Bool.false_ne_true h

/-- **A PN certificate in a permutation group from a register program**: if `A`, `B` encode the
generators `a`, `b` of `K ≤ Sym(n)` and the check succeeds on the registers `[1, A, B]`, then `K`
contains `g` of prime order `q` and `h` with `h * g * h⁻¹ = g ^ k`. -/
theorem exists_pn_of_permCheck {n : ℕ} (hn : n ≤ 256) (K : Subgroup (Equiv.Perm (Fin n)))
    {a b : K} {A B : ℕ} (hA : PermRep n A a) (hB : PermRep n B b) {prog : List (ℕ × ℕ)}
    {ig ih q k : ℕ} [Fact q.Prime]
    (h : regPNCheck (permComp n) (permId n) (permNe n) prog [permId n, A, B] ig ih q k = true) :
    ∃ g h : K, orderOf g = q ∧ h * g * h⁻¹ = g ^ k := by
  refine exists_pn_of_regPNCheck (R := fun X (g : K) => PermRep n X g) (permRep_id hn)
    (fun X Y a b hX hY => permRep_comp hX hY) (fun X a b ha hb => Subtype.ext (permRep_det ha hb))
    (fun X a ha hne h1 => permNe_sound ha hne (by rw [h1]; rfl))
    (Gs := [1, a, b]) ?_ h
  exact List.Forall₂.cons (permRep_id hn) (List.Forall₂.cons hA (List.Forall₂.cons hB
    List.Forall₂.nil))

end ShortestVectorLIP.Degree
