import ShortestVectorLIP.WordRAM.Factoring.HenselW5

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, VI: the lift

The program `HenselLiftW.program` (`HenselW5.lean`) computes `henselLift p f h g k`
(`Factoring/Hensel.lean`): `HenselLiftW.exec`. The setup (`HenselLiftW.setup_exec`) writes the
integers `p` and `−1`, the trimmed length of `h` (`TrimZ`), the residue lists
`h̄ = (trim h) mod p` and `ḡ = g mod p` (`IntToRes`), the inverse `t = invModF ḡ h̄`
(`InvModFRes`) and the starting lists `ofZMod h̄`, `ofZMod ḡ` (`OfRes`); the loop then runs
`k − 1` steps (`HenselLiftW.step_exec`).

The hypotheses are those of the correctness of the lift (`henselLift_inv`): `1 ≤ k`, `h` monic,
`f ≡ h g (mod p)` and `h̄`, `ḡ` coprime over `𝔽ₚ`, for a prime `p < radix w` (so that residues
are single words). The entries of `f` are below `2^{K_f}`, those of `h` and `g` below `2^{K_h}`,
and `p < 2^{K_p}`; every integer of the loop is then below `2^{k K_p}`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

/-- **The integer `−1`.** The cells `[1, 1, 1]` at `q` store the integer `−1`. -/
theorem intAt_neg_one {w : ℕ} (hv : 1 < radix w) {m : ℕ → ℕ} {q F : ℕ} (h0 : m q = 1)
    (h1 : m (q + 1) = 1) (h2 : m (q + 2) = 1) (hF : q + 3 ≤ F) : IntAt w m q (-1) F := by
  refine ⟨by rw [h0]; decide, ?_, ?_⟩
  · show Holds w m (q + 1) 1
    exact holds_word hv (by rw [h1]) (by rw [show q + 1 + 1 = q + 2 by omega, h2])
  · show blockEnd w (q + 1) 1 ≤ F
    unfold blockEnd
    rw [digitLen_word hv]
    omega

namespace HenselLiftW

/-- The instruction bound of the setup, for `|h| = Lh`, `|g| = Lg`. -/
def setupTime (Lh Lg Kh p : ℕ) : ℕ :=
  TrimZ.time Lh + IntToRes.time Lh Kh + IntToRes.time Lg Kh + InvModFRes.time Lg Lh p +
    OfRes.time Lh + OfRes.time Lg

/-- The cells allocated by the setup. -/
def setupAlloc (Lh Lg Kh : ℕ) : ℕ :=
  8 + IntToRes.alloc Lh Kh + IntToRes.alloc Lg Kh + InvModFRes.alloc Lg Lh + OfRes.alloc Lh +
    OfRes.alloc Lg

/-- The instruction bound of the lift, for `|f| = Lf`, `|h| = Lh`, `|g| = Lg`. -/
def time (Lf Lh Lg k p Kf Kh Kp : ℕ) : ℕ :=
  setupTime Lh Lg Kh p + (k - 1) * (stepTime Lf (Lf + Lh + Lg) Kf (k * Kp) Kp + 2) + 100

/-- The cells allocated by the lift. -/
def alloc (Lf Lh Lg k Kf Kh Kp : ℕ) : ℕ :=
  setupAlloc Lh Lg Kh + (k - 1) * stepAlloc Lf (Lf + Lh + Lg) Kf (k * Kp) Kp

set_option maxHeartbeats 4000000 in
/-- **The setup of the lift.** For integer views of `f`, `h`, `g` below the frontier `F` and a
prime `p < radix w`, the setup reaches the invariant `Inv` of the loop at `t = 0` (the start
`henselInit p h g`), with `h̄`, `ḡ`, `t = invModF ḡ h̄`, `p` and `−1` stored below the new frontier
`F₀ ≤ F + setupAlloc |h| |g| K_h`, within `setupTime |h| |g| K_h p + 70` instructions. -/
theorem setup_exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) (x : Data 145)
    {f h g : List ℤ} {k F Kh E : ℕ} (hmon : (toPoly h).Monic)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hpp : x.regs pp = p) (hkk : x.regs kk = k)
    (hf : IntView w x.mem (x.regs pf) f F) (hlf : x.regs lf = f.length)
    (hh : IntView w x.mem (x.regs ph) h F) (hlh : x.regs lh = h.length)
    (hg : IntView w x.mem (x.regs pg) g F) (hlg : x.regs lg = g.length)
    (hKh : IntListBound h Kh) (hKg : IntListBound g Kh) (hk1 : Fits w (k - 1))
    (hfit : Fits w (F + setupAlloc h.length g.length Kh)) :
    ∃ y, ExecWithin w setup x y (setupTime h.length g.length Kh p + 70) ∧ ∃ PT F₀,
      F ≤ F₀ ∧ F₀ ≤ F + setupAlloc h.length g.length Kh ∧ y.regs tt = 0 ∧
      Inv p w f h g k (x.regs pf) (F + 6 + 2) (F + 6 + 2 + (trim h).length + 1) PT F (F + 3) F
        F₀ E y.mem 0 y ∧
      IntView w y.mem (x.regs pf) f F₀ ∧ ResView y.mem (F + 6 + 2) (toZMod p (trim h)) F₀ ∧
      ResView y.mem (F + 6 + 2 + (trim h).length + 1) (toZMod p g) F₀ ∧
      ResView y.mem PT (invModF (toZMod p g) (toZMod p (trim h))) F₀ ∧
      IntAt w y.mem F (p : ℤ) F₀ ∧ IntAt w y.mem (F + 3) (-1) F₀ ∧
      (∀ q < F, y.mem q = x.mem q) := by
  have hp1 : 1 < p := hpr.out.one_lt
  have : NeZero p := ⟨by omega⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have hv1 : 1 < radix w := by omega
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PF, hPF⟩ : ∃ q, x.regs pf = q := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ q, x.regs ph = q := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ q, x.regs pg = q := ⟨_, rfl⟩
  rw [hPF] at hf ⊢
  rw [hPH] at hh
  rw [hPG] at hg
  have hbmon : (toPoly (toZMod p (trim h))).Monic := by
    rw [toPoly_toZMod, toPoly_trim]
    exact hmon.map _
  have hsetupv : setupAlloc h.length g.length Kh = 8 + IntToRes.alloc h.length Kh +
      IntToRes.alloc g.length Kh + InvModFRes.alloc g.length h.length + OfRes.alloc h.length +
      OfRes.alloc g.length := rfl
  have hfa : Fits w (F + 1) := hfit.of_le (by omega)
  have hfb : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have hfc : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfd : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfe : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hff : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold setup
  wram_exec [hF, hpp]
  refine WP.name fun x1 hx1 => ?_
  have m₁ : (∀ q < F, x1.mem q = x.mem q) ∧ x1.mem F = 0 ∧ x1.mem (F + 1) = 1 ∧
      x1.mem (F + 2) = p ∧ x1.mem (F + 3) = 1 ∧ x1.mem (F + 3 + 1) = 1 ∧
      x1.mem (F + 3 + 2) = 1 := by
    subst hx1
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;>
      split_ifs <;> omega
  obtain ⟨m₁a, m₁0, m₁1, m₁2, m₁3, m₁4, m₁5⟩ := m₁
  have k1 : x1.regs pf = PF ∧ x1.regs lf = f.length ∧ x1.regs ph = PH ∧ x1.regs lh = h.length ∧
      x1.regs pg = PG ∧ x1.regs lg = g.length ∧ x1.regs pp = p ∧ x1.regs kk = k ∧
      x1.regs beta = radix w ∧ x1.regs half = w / 2 ∧ x1.regs one = 1 ∧ x1.regs pint = F ∧
      x1.regs pm1 = F + 3 ∧ x1.regs frontier = F + 6 := by
    subst hx1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hF, hPF, hlf, hPH, hlh, hPG, hlg, hpp, hkk, hbeta, hhalf]
  obtain ⟨k1pf, k1lf, k1ph, k1lh, k1pg, k1lg, k1pp, k1kk, k1beta, k1half, k1one, k1pint, k1pm1,
    k1frontier⟩ := k1
  clear hfa hfb hfc hfd hfe hff hPF hlf hPH hlh hPG hlg hpp hkk hbeta hhalf hF
  have hpI : IntAt w x1.mem F (p : ℤ) (F + 6) := IntToRes.intAt_p hp m₁0 m₁1 m₁2 (by omega)
  have hm1I : IntAt w x1.mem (F + 3) (-1) (F + 6) := intAt_neg_one hv1 m₁3 m₁4 m₁5 (by omega)
  clear m₁0 m₁1 m₁2 m₁3 m₁4 m₁5
  have hthle : (trim h).length ≤ h.length := length_trim_le h
  have aTh : h.length + 4 ≤ IntToRes.alloc h.length Kh := by unfold IntToRes.alloc; omega
  have aTg : g.length + 4 ≤ IntToRes.alloc g.length Kh := by unfold IntToRes.alloc; omega
  have aT := HenselW.intToRes_alloc_mono (K := Kh) hthle
  have aI := InvModFRes.alloc_mono (Lg := g.length) hthle
  have hlhb' : (toZMod p (trim h)).length = (trim h).length := length_toZMod p _
  have hlgb' : (toZMod p g).length = g.length := length_toZMod p g
  have oA : OfRes.alloc (toZMod p (trim h)).length ≤ OfRes.alloc h.length := by
    rw [hlhb']; unfold OfRes.alloc; omega
  have oG : OfRes.alloc (toZMod p g).length = OfRes.alloc g.length := by rw [hlgb']
  -- the trimmed length of `h`
  wram_call (TrimZ.call_exec h13 (nb13 lh) (nb13 frontier) (nb13 th) (nb13 tld) (nb13 tdg)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x1 (l := h)
    (f := F + 6) k1frontier (by rw [k1ph]; exact (hh.mono_mem m₁a).mono (by omega)) k1lh
    (hfit.of_le (by omega)))
    with x2 ⟨h₂tl, -, -, h₂F, h₂m, h₂fr⟩
  have g₂ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ th → j ≠ tld → j ≠ tdg → j ≠ frontier →
      x2.regs j = x1.regs j := fun j hj b₁ b₂ b₃ b₄ => h₂fr j (nb13 j hj) b₁ b₂ b₃ b₄
  have k2 : x2.regs pf = PF ∧ x2.regs lf = f.length ∧ x2.regs ph = PH ∧ x2.regs lh = h.length ∧
      x2.regs pg = PG ∧ x2.regs lg = g.length ∧ x2.regs pp = p ∧ x2.regs kk = k ∧
      x2.regs beta = radix w ∧ x2.regs half = w / 2 ∧ x2.regs one = 1 ∧ x2.regs pint = F ∧
      x2.regs pm1 = F + 3 ∧ x2.regs frontier = F + 6 + 2 ∧ x2.regs th = (trim h).length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | rwa [g₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨k2pf, k2lf, k2ph, k2lh, k2pg, k2lg, k2pp, k2kk, k2beta, k2half, k2one, k2pint, k2pm1,
    k2frontier, k2th⟩ := k2
  clear k1pf k1lf k1ph k1lh k1pg k1lg k1pp k1kk k1beta k1half k1one k1pint k1pm1 k1frontier
  have hm₂ : ∀ q < F + 6, x2.mem q = x1.mem q := h₂m
  have hlt : (h.take (trim h).length).length = (trim h).length := by
    rw [List.length_take]; omega
  -- `h̄ = (trim h) mod p`
  refine WP.seq ?_
  wram_call (IntToRes.call_exec h62 (nb62 th) (nb62 pp) (nb62 beta) (nb62 half) (nb62 frontier)
    (nb62 phb) (by decide) hp x2 (l := h.take (trim h).length) (f := F + 6 + 2) (K := Kh)
    k2beta k2half k2frontier k2pp
    (by rw [k2ph]; exact ((hh.take _).mono_mem fun q hq => by
      rw [hm₂ q (by omega), m₁a q hq]).mono (by omega))
    (by rw [k2th, hlt]) (HenselW.intListBound_take hKh _) (hfit.of_le (by rw [hlt]; omega)))
    with x3 ⟨h₃r, h₃L, h₃F, h₃m, h₃fr⟩
  rw [hlt] at h₃F
  rw [hlt, ← PolyW.trim_eq_take] at h₃L
  have g₃ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ phb → j ≠ frontier → x3.regs j = x2.regs j :=
    fun j hj b₁ b₂ => h₃fr j (nb62 j hj) b₁ b₂
  set F₃ := F + 6 + 2 + (trim h).length + 1 with hF₃
  have k3 : x3.regs pf = PF ∧ x3.regs lf = f.length ∧ x3.regs ph = PH ∧ x3.regs lh = h.length ∧
      x3.regs pg = PG ∧ x3.regs lg = g.length ∧ x3.regs pp = p ∧ x3.regs kk = k ∧
      x3.regs beta = radix w ∧ x3.regs half = w / 2 ∧ x3.regs one = 1 ∧ x3.regs pint = F ∧
      x3.regs pm1 = F + 3 ∧ x3.regs frontier = F₃ ∧ x3.regs th = (trim h).length ∧
      x3.regs phb = F + 6 + 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | rwa [g₃ _ (by decide) (by decide) (by decide)]
  obtain ⟨k3pf, k3lf, k3ph, k3lh, k3pg, k3lg, k3pp, k3kk, k3beta, k3half, k3one, k3pint, k3pm1,
    k3frontier, k3th, k3phb⟩ := k3
  clear k2pf k2lf k2ph k2lh k2pg k2lg k2pp k2kk k2beta k2half k2one k2pint k2pm1 k2frontier k2th
  have hlhb : x3.mem (F + 6 + 2) = (toZMod p (trim h)).length := h₃L.2.1
  wram_exec [k3phb, hlhb]
  refine WP.name fun x4 hx4 => ?_
  have em₄ : x4.mem = x3.mem := by subst hx4; rfl
  have k4 : x4.regs pf = PF ∧ x4.regs lf = f.length ∧ x4.regs ph = PH ∧ x4.regs lh = h.length ∧
      x4.regs pg = PG ∧ x4.regs lg = g.length ∧ x4.regs pp = p ∧ x4.regs kk = k ∧
      x4.regs beta = radix w ∧ x4.regs half = w / 2 ∧ x4.regs one = 1 ∧ x4.regs pint = F ∧
      x4.regs pm1 = F + 3 ∧ x4.regs frontier = F₃ ∧ x4.regs th = (trim h).length ∧
      x4.regs phb = F + 6 + 2 ∧ x4.regs lhb = (toZMod p (trim h)).length := by
    subst hx4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [k3pf, k3lf, k3ph, k3lh, k3pg, k3lg, k3pp, k3kk, k3beta, k3half, k3one, k3pint,
        k3pm1, k3frontier, k3th, k3phb, hlhb]
  obtain ⟨k4pf, k4lf, k4ph, k4lh, k4pg, k4lg, k4pp, k4kk, k4beta, k4half, k4one, k4pint, k4pm1,
    k4frontier, k4th, k4phb, k4lhb⟩ := k4
  clear k3pf k3lf k3ph k3lh k3pg k3lg k3pp k3kk k3beta k3half k3one k3pint k3pm1 k3frontier k3th
    k3phb
  have hm₄ : ∀ q < F, x4.mem q = x.mem q := fun q hq => by
    rw [em₄, h₃m q (by omega), hm₂ q (by omega), m₁a q hq]
  -- `ḡ = g mod p`
  wram_call (IntToRes.call_exec h62 (nb62 lg) (nb62 pp) (nb62 beta) (nb62 half) (nb62 frontier)
    (nb62 pgb) (by decide) hp x4 (l := g) (f := F₃) (K := Kh) k4beta k4half k4frontier k4pp
    (by rw [k4pg]; exact (hg.mono_mem hm₄).mono (by omega)) k4lg hKg (hfit.of_le (by omega)))
    with x5 ⟨h₅r, h₅L, h₅F, h₅m, h₅fr⟩
  have g₅ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pgb → j ≠ frontier → x5.regs j = x4.regs j :=
    fun j hj b₁ b₂ => h₅fr j (nb62 j hj) b₁ b₂
  set F₅ := F₃ + g.length + 1 with hF₅
  have k5 : x5.regs pf = PF ∧ x5.regs lf = f.length ∧ x5.regs ph = PH ∧ x5.regs lh = h.length ∧
      x5.regs pg = PG ∧ x5.regs lg = g.length ∧ x5.regs pp = p ∧ x5.regs kk = k ∧
      x5.regs beta = radix w ∧ x5.regs half = w / 2 ∧ x5.regs one = 1 ∧ x5.regs pint = F ∧
      x5.regs pm1 = F + 3 ∧ x5.regs frontier = F₅ ∧ x5.regs th = (trim h).length ∧
      x5.regs phb = F + 6 + 2 ∧ x5.regs lhb = (toZMod p (trim h)).length ∧ x5.regs pgb = F₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | rwa [g₅ _ (by decide) (by decide) (by decide)]
  obtain ⟨k5pf, k5lf, k5ph, k5lh, k5pg, k5lg, k5pp, k5kk, k5beta, k5half, k5one, k5pint, k5pm1,
    k5frontier, k5th, k5phb, k5lhb, k5pgb⟩ := k5
  clear k4pf k4lf k4ph k4lh k4pg k4lg k4pp k4kk k4beta k4half k4one k4pint k4pm1 k4frontier k4th
    k4phb k4lhb
  have hlgb : x5.mem F₃ = (toZMod p g).length := h₅L.2.1
  wram_exec [k5pgb, hlgb]
  refine WP.name fun x6 hx6 => ?_
  have em₆ : x6.mem = x5.mem := by subst hx6; rfl
  have k6 : x6.regs pf = PF ∧ x6.regs lf = f.length ∧ x6.regs ph = PH ∧ x6.regs lh = h.length ∧
      x6.regs pg = PG ∧ x6.regs lg = g.length ∧ x6.regs pp = p ∧ x6.regs kk = k ∧
      x6.regs beta = radix w ∧ x6.regs half = w / 2 ∧ x6.regs one = 1 ∧ x6.regs pint = F ∧
      x6.regs pm1 = F + 3 ∧ x6.regs frontier = F₅ ∧ x6.regs th = (trim h).length ∧
      x6.regs phb = F + 6 + 2 ∧ x6.regs lhb = (toZMod p (trim h)).length ∧ x6.regs pgb = F₃ ∧
      x6.regs lgb = (toZMod p g).length := by
    subst hx6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [k5pf, k5lf, k5ph, k5lh, k5pg, k5lg, k5pp, k5kk, k5beta, k5half, k5one, k5pint,
        k5pm1, k5frontier, k5th, k5phb, k5lhb, k5pgb, hlgb]
  obtain ⟨k6pf, k6lf, k6ph, k6lh, k6pg, k6lg, k6pp, k6kk, k6beta, k6half, k6one, k6pint, k6pm1,
    k6frontier, k6th, k6phb, k6lhb, k6pgb, k6lgb⟩ := k6
  clear k5pf k5lf k5ph k5lh k5pg k5lg k5pp k5kk k5beta k5half k5one k5pint k5pm1 k5frontier k5th
    k5phb k5lhb k5pgb
  have hm₆ : ∀ q < F₃, x6.mem q = x3.mem q := fun q hq => by rw [em₆, h₅m q hq, em₄]
  -- the inverse `t` of `ḡ` modulo `h̄`
  wram_call (InvModFRes.call_exec h101 (nb101 lgb) (nb101 phb) (nb101 lhb) (nb101 pp)
    (nb101 frontier) (nb101 pt) (by decide) hp x6 (g := toZMod p g) (h := toZMod p (trim h))
    hbmon (f := F₅) k6frontier k6pp (by rw [k6pgb, em₆]; exact h₅L.toView) k6lgb
    (by rw [k6phb]; exact (h₃L.toView.mono_mem hm₆).mono (by omega)) k6lhb
    (hfit.of_le (by rw [hlgb', hlhb']; omega)))
    with x7 ⟨h₇r, h₇L, h₇F, h₇m, h₇fr⟩
  have g₇ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pt → j ≠ frontier → x7.regs j = x6.regs j :=
    fun j hj b₁ b₂ => h₇fr j (nb101 j hj) b₁ b₂
  set ti := invModF (toZMod p g) (toZMod p (trim h)) with hti
  obtain ⟨PT, hPT⟩ : ∃ q, x7.regs pt = q := ⟨_, rfl⟩
  obtain ⟨F₇, hF₇⟩ : ∃ q, x7.regs frontier = q := ⟨_, rfl⟩
  rw [hPT, hF₇] at h₇L
  rw [hPT] at h₇r
  rw [hF₇, hlgb', hlhb'] at h₇F
  have k7 : x7.regs pf = PF ∧ x7.regs lf = f.length ∧ x7.regs ph = PH ∧ x7.regs lh = h.length ∧
      x7.regs pg = PG ∧ x7.regs lg = g.length ∧ x7.regs pp = p ∧ x7.regs kk = k ∧
      x7.regs beta = radix w ∧ x7.regs half = w / 2 ∧ x7.regs one = 1 ∧ x7.regs pint = F ∧
      x7.regs pm1 = F + 3 ∧ x7.regs frontier = F₇ ∧ x7.regs th = (trim h).length ∧
      x7.regs phb = F + 6 + 2 ∧ x7.regs lhb = (toZMod p (trim h)).length ∧ x7.regs pgb = F₃ ∧
      x7.regs lgb = (toZMod p g).length ∧ x7.regs pt = PT := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | assumption | rwa [g₇ _ (by decide) (by decide) (by decide)]
  obtain ⟨k7pf, k7lf, k7ph, k7lh, k7pg, k7lg, k7pp, k7kk, k7beta, k7half, k7one, k7pint, k7pm1,
    k7frontier, k7th, k7phb, k7lhb, k7pgb, k7lgb, k7pt⟩ := k7
  clear k6pf k6lf k6ph k6lh k6pg k6lg k6pp k6kk k6beta k6half k6one k6pint k6pm1 k6frontier k6th
    k6phb k6lhb k6pgb k6lgb
  have hltv : x7.mem PT = ti.length := h₇L.2.1
  have hF₅F₇ : F₅ ≤ F₇ := by have := h₇L.1; omega
  wram_exec [k7pt, hltv]
  refine WP.name fun x8 hx8 => ?_
  have em₈ : x8.mem = x7.mem := by subst hx8; rfl
  have k8 : x8.regs pf = PF ∧ x8.regs lf = f.length ∧ x8.regs ph = PH ∧ x8.regs lh = h.length ∧
      x8.regs pg = PG ∧ x8.regs lg = g.length ∧ x8.regs pp = p ∧ x8.regs kk = k ∧
      x8.regs beta = radix w ∧ x8.regs half = w / 2 ∧ x8.regs one = 1 ∧ x8.regs pint = F ∧
      x8.regs pm1 = F + 3 ∧ x8.regs frontier = F₇ ∧ x8.regs th = (trim h).length ∧
      x8.regs phb = F + 6 + 2 ∧ x8.regs lhb = (toZMod p (trim h)).length ∧ x8.regs pgb = F₃ ∧
      x8.regs lgb = (toZMod p g).length ∧ x8.regs pt = PT ∧ x8.regs lt = ti.length := by
    subst hx8
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [k7pf, k7lf, k7ph, k7lh, k7pg, k7lg, k7pp, k7kk, k7beta, k7half, k7one, k7pint,
        k7pm1, k7frontier, k7th, k7phb, k7lhb, k7pgb, k7lgb, k7pt, hltv]
  obtain ⟨k8pf, k8lf, k8ph, k8lh, k8pg, k8lg, k8pp, k8kk, k8beta, k8half, k8one, k8pint, k8pm1,
    k8frontier, k8th, k8phb, k8lhb, k8pgb, k8lgb, k8pt, k8lt⟩ := k8
  clear k7pf k7lf k7ph k7lh k7pg k7lg k7pp k7kk k7beta k7half k7one k7pint k7pm1 k7frontier k7th
    k7phb k7lhb k7pgb k7lgb k7pt
  have hm₈ : ∀ q < F₃, x8.mem q = x3.mem q := fun q hq => by
    rw [em₈, h₇m q (by omega), hm₆ q hq]
  -- the start `h₁ = ofZMod h̄`
  wram_call (OfRes.call_exec h13 (nb13 lhb) (nb13 frontier) (nb13 pH) (by decide) hp x8
    (l := toZMod p (trim h)) (f := F₇) k8frontier
    (by rw [k8phb]; exact (h₃L.toView.mono_mem hm₈).mono (by omega)) k8lhb
    (hfit.of_le (by omega)))
    with x9 ⟨h₉r, h₉L, -, h₉F, h₉m, h₉fr⟩
  have g₉ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pH → j ≠ frontier → x9.regs j = x8.regs j :=
    fun j hj b₁ b₂ => h₉fr j (nb13 j hj) b₁ b₂
  set F₉ := F₇ + OfRes.alloc (toZMod p (trim h)).length with hF₉
  have k9 : x9.regs pf = PF ∧ x9.regs lf = f.length ∧ x9.regs ph = PH ∧ x9.regs lh = h.length ∧
      x9.regs pg = PG ∧ x9.regs lg = g.length ∧ x9.regs pp = p ∧ x9.regs kk = k ∧
      x9.regs beta = radix w ∧ x9.regs half = w / 2 ∧ x9.regs one = 1 ∧ x9.regs pint = F ∧
      x9.regs pm1 = F + 3 ∧ x9.regs frontier = F₉ ∧ x9.regs th = (trim h).length ∧
      x9.regs phb = F + 6 + 2 ∧ x9.regs lhb = (toZMod p (trim h)).length ∧ x9.regs pgb = F₃ ∧
      x9.regs lgb = (toZMod p g).length ∧ x9.regs pt = PT ∧ x9.regs lt = ti.length ∧
      x9.regs pH = F₇ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;>
      first | assumption | rwa [g₉ _ (by decide) (by decide) (by decide)]
  obtain ⟨k9pf, k9lf, k9ph, k9lh, k9pg, k9lg, k9pp, k9kk, k9beta, k9half, k9one, k9pint, k9pm1,
    k9frontier, k9th, k9phb, k9lhb, k9pgb, k9lgb, k9pt, k9lt, k9pH⟩ := k9
  clear k8pf k8lf k8ph k8lh k8pg k8lg k8pp k8kk k8beta k8half k8one k8pint k8pm1 k8frontier k8th
    k8phb k8lhb k8pgb k8lgb k8pt k8lt
  have hlHv : x9.mem F₇ = (ofZMod (toZMod p (trim h))).length := h₉L.2.1
  wram_exec [k9pH, hlHv]
  refine WP.name fun x10 hx10 => ?_
  have em₁₀ : x10.mem = x9.mem := by subst hx10; rfl
  have k10 : x10.regs pf = PF ∧ x10.regs lf = f.length ∧ x10.regs ph = PH ∧
      x10.regs lh = h.length ∧ x10.regs pg = PG ∧ x10.regs lg = g.length ∧ x10.regs pp = p ∧
      x10.regs kk = k ∧ x10.regs beta = radix w ∧ x10.regs half = w / 2 ∧ x10.regs one = 1 ∧
      x10.regs pint = F ∧ x10.regs pm1 = F + 3 ∧ x10.regs frontier = F₉ ∧
      x10.regs th = (trim h).length ∧ x10.regs phb = F + 6 + 2 ∧
      x10.regs lhb = (toZMod p (trim h)).length ∧ x10.regs pgb = F₃ ∧
      x10.regs lgb = (toZMod p g).length ∧ x10.regs pt = PT ∧ x10.regs lt = ti.length ∧
      x10.regs pH = F₇ ∧ x10.regs lH = (ofZMod (toZMod p (trim h))).length := by
    subst hx10
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;>
      wram_simp [k9pf, k9lf, k9ph, k9lh, k9pg, k9lg, k9pp, k9kk, k9beta, k9half, k9one, k9pint,
        k9pm1, k9frontier, k9th, k9phb, k9lhb, k9pgb, k9lgb, k9pt, k9lt, k9pH, hlHv]
  obtain ⟨k10pf, k10lf, k10ph, k10lh, k10pg, k10lg, k10pp, k10kk, k10beta, k10half, k10one,
    k10pint, k10pm1, k10frontier, k10th, k10phb, k10lhb, k10pgb, k10lgb, k10pt, k10lt, k10pH,
    k10lH⟩ := k10
  clear k9pf k9lf k9ph k9lh k9pg k9lg k9pp k9kk k9beta k9half k9one k9pint k9pm1 k9frontier k9th
    k9phb k9lhb k9pgb k9lgb k9pt k9lt k9pH
  have hm₁₀ : ∀ q < F₅, x10.mem q = x5.mem q := fun q hq => by
    rw [em₁₀, h₉m q (by omega), em₈, h₇m q hq, em₆]
  -- the start `g₁ = ofZMod ḡ`
  wram_call (OfRes.call_exec h13 (nb13 lgb) (nb13 frontier) (nb13 pG) (by decide) hp x10
    (l := toZMod p g) (f := F₉) k10frontier
    (by rw [k10pgb]; exact (h₅L.toView.mono_mem hm₁₀).mono (by omega)) k10lgb
    (hfit.of_le (by omega)))
    with x11 ⟨h₁₁r, h₁₁L, -, h₁₁F, h₁₁m, h₁₁fr⟩
  have g₁₁ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pG → j ≠ frontier → x11.regs j = x10.regs j :=
    fun j hj b₁ b₂ => h₁₁fr j (nb13 j hj) b₁ b₂
  set F₁₁ := F₉ + OfRes.alloc (toZMod p g).length with hF₁₁
  have k11 : x11.regs pf = PF ∧ x11.regs lf = f.length ∧ x11.regs ph = PH ∧
      x11.regs lh = h.length ∧ x11.regs pg = PG ∧ x11.regs lg = g.length ∧ x11.regs pp = p ∧
      x11.regs kk = k ∧ x11.regs beta = radix w ∧ x11.regs half = w / 2 ∧ x11.regs one = 1 ∧
      x11.regs pint = F ∧ x11.regs pm1 = F + 3 ∧ x11.regs frontier = F₁₁ ∧
      x11.regs th = (trim h).length ∧ x11.regs phb = F + 6 + 2 ∧
      x11.regs lhb = (toZMod p (trim h)).length ∧ x11.regs pgb = F₃ ∧
      x11.regs lgb = (toZMod p g).length ∧ x11.regs pt = PT ∧ x11.regs lt = ti.length ∧
      x11.regs pH = F₇ ∧ x11.regs lH = (ofZMod (toZMod p (trim h))).length ∧ x11.regs pG = F₉ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩ <;>
      first | assumption | rwa [g₁₁ _ (by decide) (by decide) (by decide)]
  obtain ⟨k11pf, k11lf, k11ph, k11lh, k11pg, k11lg, k11pp, k11kk, k11beta, k11half, k11one,
    k11pint, k11pm1, k11frontier, k11th, k11phb, k11lhb, k11pgb, k11lgb, k11pt, k11lt, k11pH,
    k11lH, k11pG⟩ := k11
  clear k10pf k10lf k10ph k10lh k10pg k10lg k10pp k10kk k10beta k10half k10one k10pint k10pm1
    k10frontier k10th k10phb k10lhb k10pgb k10lgb k10pt k10lt k10pH k10lH
  have hlGv : x11.mem F₉ = (ofZMod (toZMod p g)).length := h₁₁L.2.1
  have h₉L' : IntListAt w x9.mem F₇ (ofZMod (toZMod p (trim h))) F₉ := h₉L
  have h₁₁L' : IntListAt w x11.mem F₉ (ofZMod (toZMod p g)) F₁₁ := h₁₁L
  have c9 : ∀ q < F₉, x11.mem q = x9.mem q := fun q hq => by rw [h₁₁m q hq, em₁₀]
  have c7 : ∀ q < F₇, x11.mem q = x7.mem q := fun q hq => by
    rw [c9 q (by omega), h₉m q hq, em₈]
  have c5 : ∀ q < F₅, x11.mem q = x5.mem q := fun q hq => by
    rw [c7 q (by omega), h₇m q hq, em₆]
  have c3 : ∀ q < F₃, x11.mem q = x3.mem q := fun q hq => by
    rw [c5 q (by omega), h₅m q hq, em₄]
  have c1 : ∀ q < F + 6, x11.mem q = x1.mem q := fun q hq => by
    rw [c3 q (by omega), h₃m q (by omega), hm₂ q hq]
  have c0 : ∀ q < F, x11.mem q = x.mem q := fun q hq => by rw [c1 q (by omega), m₁a q hq]
  have tI1 : IntToRes.time (h.take (trim h).length).length Kh ≤ IntToRes.time h.length Kh := by
    rw [hlt]; exact HenselW.intToRes_time_mono hthle
  have tI2 : InvModFRes.time (toZMod p g).length (toZMod p (trim h)).length p ≤
      InvModFRes.time g.length h.length p := by
    rw [hlgb', hlhb']; exact InvModFRes.time_mono hthle
  have tO1 : OfRes.time (toZMod p (trim h)).length ≤ OfRes.time h.length := by
    rw [hlhb']; exact OfRes.time_mono hthle
  have tO2 : OfRes.time (toZMod p g).length = OfRes.time g.length := by rw [hlgb']
  wram_exec [k11pG, hlGv, k11pint, k11kk, k11one]
  refine ⟨?_, PT, F₁₁, by omega, by omega, by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · wram_simp
    exact (hf.mono_mem c0).mono (by omega)
  · wram_simp
    exact (h₃L.toView.mono_mem c3).mono (by omega)
  · wram_simp
    exact (h₅L.toView.mono_mem c5).mono (by omega)
  · wram_simp
    exact (h₇L.toView.mono_mem c7).mono (by omega)
  · wram_simp
    exact (hpI.mono_mem c1).mono (by omega)
  · wram_simp
    exact (hm1I.mono_mem c1).mono (by omega)
  · intro q hq
    wram_simp
    exact c0 q hq
  · unfold setupTime
    omega
  · unfold Inv
    wram_simp [k11pf, k11lf, k11pp, k11beta, k11half, k11one, k11kk, k11phb, k11lhb, k11pgb,
      k11lgb, k11pt, k11lt, k11pint, k11pm1, k11pH, k11lH, k11pG, k11frontier, hlGv]
    exact ⟨rfl, by omega, by omega, (h₉L'.mono_mem c9).mono (by omega), rfl, h₁₁L', rfl,
      (hpI.mono_mem c1).mono (by omega), le_rfl, by omega, fun _ _ => trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The Hensel lift on the word RAM.** For integer views of `f`, `h`, `g` at `pf`, `ph`, `pg`
below the frontier `F` (lengths in `lf`, `lh`, `lg`; entries below `2^{K_f}`, `2^{K_h}`,
`2^{K_h}`), a prime `p < radix w` in `pp` (`p < 2^{K_p}`) and `k` in `kk`, under the
hypotheses of `henselLift_inv` (`h` monic, `f ≡ h g (mod p)`, `h̄` and `ḡ` coprime), the program
writes the two lists of `henselLift p f h g k` at addresses `≥ F` left in `rh` and `rg`, within
`time |f| |h| |g| k p K_f K_h K_p` instructions and `alloc |f| |h| |g| k K_f K_h K_p` cells.
Memory below `F` is unchanged. (For `k = 0` the program, like `henselLift`, returns the start
`henselInit`; `1 ≤ k` is needed only for the Level-F correctness `henselLift_inv`.) -/
theorem exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) (x : Data 145)
    {f h g : List ℤ} {k F Kf Kh Kp : ℕ} (hmon : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map (Int.castRingHom (ZMod p)))
      ((toPoly g).map (Int.castRingHom (ZMod p))))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hpp : x.regs pp = p) (hkk : x.regs kk = k)
    (hf : IntView w x.mem (x.regs pf) f F) (hlf : x.regs lf = f.length)
    (hh : IntView w x.mem (x.regs ph) h F) (hlh : x.regs lh = h.length)
    (hg : IntView w x.mem (x.regs pg) g F) (hlg : x.regs lg = g.length)
    (hKf : IntListBound f Kf) (hKh : IntListBound h Kh) (hKg : IntListBound g Kh)
    (hKp : p < 2 ^ Kp)
    (hfit : Fits w (F + alloc f.length h.length g.length k Kf Kh Kp)) :
    ∃ y, ExecWithin w program x y (time f.length h.length g.length k p Kf Kh Kp) ∧
      F ≤ y.regs rh ∧
      IntListAt w y.mem (y.regs rh) (henselLift p f h g k).1 (y.regs frontier) ∧
      F ≤ y.regs rg ∧
      IntListAt w y.mem (y.regs rg) (henselLift p f h g k).2 (y.regs frontier) ∧
      y.regs frontier ≤ F + alloc f.length h.length g.length k Kf Kh Kp ∧
      (∀ q < F, y.mem q = x.mem q) := by
  have hallocv : alloc f.length h.length g.length k Kf Kh Kp = setupAlloc h.length g.length Kh +
      (k - 1) * stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp := rfl
  have hE1 : 1 ≤ stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp := by
    unfold stepAlloc HenselUpdW.alloc OfRes.alloc
    omega
  have hk1 : Fits w (k - 1) := hfit.of_le (by
    have : k - 1 ≤ (k - 1) * stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp :=
      Nat.le_mul_of_pos_right _ hE1
    omega)
  obtain ⟨y₀, hy₀, PT, F₀, hFF₀, hF₀le, htt, hI0, hfM, hhbM, hgbM, htM, hpM, hm1M, hmem⟩ :=
    setup_exec (E := stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) hp x
      hmon hbeta hhalf hF hpp hkk hf hlf hh hlh hg hlg hKh hKg hk1 (hfit.of_le (by omega))
  have hfitS : Fits w (F₀ + (k - 1) *
      stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) :=
    hfit.of_le (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn) (N := k - 1)
    (T := stepTime f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) (body := step)
    (fun t y => Inv p w f h g k (x.regs pf) (F + 6 + 2) (F + 6 + 2 + (trim h).length + 1) PT F
      (F + 3) F F₀ (stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) y₀.mem
      t y)
    (fun y hy => hy.2.2.2.2.2.2.1)
    (fun y hy hn => step_exec hp hmon hfac hcop hKf hKp hFF₀ hfM hhbM hgbM htM hpM hm1M hfitS
      y hy hn)
    (by rw [htt]; omega) (by rw [htt]; exact hI0)
  rw [htt, Nat.sub_zero] at hy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLH, hLG, hHk, -, hGk, -, -, -, hFE',
    hM'⟩ := hyI
  refine WP.exists_execWithin ?_
  unfold program
  refine WP.seq ?_
  refine WP.of_execWithin hy₀ ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy ?_
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    omega
  · wram_simp
    omega
  · wram_simp
    exact hHk
  · wram_simp
    omega
  · wram_simp
    exact hGk
  · wram_simp
    omega
  · intro q hq
    wram_simp
    rw [hM' q (by omega), hmem q hq]

end HenselLiftW

end ShortestVectorLIP.WordRAM
