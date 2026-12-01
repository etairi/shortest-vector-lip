import ShortestVectorLIP.WordRAM.Factoring.HenselW6

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, VII: calling the lift

`HenselLiftW.call` runs `HenselLiftW.program` (`HenselW5.lean`, `HenselW6.lean`) in the bank
`0, …, 144` of a larger register file, and `HenselLiftW.call_exec` transports
`HenselLiftW.exec`: the two lists of `henselLift p f h g k` at addresses at least the frontier,
with every register outside the bank, other than the outputs and the frontier, unchanged.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace HenselLiftW

/-- Call `HenselLiftW.program` in the bank `0, …, 144` of a file of `n ≥ 145` registers. -/
def call {n : ℕ} (hn : 145 ≤ n)
    (rpf rlf rph rlh rpg rlg rp rk rbeta rhalf rfr rrh rrg : Fin n) : Code .standard n :=
  let gg := natBank hn
  let bpf := gg pf; let blf := gg lf; let bph := gg ph; let blh := gg lh; let bpg := gg pg
  let blg := gg lg; let bp := gg pp; let bk := gg kk; let bbeta := gg beta; let bhalf := gg half
  let bfr := gg frontier; let brh := gg rh; let brg := gg rg
  ram[ bpf ← rpf; blf ← rlf; bph ← rph; blh ← rlh; bpg ← rpg; blg ← rlg; bp ← rp; bk ← rk;
    bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename gg⟫; rrh ← brh; rrg ← brg;
    rfr ← bfr ]

/-- **Calling the Hensel lift.** `HenselLiftW.exec` through `call`, for caller registers outside
the bank: the lists of `henselLift p f h g k` at addresses `≥ F` in `rrh` and `rrg`, the new
frontier in `rfr`; every register outside the bank other than `rrh`, `rrg`, `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [Fact p.Prime] (hn : 145 ≤ n)
    {rpf rlf rph rlh rpg rlg rp rk rbeta rhalf rfr rrh rrg : Fin n}
    (hrlf : ∀ i, natBank hn i ≠ rlf) (hrph : ∀ i, natBank hn i ≠ rph)
    (hrlh : ∀ i, natBank hn i ≠ rlh) (hrpg : ∀ i, natBank hn i ≠ rpg)
    (hrlg : ∀ i, natBank hn i ≠ rlg) (hrp : ∀ i, natBank hn i ≠ rp)
    (hrk : ∀ i, natBank hn i ≠ rk) (hrbeta : ∀ i, natBank hn i ≠ rbeta)
    (hrhalf : ∀ i, natBank hn i ≠ rhalf) (hrfr : ∀ i, natBank hn i ≠ rfr)
    (hrrh : ∀ i, natBank hn i ≠ rrh) (hrrg : ∀ i, natBank hn i ≠ rrg)
    (h₁ : rrh ≠ rrg) (h₂ : rrh ≠ rfr) (h₃ : rrg ≠ rfr)
    (hp : p < radix w) (x : Data n) {f h g : List ℤ} {k F Kf Kh Kp : ℕ}
    (hmon : (toPoly h).Monic) (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map (Int.castRingHom (ZMod p)))
      ((toPoly g).map (Int.castRingHom (ZMod p))))
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hF : x.regs rfr = F)
    (hpp : x.regs rp = p) (hkk : x.regs rk = k)
    (hf : IntView w x.mem (x.regs rpf) f F) (hlf : x.regs rlf = f.length)
    (hh : IntView w x.mem (x.regs rph) h F) (hlh : x.regs rlh = h.length)
    (hg : IntView w x.mem (x.regs rpg) g F) (hlg : x.regs rlg = g.length)
    (hKf : IntListBound f Kf) (hKh : IntListBound h Kh) (hKg : IntListBound g Kh)
    (hKp : p < 2 ^ Kp)
    (hfit : Fits w (F + alloc f.length h.length g.length k Kf Kh Kp)) :
    ∃ y, ExecWithin w (call hn rpf rlf rph rlh rpg rlg rp rk rbeta rhalf rfr rrh rrg) x y
        (time f.length h.length g.length k p Kf Kh Kp + 14) ∧
      F ≤ y.regs rrh ∧
      IntListAt w y.mem (y.regs rrh) (henselLift p f h g k).1 (y.regs rfr) ∧
      F ≤ y.regs rrg ∧
      IntListAt w y.mem (y.regs rrg) (henselLift p f h g k).2 (y.regs rfr) ∧
      y.regs rfr ≤ F + alloc f.length h.length g.length k Kf Kh Kp ∧
      (∀ q < F, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank hn i ≠ j) → j ≠ rrh → j ≠ rrg → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank hn i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (HenselLiftW.exec hp (x₁.comap (natBank hn)) (f := f) (h := h) (g := g) (k := k)
    (F := F) (Kf := Kf) (Kh := Kh) (Kp := Kp) hmon hfac hcop
    (by show x₁.regs (natBank hn beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank hn half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (natBank hn frontier) = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs (natBank hn pp) = p; subst hx₁; wram_simp [hpp])
    (by show x₁.regs (natBank hn kk) = k; subst hx₁; wram_simp [hkk])
    (by show IntView w x₁.mem (x₁.regs (natBank hn pf)) f F; rw [em₁]; subst hx₁; wram_simp
        exact hf)
    (by show x₁.regs (natBank hn lf) = f.length; subst hx₁; wram_simp [hlf])
    (by show IntView w x₁.mem (x₁.regs (natBank hn ph)) h F; rw [em₁]; subst hx₁; wram_simp
        exact hh)
    (by show x₁.regs (natBank hn lh) = h.length; subst hx₁; wram_simp [hlh])
    (by show IntView w x₁.mem (x₁.regs (natBank hn pg)) g F; rw [em₁]; subst hx₁; wram_simp
        exact hg)
    (by show x₁.regs (natBank hn lg) = g.length; subst hx₁; wram_simp [hlg])
    hKf hKh hKg hKp hfit)
    renamed (natBank_injective hn)
    with y ⟨⟨hrh, hH, hrg, hG, hfr, hmem⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hrh, by wram_simp; exact hH, by wram_simp; exact hrg,
    by wram_simp; exact hG, by wram_simp; exact hfr, fun q hq => by wram_simp; rw [hmem q hq, em₁],
    fun j hj b₁ b₂ b₃ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end HenselLiftW

end ShortestVectorLIP.WordRAM
