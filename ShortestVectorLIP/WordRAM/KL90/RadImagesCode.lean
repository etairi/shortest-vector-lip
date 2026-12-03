import ShortestVectorLIP.WordRAM.KL90.SolNormCodes

/-!
# [KL90] stage W3 on the word RAM: the interface of the radical chain

The images `radImages O S = chainLoop O (n² + 1) S` of the generators under the homomorphism `ψ` of
`Algorithm/KL90/RadicalChain.lean` (kernel: the solvable radical of `⟨S⟩`) are used by P16 and P6
(this stage), by the socle factorization (P15) and by RadQ. They enter those programs through the
code structure `RadImagesCodeW O` (program, registers, monotone bound, contract in the shape
`CitedRun` of `WordRAM/OracleContracts.lean`), instantiated by `RadImagesW C L Z`
(`RadicalChainW.lean`). No result of the paper is proved here.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- **The radical chain on the word RAM**: a program computing `radImages O S` within
`time n |S|` instructions (which also bound the allocation). -/
structure RadImagesCodeW (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: the degree `n`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to `radImages O S`. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, nn, beta, half, frontier, res].Nodup
  /-- The instruction bound (degree, number of generators). -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {n n' s s' : ℕ}, n ≤ n' → s ≤ s' → time n s ≤ time n' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n f : ℕ} {S : List (Equiv.Perm (Fin n))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = n →
    PermListAt w x.mem (x.regs pS) S f → Fits w (f + time n S.length) →
    CitedRun w code x frontier [pS, nn, beta, half] f (time n S.length) fun y =>
      PermListAt w y.mem (y.regs res) (radImages O S) (y.regs frontier)

/-- `RadImagesCodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem RadImagesCodeW.exec_rename {O : MembershipOracle} (R : RadImagesCodeW O) {r' : ℕ}
    {g : Fin R.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs (g R.beta) = radix w)
    (hhalf : x.regs (g R.half) = w / 2) (hf : x.regs (g R.frontier) = f)
    (hnn : x.regs (g R.nn) = n) (hS : PermListAt w x.mem (x.regs (g R.pS)) S f)
    (hfit : Fits w (f + R.time n S.length)) :
    CitedRunIn g w R.code x R.frontier [R.pS, R.nn, R.beta, R.half] f (R.time n S.length)
      fun y => PermListAt w y.mem (y.regs R.res) (radImages O S) (y.regs R.frontier) :=
  (R.exec (x.comap g) hw hbeta hhalf hf hnn hS hfit).rename hg

end ShortestVectorLIP.WordRAM.KL90W
