import ShortestVectorLIP.WordRAM.SW19.CoSetFinal2

/-!
# [SW19, Lemma 15] on the word RAM: the finals of the collections of CL_Set, part 3 (M9, W5)

The shared part `finPre` of the finals of the collections `eqMix` and `ne` of CL_Set, composed from
its six phases (`WordRAM/SW19/CoSetFinal.lean`, `CoSetFinal2.lean`). It proves no numbered statement
of [SW19] or of the paper.

## Main results

* `pairs_of_class`, `zip_facts`: the cells of a stored class and the facts of the stored entries;
* **`finPre_exec`**: from the chain of the answers `l`, the bundle instances `ys`, the array of the
  second items `ss` (any layout `SA`), the array of the class instances
  `finInsts O mkI (ys.zip (l.reverse.zip ss))` (any instance layout `IA`, from the records
  `[→class, g7, pC]` by `hrec`), within `preTime` instructions and `preAlloc` cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

section Facts

variable {N : ℕ} {β : Type}

/-- **The facts of the stored entries** from facts at each index. -/
theorem zip_facts {α γ : Type} {es : List α} {ents : List γ} (P : α → γ → Prop)
    (h : ∀ i (hi : i < es.length) (hi' : i < ents.length), P es[i] ents[i]) :
    ∀ p ∈ es.zip ents, P p.1 p.2 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [List.getElem_zip]
  rw [List.length_zip] at hi
  exact h i (by omega) (by omega)

/-- **The cells of a stored class**: a class of pairs (stored entry, entry) stored by its stored
entries (`PairListAt`) gives the cells of the list of the pairs (answer, item) of its entries. -/
theorem pairs_of_class {w : ℕ} {m : ℕ → ℕ} {B f : ℕ}
    (SA : (ℕ → ℕ) → ℕ → β → ℕ → Prop) {cl : List ((ℕ × ℕ) × (SetInst N × LCoset N × β))}
    (hB : PairListAt w m B (cl.map Prod.fst) f)
    (hZ : ∀ p ∈ cl, LCosetAt w m p.1.1 p.2.2.1 f ∧ SA m p.1.2 p.2.2.2 f) :
    B + 1 + 2 * (cl.map fun p => (p.2.2.1, p.2.2.2)).length ≤ f ∧
      m B = (cl.map fun p => (p.2.2.1, p.2.2.2)).length ∧
      ∀ k (hk : k < (cl.map fun p => (p.2.2.1, p.2.2.2)).length),
        LCosetAt w m (m (B + 1 + 2 * k)) (cl.map fun p => (p.2.2.1, p.2.2.2))[k].1 f ∧
          SA m (m (B + 2 + 2 * k)) (cl.map fun p => (p.2.2.1, p.2.2.2))[k].2 f := by
  obtain ⟨hBf, hlen, hcells⟩ := hB
  simp only [List.length_map] at hBf hlen ⊢
  refine ⟨hBf, hlen, fun k hk => ?_⟩
  obtain ⟨e₁, e₂⟩ := hcells k (by simp only [List.length_map]; exact hk)
  simp only [List.getElem_map] at e₁ e₂ ⊢
  rw [e₁, e₂]
  exact hZ _ (List.getElem_mem hk)

end Facts

namespace CollectResumeW

variable {O : MembershipOracle}

section Pre

variable (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **The shared part of the finals on the word RAM.** With the chain of the answers `l` at `nch`
(`|l| = n` in `i1`), the bundle instances `ys` at `pbs` (`SetInstListAt`), the second items `ss` at
`g6` (`PtrArrAt SA`), `|ys| = |ss| = n`, below the frontier `F`, and the bounds `tm`, `gm`, `nm` on
the pairs, generators and object sizes of the instances: the array at `pin` of the class instances
`finInsts O mkI (ys.zip (l.reverse.zip ss))`, for an instance layout `IA` given by `hrec` on the
records `[→class, g7, pC]`, within `preTime` instructions and `preAlloc` cells. -/
theorem finPre_exec {β I : Type} {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkS C))
    {F N n tm gm nm Ya G6 : ℕ} {ys : List (SetInst N)} {l : List (LCoset N)} {ss : List β}
    (SA : (ℕ → ℕ) → ℕ → β → ℕ → Prop)
    (hSAmm : ∀ {m m' : ℕ → ℕ} {q f : ℕ} {b : β}, SA m q b f → (∀ c < f, m' c = m c) →
      SA m' q b f)
    (hSAmono : ∀ {m : ℕ → ℕ} {q f f' : ℕ} {b : β}, SA m q b f → f ≤ f' → SA m q b f')
    (IA : (ℕ → ℕ) → ℕ → I → ℕ → Prop) (mkI : List (LCoset N × β) → I)
    (hrec : ∀ {m : ℕ → ℕ} {f : ℕ} (q B : ℕ) (cl : List (LCoset N × β)),
      (∀ c < F, m c = x.mem c) → F ≤ f → q + 2 < f → m q = B → m (q + 1) = x.regs g7 →
      m (q + 2) = x.regs pC → B + 1 + 2 * cl.length ≤ f → m B = cl.length →
      (∀ k (hk : k < cl.length), LCosetAt w m (m (B + 1 + 2 * k)) cl[k].1 f ∧
        SA m (m (B + 2 + 2 * k)) cl[k].2 f) → IA m q (mkI cl) f)
    (hF : x.regs frontier = F) (hone : x.regs one = 1) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hch : MatchChainAt w x.mem (x.regs nch) l F) (hll : l.length = n) (hi1 : x.regs i1 = n)
    (hpbs : x.regs pbs = Ya) (hys : SetInstListAt w x.mem Ya ys F) (hyl : ys.length = n)
    (hg6 : x.regs g6 = G6) (hss : PtrArrAt SA x.mem G6 ss F) (hsl : ss.length = n)
    (htm : ∀ y ∈ ys, y.L.length ≤ tm) (hgm : ∀ y ∈ ys, setGens y.L ≤ gm)
    (hnm : ∀ y ∈ ys, Keys.objSize (setEmb y) ≤ nm)
    (hfit : Fits w (F + preAlloc C N n tm gm nm)) :
    ∃ y, ExecWithin w (finPre C) x y (preTime C N n tm gm nm) ∧
      PtrArrAt IA y.mem (y.regs pin) (finInsts O mkI (ys.zip (l.reverse.zip ss)))
        (y.regs frontier) ∧
      F ≤ y.regs pin ∧ y.regs frontier ≤ F + preAlloc C N n tm gm nm ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      y.regs nn = x.regs nn ∧ y.regs pD = x.regs pD ∧ y.regs zero = x.regs zero ∧
      ∀ r : Fin (40 + bkS C), r.val < 6 → r ≠ frontier → y.regs r = x.regs r := by
  have hal : preAlloc C N n tm gm nm = (n + 1) + n * keyAlloc C N tm gm nm + (n + 1) +
      (2 * n + 1) + OrdClassesW.alloc n + (4 * n + 1) := rfl
  have htmE : preTime C N n tm gm nm = (n * 8 + 10) + (n * (keyTime C N tm gm nm + 2) + 4) +
      (n * 8 + 10) + (n * 15 + 10) + (OrdClassesW.time n (SerW.serBound N nm) + 10) +
      (n * 16 + 10) := rfl
  have hG6f := hss.1
  rw [hsl] at hG6f
  -- the answers in order
  obtain ⟨y₁, hy₁, y₁hd, hans₁, y₁fr, y₁low, y₁regs⟩ :=
    fa_exec C x (l := l) hF hone hch (by rw [hi1, hll]) (hfit.of_le (by rw [hal, hll]; omega))
  rw [hll] at hy₁ hans₁ y₁fr
  have hansl : l.reverse.length = n := by rw [List.length_reverse, hll]
  have r₁ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ hd → r ≠ t → r ≠ dst → r ≠ cur → r ≠ k →
      r ≠ frontier → y₁.regs r = x.regs r := y₁regs
  -- the keys
  obtain ⟨y₂, hy₂, hkc₂, y₂lo, y₂hi, y₂low, y₂regs⟩ :=
    fk_exec C hw y₁ (F := F + n + 1) (Ya := Ya) (Ha := F) (ys := ys) (ans := l.reverse)
      (tm := tm) (gm := gm) (nm := nm) y₁fr
      (by rw [r₁ pbs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpbs])
      ((hys.mono_mem y₁low).mono (by omega)) y₁hd hans₁ hyl hansl
      (by rw [r₁ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi1])
      (by rw [r₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      (by rw [r₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
      (by rw [r₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
      htm hgm hnm (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hkc₂ y₂lo y₂hi
  have r₂ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ t → r ≠ u → r ≠ kap → r ≠ kch → r ≠ kk →
      r ≠ frontier → y₂.regs r = y₁.regs r := y₂regs
  have hkn : (bundleKeys O ys l.reverse).length = n := by rw [length_bundleKeys]; omega
  -- the keys in order
  obtain ⟨y₃, hy₃, y₃hk, hks₃, y₃fr, y₃low, y₃regs⟩ :=
    fr_exec C y₂ (l := (bundleKeys O ys l.reverse).reverse) hF₂
      (by rw [r₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      hkc₂
      (by rw [r₂ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi1,
        List.length_reverse, hkn])
      (hfit.of_le (by rw [hal, List.length_reverse, hkn]; omega))
  rw [List.length_reverse, hkn, List.reverse_reverse] at hks₃
  rw [List.length_reverse, hkn] at hy₃ y₃fr
  have r₃ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ hk → r ≠ t → r ≠ dst → r ≠ cur → r ≠ k →
      r ≠ frontier → y₃.regs r = y₂.regs r := y₃regs
  -- the entries
  obtain ⟨y₄, hy₄, y₄pe, hes₄, y₄fr, y₄low, y₄regs⟩ :=
    fe_exec C y₃ (F := F₂ + n + 1) (Ha := F) (G6 := G6) (n := n) y₃fr
      (by rw [r₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      (by rw [r₃ hd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₂ hd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁hd])
      (by rw [r₃ g6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₂ g6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ g6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hg6])
      (by rw [r₃ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₂ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ i1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi1])
      (by omega) (by omega) (hfit.of_le (by rw [hal]; omega))
  have r₄ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ pe → r ≠ t → r ≠ u → r ≠ s → r ≠ kk →
      r ≠ frontier → y₄.regs r = y₃.regs r := y₄regs
  -- the classes
  have hℓ : ∀ s' ∈ bundleKeys O ys l.reverse, s'.length ≤ SerW.serBound N nm := by
    intro s' hs
    rw [bundleKeys, List.mem_map] at hs
    obtain ⟨e, he, rfl⟩ := hs
    have hy := (List.of_mem_zip he).1
    have h1 := length_ser_le O (CanonTransporter.relabelObj e.2.1 (setEmb e.1))
    rw [objSize_relabelObj] at h1
    unfold SerW.serBound
    exact h1.trans (Nat.mul_le_mul_left _ (hnm _ hy))
  obtain ⟨y₅, hy₅, y₅lo, hcl₅, y₅hi, y₅low, y₅regs⟩ :=
    fo_exec C hw y₄ (F := F₂ + n + 1 + 2 * n + 1) (ℓ := SerW.serBound N nm)
      (es := (List.range n).map fun j => (y₃.mem (F + 1 + j), y₃.mem (G6 + 1 + j)))
      (ks := bundleKeys O ys l.reverse) y₄fr (by rw [y₄pe]; exact hes₄)
      (by rw [r₄ hk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            y₃hk]
          exact (hks₃.mono_mem fun c hc => y₄low c (by omega)).mono (by omega))
      (by rw [List.length_map, List.length_range, hkn]) hℓ
      (hfit.of_le (by rw [hal, hkn]; omega))
  rw [hkn] at hy₅ y₅hi
  have r₅ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ pcl → r ≠ frontier →
      y₅.regs r = y₄.regs r := y₅regs
  obtain ⟨Pc, hPc⟩ : ∃ v, y₅.regs pcl = v := ⟨_, rfl⟩
  rw [hPc] at hcl₅ y₅lo
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  rw [hF₅] at hcl₅ y₅hi
  -- Level F
  set es := (List.range n).map fun j => (y₃.mem (F + 1 + j), y₃.mem (G6 + 1 + j)) with hes
  set ents := ys.zip (l.reverse.zip ss) with hents
  have hentsl : ents.length = n := by
    rw [hents, List.length_zip, List.length_zip]; omega
  have hesl : es.length = n := by rw [hes, List.length_map, List.length_range]
  have hks_eq : bundleKeys O ys l.reverse = ents.map (entKey O) :=
    (map_entKey_zip O ys l.reverse ss (by omega)).symm
  set ZC := ordClasses (entKey O ∘ Prod.snd) (es.zip ents) with hZC
  have hCL : (ordClasses Prod.snd (es.zip (bundleKeys O ys l.reverse))).map (List.map Prod.fst) =
      ZC.map (List.map Prod.fst) := by
    rw [hks_eq]; exact classes_zip_keys es ents (entKey O)
  have hinsts : finInsts O mkI ents = ZC.map fun cl => mkI (cl.map fun p => (p.2.2.1, p.2.2.2)) :=
    finInsts_eq_zip O mkI es ents (by omega)
  rw [hCL] at hcl₅
  have hZCl : ZC.length ≤ n := by
    rw [hZC]
    exact (length_ordClasses_le _ _).trans (by rw [List.length_zip]; omega)
  have hF₅lo : F₂ + n + 1 + 2 * n + 1 ≤ F₅ := by have := hcl₅.1; omega
  -- the class records
  obtain ⟨y₆, hy₆, y₆pin, y₆F, y₆rec, y₆fr, y₆low, y₆regs⟩ :=
    fi_exec C y₅ (F := F₅) (Pc := Pc) (CL := ZC.map (List.map Prod.fst)) hF₅
      (by rw [r₅ one (by simp) (by simp) (by simp), r₄ one (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp),
        r₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      hPc hcl₅ (hfit.of_le (by rw [hal, List.length_map]; omega))
  rw [List.length_map] at hy₆ y₆F y₆rec y₆fr
  have r₆ : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ nc → r ≠ pin → r ≠ t → r ≠ u → r ≠ s →
      r ≠ rr → r ≠ kk → r ≠ frontier → y₆.regs r = y₅.regs r := y₆regs
  -- the registers
  have keep : ∀ r : Fin (40 + bkS C), r.val < 40 → r ≠ hd → r ≠ t → r ≠ dst → r ≠ cur →
      r ≠ k → r ≠ u → r ≠ kap → r ≠ kch → r ≠ kk → r ≠ hk → r ≠ pe → r ≠ s → r ≠ pcl →
      r ≠ nc → r ≠ pin → r ≠ rr → r ≠ frontier → y₆.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
    rw [r₆ r hr h₁₄ h₁₅ h₂ h₆ h₁₂ h₁₆ h₉ h₁₇, r₅ r hr h₁₃ h₁₇, r₄ r hr h₁₁ h₂ h₆ h₁₂ h₉ h₁₇,
      r₃ r hr h₁₀ h₂ h₃ h₄ h₅ h₁₇, r₂ r hr h₂ h₆ h₇ h₈ h₉ h₁₇, r₁ r hr h₁ h₂ h₃ h₄ h₅ h₁₇]
  have y₅g7 : y₅.regs g7 = x.regs g7 := by
    rw [r₅ g7 (by simp) (by simp) (by simp),
      r₄ g7 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₃ g7 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₂ g7 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₁ g7 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  have y₅pC : y₅.regs pC = x.regs pC := by
    rw [r₅ pC (by simp) (by simp) (by simp),
      r₄ pC (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₃ pC (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₂ pC (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₁ pC (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  -- memory
  have y₆₅ : ∀ c < F₅, y₆.mem c = y₅.mem c := y₆low
  have y₆₁ : ∀ c < F + n + 1, y₆.mem c = y₁.mem c := fun c hc => by
    rw [y₆low c (by omega), y₅low c (by omega), y₄low c (by omega), y₃low c (by omega),
      y₂low c hc]
  have y₆x : ∀ c < F, y₆.mem c = x.mem c := fun c hc => by
    rw [y₆₁ c (by omega), y₁low c hc]
  have y₃₁ : ∀ c < F + n + 1, y₃.mem c = y₁.mem c := fun c hc => by
    rw [y₃low c (by omega), y₂low c hc]
  have hF₆ : F₅ + 1 + 4 * ZC.length ≤ F + preAlloc C N n tm gm nm := by rw [hal]; omega
  -- the stored entries
  have hZ : ∀ p ∈ es.zip ents, LCosetAt w y₆.mem p.1.1 p.2.2.1 (F₅ + 1 + 4 * ZC.length) ∧
      SA y₆.mem p.1.2 p.2.2.2 (F₅ + 1 + 4 * ZC.length) := by
    refine zip_facts (fun (e : ℕ × ℕ) (x' : SetInst N × LCoset N × β) => LCosetAt w y₆.mem e.1 x'.2.1 (F₅ + 1 + 4 * ZC.length) ∧
      SA y₆.mem e.2 x'.2.2 (F₅ + 1 + 4 * ZC.length)) fun i hi hi' => ?_
    have hin : i < n := by omega
    simp only [hes, hents, List.getElem_map, List.getElem_range, List.getElem_zip]
    constructor
    · have h := hans₁.2.2 i (by omega)
      rw [y₃₁ _ (by omega)]
      exact (h.mono_mem y₆₁).mono (by omega)
    · have h := hss.2.2 i (by omega)
      rw [y₃low _ (by omega), y₂low _ (by omega), y₁low _ (by omega)]
      exact hSAmono (hSAmm h y₆x) (by omega)
  -- the instances
  have hFpin : F ≤ F₅ := by omega
  refine ⟨y₆, ?_, ?_, ?_, ?_, y₆x, ?_, ?_, ?_, ?_⟩
  · unfold finPre
    refine (hy₁.seq (hy₂.seq (hy₃.seq (hy₄.seq (hy₅.seq hy₆))))).mono ?_
    have : ZC.length * 16 ≤ n * 16 := Nat.mul_le_mul_right _ hZCl
    rw [htmE]
    omega
  · rw [y₆pin, y₆fr, hinsts]
    refine ⟨by rw [List.length_map]; omega, by rw [y₆F, List.length_map], fun k hk => ?_⟩
    rw [List.length_map] at hk
    obtain ⟨e₁, e₂, e₃, e₄⟩ := y₆rec k hk
    rw [List.getElem_map, e₁]
    have hB := hcl₅.2.2 k (by rw [List.length_map]; exact hk)
    rw [List.getElem_map] at hB
    obtain ⟨Bp, hBp⟩ : ∃ v, y₅.mem (Pc + 1 + k) = v := ⟨_, rfl⟩
    rw [hBp] at hB e₂
    have hB₆ : PairListAt w y₆.mem Bp (ZC[k].map Prod.fst) (F₅ + 1 + 4 * ZC.length) :=
      (hB.mono_mem y₆₅).mono (by omega)
    have hZk : ∀ p ∈ ZC[k], LCosetAt w y₆.mem p.1.1 p.2.2.1 (F₅ + 1 + 4 * ZC.length) ∧
        SA y₆.mem p.1.2 p.2.2.2 (F₅ + 1 + 4 * ZC.length) :=
      fun p hp => hZ p (mem_of_mem_ordClasses (List.getElem_mem hk) hp)
    obtain ⟨hc₁, hc₂, hc₃⟩ := pairs_of_class SA hB₆ hZk
    exact hrec _ Bp _ y₆x (by omega) (by omega) e₂ (by rw [e₃, y₅g7]) (by rw [e₄, y₅pC]) hc₁ hc₂
      hc₃
  · rw [y₆pin]; exact hFpin
  · rw [y₆fr]; exact hF₆
  · rw [keep nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
  · rw [keep pD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
  · rw [keep zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
  · intro r hr h₁
    rcases r with ⟨r, hr'⟩
    simp only at hr
    refine keep ⟨r, hr'⟩ (by simp only; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁ <;>
    · intro e
      simp only [Fin.mk.injEq] at e
      omega

end Pre

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
