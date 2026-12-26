module

public import BeyondBaseNPWrapAudit
public import Produce74AssembleAudit
public import Imp13ProbeAudit
public import BeyondImp038NPCatalogueAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPProduce

open UDG.Ram BaseNPLift BaseNPMergeSafe BaseNPSetupKeys BaseNPBfs BaseNPGeomClass
  BaseNPWrap BaselineAudit BeyondImp038Param Set

macro_rules
  | `(tactic| adm) => `(tactic| (refine adm_floor' (by omega) ?_; adm))

section Total

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem totalScan74_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v)) (hn : 0 < n)
    {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (totalScan74 bfs74) σ := by
  have hbfs := bfs74_seeds
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  unfold totalScan74
  gstep subCells_spec (by vr_read dN) (by vr_read dN)
  gstep subCells_spec (by vr_read dN) (by vr_read dN)
  gstep subCells_spec (by vr_read dN) (by vr_read dN)
  gstep copyWordCell_spec (by vr_read dN)
  gstep addConstCell_spec (by vr_read dW)
  gstep subCells_spec (by vr_read) (by vr_read)

  refine gseq hmem (by rfl) (apSeedLoop_spec (Sd := regionBase n .bfsWork + 16) (si := 0)
    hn (by omega) (by omega) (by vr_val) (by vr_val) (by vr_val) (by vr_val)) ?_
  rintro m₄ k₄ ⟨marks, f₄, c₄⟩ σ₄ hmem
  have n4 : m₄ (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := by
    rw [f₄.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have w4 : m₄ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [f₄.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW

  gstep storeWordDeref_spec (p := regionBase n .bfsWork) n4 w4

  have fA : FrameOn (fun a ↦ (177 ≤ a ∧ a < 185) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) := by
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.trans ?_ (f₄.mono fun a h ↦ by omega)
    vr_frame
  have dir₅ : Dir74 (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) n
      ctx.Δ := dir.of_same (fA.same fun a h1 h2 ↦ by
        simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₅ := input.of_frame fA (by omega) (fun a h1 h2 ↦ by omega)
  have ready₅ : BfsReady74 ctx.point
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) :=
    hbfs.ready_frame ctx m _ ready
      (fA.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fA.same fun a h1 h2 ↦ by omega) (fA.same fun a h1 h2 ↦ by omega)
      (fA.same fun a h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
      (bfsDepth74 n) n := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  let s : Fin n := ⟨0, hn⟩
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
        (bfsSeed74 n + v) (if v ∈ ({s} : Finset (Fin n)) then 1 else 0) := by
    intro v
    have mv := marks v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hv : (v : ℕ) = 0
    · have mem : v ∈ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e1 : (if (v : ℕ) = 0 then 1 else 0) = 1 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e1] at mv
      exact mv
    · have mem : v ∉ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e0 : (if (v : ℕ) = 0 then 1 else 0) = 0 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e0] at mv
      exact mv
  rw [← hmem] at dir₅ input₅ ready₅ depth seedCells

  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact bfsSeeds_gen_of_input hpt (by omega) dir₅ input₅ ready₅ depth {s} seedCells

public theorem total74_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v)) (hn : 0 < n)
    {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (total74 bfs74) σ := by
  unfold total74
  exact GeneratesAt.seq (totalScan74_gen hpt hn hmem dir input ready)
    fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

end Total

section Kind

variable {w : ℕ} {L : Set ℝ}

public theorem kindCell74_gen {d dst xS yS : ℕ} {x y : ℝ} {σ : Store w}
    (xC : σ.memory (BitVec.ofNat w xS) = some (.real x))
    (yC : σ.memory (BitVec.ofNat w yS) = some (.real y))
    (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) (six : ((6 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 6)) (kindCell74 dst xS yS) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold kindCell74 computeCellResidues
  repeat' gs2
  all_goals trivial

local macro "kframe" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact GeomKind74Frame.refl _
  | refine GeomKind74Frame.update ?_ (by omega) (by omega))))

public theorem kindBody_gen {C n I KA i : ℕ} {point : Fin n → ℝ × ℝ} {m0 : Mem w}
    {σ : Store w} (ctrl : C + 6 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KA)
    (top : KA + n ≤ 2 ^ w) (input : InputAt m0 I point)
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (six : ((6 : ℚ) : ℝ) ∈ Adm L 0)
    (inv : GeomKindInv74 C n I KA point m0 (i + 1) σ.memory) :
    GeneratesAt (Adm L 9) (geomKindBody74 C) σ := by
  obtain ⟨hi, fr, cC, cP, cQ, -⟩ := inv
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at fr cC cP cQ
  have hj : n - (i + 1) < n := by omega
  have xC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
      some (.real (point ⟨n - (i + 1), hj⟩).1) := by
    rw [fr (I + 1 + 2 * (n - (i + 1))) (by omega) (by omega) (by omega)]
    exact inputAt_point_fst input ⟨n - (i + 1), hj⟩
  have yC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
      some (.real (point ⟨n - (i + 1), hj⟩).2) := by
    rw [fr (I + 1 + 2 * (n - (i + 1)) + 1) (by omega) (by omega) (by omega)]
    exact inputAt_point_snd input ⟨n - (i + 1), hj⟩
  obtain ⟨dx, dy⟩ := cell_adm hp two ⟨n - (i + 1), hj⟩
  simp only [cellX74, cellY74] at dx dy
  have six3 : ((6 : ℚ) : ℝ) ∈ Adm L 3 := Adm.mono L (Nat.zero_le 3) six
  unfold geomKindBody74
  gstepG (GeneratesAt.mono (Adm.mono L (show 1 + 2 ≤ 9 by norm_num))
      (pointCell74_gen (e := 1) (by rw [hmem]; exact cP) (by rw [hmem]; exact xC)
        (by rw [hmem]; exact yC) (hp _).1 (hp _).2 (Adm.mono L (Nat.zero_le 1) two))) ;
    (pointCell74_spec (q := point ⟨n - (i + 1), hj⟩) cP xC yC)
  refine GeneratesAt.seq (kindCell74_gen (d := 3) (by rw [hmem]; cell_read [Holds])
    (by rw [hmem]; cell_read [Holds]) dx dy six3) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem geomKind74_gen {C n I S : ℕ} {point : Fin n → ℝ × ℝ} {σ : Store w}
    (ctrl : C + 6 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ S + stVec n 0)
    (top : S + stVec n 0 + n ≤ 2 ^ w)
    (nCell : Holds σ.memory dir74N n) (iCell : Holds σ.memory (dir74Base .input) I)
    (sCell : Holds σ.memory (dir74Base .staticData) S) (input : InputAt σ.memory I point)
    (hp : ∀ v, (point v).1 ∈ Adm L 1 ∧ (point v).2 ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 0)
    (six : ((6 : ℚ) : ℝ) ∈ Adm L 0) :
    GeneratesAt (Adm L 9) (geomKind74 C) σ := by
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at nCell iCell sCell input
  have hN : dir74N = 193 := rfl
  have hI : dir74Base .input = 225 := rfl
  have hS : dir74Base .staticData = 227 := rfl
  have h16 : stVec n 0 = 16 := by unfold stVec; omega
  generalize hK : S + stVec n 0 = KA at hiI top
  unfold geomKind74
  gstep addConstCell_spec iCell
  gstep copyWordCell_spec (by cell_read [Holds])
  gstep addConstCell_spec (by cell_read [Holds])
  gstep copyWordCell_spec (by cell_read [Holds])
  have e0 : I + 1 + 2 * (n - n) = I + 1 := by omega
  have eQ : S + 16 = KA + (n - n) := by omega
  refine whileCell_gen (Inv := GeomKindInv74 C n I KA point m)
    (fun i m' h ↦ ⟨h.2.2.1, by have := h.1; omega⟩)
    (fun i m' h ↦ MemSpec.mono (geomKindBody74_step ctrl lowI hiI top input i m' h)
      fun _ _ h ↦ h.1)
    (fun i τ h ↦ kindBody_gen ctrl lowI hiI top input hp two six h) (N := n) ?_
  rw [hmem]
  exact ⟨le_rfl, by kframe, by cell_read [Holds], by cell_read [Holds, e0],
    by cell_read [Holds, eQ], fun v hv ↦ absurd hv (by omega)⟩

end Kind

section Carve

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem ldPreBfs_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m)
    {a : Fin n → ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (rCell : Holds m 179 (segBase n 27))
    (pCells : ∀ v : Fin n, Holds m (segBase n 27 + v) (a v)) (ale : ∀ v, a v ≤ n)
    (aS : ∀ v, a v = n ↔ v ∈ S) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (.seq ldPre bfs74) σ := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  obtain ⟨bI, -, -, -, -⟩ := static74_bases n
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have hDb : bfsDist74 n = regionBase n .bfsWork + 16 + (n + 1) := rfl
  refine gseq hmem (by rfl) (ldPre_spec hS dir rCell pCells ale aS) ?_
  rintro m₁ k₁ ⟨marks, depth, f₁, c₁⟩ σ₁ hmem₁
  have dir₁ : Dir74 m₁ n ctx.Δ := dir.of_same (f₁.same fun x h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₁ := input.of_frame f₁ (by omega) (fun x h1 h2 ↦ by omega)
  have ready₁ := ready.of_same (f₁.same fun x h1 h2 ↦ by omega)
  have bound : ∀ v, carveMask S (S.min' hS) v ≤ 2 := fun v ↦ by
    unfold carveMask remMask
    split_ifs <;> omega
  rw [← hmem₁] at dir₁ input₁ ready₁ depth marks
  exact bfsCore_gen_of_input hpt (by omega) bound dir₁ input₁ ready₁ depth marks

public theorem ldRound_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {m₀ : Mem (wordWidth 96 n)} {i : ℕ} {σ : Store (wordWidth 96 n)}
    (dir : Dir74 m₀ n ctx.Δ) (input : InputAt m₀ (regionBase n .input) ctx.point)
    (inv : LdState ctx m₀ i σ.memory) (hi : i < canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (ldRoundBody bfs74) σ := by
  obtain ⟨-, h176, h177, h179, h190, pArr, bArr, ready₁, f₁⟩ := inv
  obtain ⟨hR, h28, bB, big, hn⟩ := ld_layout n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨bI, -, -, -, -⟩ := static74_bases n
  have hS := canonRem_nonempty ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) hi
  have dir₁ : Dir74 σ.memory n ctx.Δ := dir.of_same (f₁.same fun x h1 h2 ↦ by
    simp only [LdFrame, low74Dir, cstackBase] at h1 h2 ⊢; omega) (by unfold cstackBase; omega)
  have input₁ := input.of_frame f₁ (by omega) (fun x h1 h2 ↦ by simp only [LdFrame]; omega)
  unfold ldRoundBody
  exact GeneratesAt.seq (ldPreBfs_gen hpt rfl hS dir₁ input₁ ready₁ h179 pArr
    (lddP_le _ _ _ hi.le) (fun v ↦ lddP_eq_n_iff _ _ _ hi.le v))
    fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem ldd74Carve_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m)
    (hΔ : 24 * Nat.clog 2 (n + 2) ≤ ctx.Δ) (hΔn : ctx.Δ ≤ n) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (ldd74Carve bfs74) σ := by
  have running : ∀ g (m' : Mem (wordWidth 96 n)) (v : BitVec (wordWidth 96 n)),
      LdState ctx m g m' → m' (BitVec.ofNat _ 176) = some (.word v) → v ≠ 0 →
      g < canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) := by
    intro g m' v inv hv hz
    obtain ⟨hle, h176, -⟩ := inv
    by_contra hge
    have e : g = canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) := by omega
    rw [e, canonK_rem_empty, Finset.card_empty] at h176
    rw [h176] at hv
    exact hz (by rw [← Value.word.inj (Option.some.inj hv)]; rfl)
  unfold ldd74Carve
  refine gseq hmem (by rfl) (ldInit_spec dir ready) ?_
  rintro m₁ k₁ ⟨st₁, c₁⟩ σ₁ hmem₁
  refine whileGhost_gen (G := ℕ) (fun g m' ↦ LdState ctx m g m') ?_ ?_ (g := 0)
    (by rw [hmem₁]; exact st₁)
  · intro g m' v inv hv hz
    exact MemSpec.mono (ldRound_spec bfs74_core dir input hΔ hΔn inv (running g m' v inv hv hz))
      fun _ _ h ↦ ⟨g + 1, h.1⟩
  · intro g τ v inv hv hz
    exact ldRound_gen hpt dir input inv (running g τ.memory v inv hv hz)

end Carve

section Boundary

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem bdRowHead74_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m) {i : ℕ}
    (b : Fin n) (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (hi : i < n)
    (iCell : Holds m 176 i) (bCell : Holds m (regionBase n .staticData + stVec n 6 + i) b) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (bdRowHead74 bfs74) σ := by
  have hbfs := bfs74_seeds
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hS6 := static74_cell_lt (stVec_lt (n := n) (k := 6) (by norm_num) hi.le)
  unfold stVec at hS6
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  have dS := dB .staticData
  have bC : Holds m (regionBase n .staticData + 22 + 6 * n + i + 0) b := by
    rw [show regionBase n .staticData + 22 + 6 * n + i + 0 =
      regionBase n .staticData + stVec n 6 + i by unfold stVec; omega]
    exact bCell
  unfold bdRowHead74
  gstep addConstCell_spec (by vr_read dS)
  gstep bumpCell_spec (by vr_read) (by vr_read dN)
  gstep order74AddCells_spec (by vr_read) (by vr_read iCell)
  gstep derefWordCell_spec (p := regionBase n .staticData + 22 + 6 * n + i) (by vr_read)
    (by vr_read bC)
  gstep subCells_spec (by vr_read dN) (by vr_read dN)
  gstep subCells_spec (by vr_read dN) (by vr_read dN)
  gstep copyWordCell_spec (by vr_read dN)
  gstep addConstCell_spec (by vr_read dW)
  gstep subCells_spec (by vr_read) (by vr_read)

  refine gseq hmem (by rfl) (apSeedLoop_spec (Sd := regionBase n .bfsWork + 16) (si := (b : ℕ))
    b.isLt (by omega) (by omega) (by vr_val) (by vr_val) (by vr_val) (by vr_read)) ?_
  rintro m₄ k₄ ⟨marks, f₄, c₄⟩ σ₄ hmem
  have n4 : m₄ (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := by
    rw [f₄.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have w4 : m₄ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [f₄.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW

  gstep storeWordDeref_spec (p := regionBase n .bfsWork) n4 w4

  have fA : FrameOn (fun a ↦ (177 ≤ a ∧ a < 185) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) := by
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.trans ?_ (f₄.mono fun a h ↦ by omega)
    vr_frame
  have dir₅ : Dir74 (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) n
      ctx.Δ := dir.of_same (fA.same fun a h1 h2 ↦ by
        simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₅ := input.of_frame fA (by omega) (fun a h1 h2 ↦ by omega)
  have ready₅ : BfsReady74 ctx.point
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) :=
    hbfs.ready_frame ctx m _ ready
      (fA.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fA.same fun a h1 h2 ↦ by omega) (fA.same fun a h1 h2 ↦ by omega)
      (fA.same fun a h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
      (bfsDepth74 n) n := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
        (bfsSeed74 n + v) (if v ∈ ({b} : Finset (Fin n)) then 1 else 0) := by
    intro v
    have mv := marks v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hv : (v : ℕ) = b
    · have mem : v ∈ ({b} : Finset (Fin n)) := by simp [Fin.ext_iff, hv]
      have e1 : (if (v : ℕ) = b then 1 else 0) = 1 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e1] at mv
      exact mv
    · have mem : v ∉ ({b} : Finset (Fin n)) := by simp [Fin.ext_iff, hv]
      have e0 : (if (v : ℕ) = b then 1 else 0) = 0 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e0] at mv
      exact mv
  rw [← hmem] at dir₅ input₅ ready₅ depth seedCells

  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact bfsSeeds_gen_of_input hpt (by omega) dir₅ input₅ ready₅ depth {b} seedCells

public theorem bdIter74_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {r : ℕ} {σ : Store (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (valid : L.Valid ctx.point ctx.Δ) (lddAt : Ldd74StaticAt m L)
    (inv : BdLoop74Inv ctx L m (r + 1) σ.memory) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19)
      (.seq (bdRow74 bfs74) bfTail74) σ := by
  obtain ⟨hle, c188, c176, c189, c190, scr, rows, rdy, f⟩ := inv
  obtain ⟨i, hi⟩ : ∃ i, L.B - (r + 1) = i := ⟨_, rfl⟩
  rw [hi] at c176
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have q := quadratic_le_seg n
  have cap := static74Cells_le_seg n
  have bN := valid.B_le
  have e6 : stVec n 6 = 16 + 6 * (n + 1) := rfl
  have e11 : stVec n 11 = 16 + 11 * (n + 1) := rfl
  have e12 : stVec n 12 = 16 + 12 * (n + 1) := rfl
  have e13 : stVec n 13 = 16 + 13 * (n + 1) := rfl
  have eD : stD n = 16 + 44 * (n + 1) := rfl
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have eC : static74Cells n = stO n + n * (n + 1) := rfl
  have hiB : i < L.B := by omega
  have hin : i < n := by omega
  have pv : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have dir₁ : Dir74 σ.memory n ctx.Δ :=
    tbDir74_of_frame dir f (by omega) fun a h ↦ by unfold BdFinal74Frame; omega
  have input₁ : InputAt σ.memory (regionBase n .input) ctx.point :=
    input.of_frame f (by omega) fun a h1 h2 ↦ by unfold BdFinal74Frame; omega
  have bCell : Holds σ.memory (regionBase n .staticData + stVec n 6 + i) (L.bdAt ⟨i, hiB⟩) := by
    rw [Holds, f.read (by omega) (by unfold BdFinal74Frame; omega)]
    exact lddAt.bdList ⟨i, hiB⟩
  unfold bdRow74
  refine GeneratesAt.seq (GeneratesAt.seq (bdRowHead74_gen hpt rfl (L.bdAt ⟨i, hiB⟩) dir₁ input₁
    rdy hin c176 bCell) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂)
    fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem bdFinal74_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)}
    (hmem : σ.memory = m)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (valid : L.Valid ctx.point ctx.Δ)
    (lddAt : Ldd74StaticAt m L) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (bdFinal74 bfs74) σ := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have pv : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  unfold bdFinal74
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  refine gseq hmem (by rfl) (bfInit74_spec (B := L.B) (n := n) (S := regionBase n .staticData)
    (by omega) lddAt.bdCount dN dS) ?_
  rintro m₀ k₀ ⟨i0, e0, b0, p0, f0, -⟩ σ₀ hmem₀
  unfold bfLoop74
  refine whileCell_gen (Inv := BdLoop74Inv ctx L m)
    (fun r m' h ↦ ⟨h.2.1, by have := h.1; have := valid.B_le; omega⟩)
    (fun r m' h ↦ MemSpec.mono (bfLoopStep74 bfs74_core dir input valid lddAt h)
      fun _ _ h ↦ h.1)
    (fun r τ h ↦ bdIter74_gen hpt dir input valid lddAt h) (N := L.B) ?_
  rw [hmem₀]
  refine ⟨le_rfl, b0, by rw [Nat.sub_self]; exact i0,
    by rw [Nat.sub_self, bdMax74_zero]; exact e0, ?_, fun j hj ↦ by omega,
    fun i hi ↦ by omega, BfsReady74.of_frameOn ready f0 fun a h1 h2 ↦ by omega,
    f0.mono fun a h ↦ by unfold BdFinal74Frame; omega⟩
  have e : regionBase n .staticData + stVec n 12 = regionBase n .staticData + 16 + 12 * (n + 1) :=
    by unfold stVec; ring
  rw [e]
  exact p0

end Boundary

section Main

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem six_mem_leaves : ((6 : ℚ) : ℝ) ∈ realLeaves C₀ (wordWidth 96 n) point :=
  rat_mem_leaves (q := 6) (by unfold BaseNPTarget.constants15_8; norm_num)

public theorem geomKind74_gen_word {Δ : ℕ} {σ : Store (wordWidth 96 n)}
    (dir : Dir74 σ.memory n Δ)
    (input : InputAt σ.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 9) (geomKind74 128) σ := by
  obtain ⟨dn, -, -, -, db⟩ := dir
  have low := low_le_seg n
  have sfit := static74_fits n
  obtain ⟨hin, -, hst, hbw, -⟩ := static74_bases n
  have cell := static74_cell_lt (stVec_lt (n := n) (k := 0) (i := n) (by omega) le_rfl)
  have h16 : stVec n 0 = 16 := by unfold stVec; omega
  refine geomKind74_gen (by norm_num) ?_ ?_ ?_ dn (db .input) (db .staticData) input
    (fun v ↦ half_adm v) (two_mem_leaves' _) six_mem_leaves
  · omega
  · omega
  · omega

public theorem connected_of_total74_normal {Δ : ℕ} {σ : Store (wordWidth 96 n)} (hn : 0 < n)
    (dir : Dir74 σ.memory n Δ)
    (input : InputAt σ.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) σ.memory)
    {tape : BitTape} {c k c₁ : ℕ} {σ₁ : Store (wordWidth 96 n)}
    (run : Exec tape (total74 bfs74) σ c k (.normal σ₁ c₁)) :
    (UDG.Spec.unitDiskGraph point).Connected := by
  by_contra disc
  obtain ⟨k', ret, -⟩ := total74_exactDiameter bfs74_seeds hn point 0 Δ dir input ready disc
    tape c σ rfl
  cases (run.deterministic ret).2

public theorem produce74_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point produce74 σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) produce74 σ := by
  have e := h.produce_inv
  have hn : 0 < n := p38t_main_pos e.main
  have hΔ := p38t_main_clog_le e.main
  have hΔn := p38Delta_le_self n
  have dir : Dir74 σ.memory n (p38Delta n) := e.setup.dir
  obtain ⟨bI, bS, bB, h27, low, -, fit, -, h44⟩ := p74_layout n
  have off : ∀ i, (192 ≤ i ∧ i < 197) ∨ (224 ≤ i ∧ i < 256) → ¬ Produce74Frame n i := by
    intro i hi
    unfold Produce74Frame
    omega

  have front : GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) produce74Front σ := by
    unfold produce74Front
    refine GeneratesAt.seq (total74_gen (ctx := Section74Context.ofInput point 0 (p38Delta n))
      rfl hn rfl dir e.input e.ready) ?_
    intro tape c k σ₁ c₁ run
    have conn := connected_of_total74_normal hn dir e.input e.ready run
    obtain ⟨-, -, f₁, -⟩ := MemSpec.reached (total74_ofInput_connected_spec bfs74_seeds hn point 0
      (p38Delta n) dir e.input e.ready conn) run
    have f₁' : FrameOn (Produce74Frame n) σ.memory σ₁.memory := f₁.mono (totalFrame74_sub n)
    exact GeneratesAt.mono (Adm.mono _ (by norm_num))
      (geomKind74_gen_word (tbDir74_of_frame dir f₁' (by omega) off) (e.input.of_produceFrame f₁'))
  unfold produce74
  refine GeneratesAt.seq front ?_

  intro tape c k σ₁ c₁ run
  have conn : (UDG.Spec.unitDiskGraph point).Connected := by
    have run' := run
    unfold produce74Front at run'
    cases run' with
    | seqNormal r₁ _ => exact connected_of_total74_normal hn dir e.input e.ready r₁
  obtain ⟨-, ready₁, f₁, -⟩ :=
    MemSpec.reached (ImproveAudit.produce74Front_spec_dir point dir e.input e.ready hn conn) run
  have setup₁ := BeyondImp038Stage.setupDir38_of_produceFrame e.setup.toSetupDir38 f₁
  have input₁ := e.input.of_produceFrame f₁
  have conn₀ : (Section74Context.ofInput point 0 (p38Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  refine gseqG rfl ?_ (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p38Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  · unfold produce74Ldd
    exact GeneratesAt.seq (ldd74Carve_gen (ctx := Section74Context.ofInput point 0 (p38Delta n))
      rfl rfl setup₁.dir input₁ ready₁ hΔ hΔn)
      fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  · rintro m₂ k₂ ⟨L, valid, -, st, -, ready₂, dir₂, input₂, -, -, -⟩ σ₂ hmem₂
    exact bdFinal74_gen (ctx := Section74Context.ofInput point 0 (p38Delta n)) rfl hmem₂ dir₂
      input₂ ready₂ valid st

end Main

#print axioms totalScan74_gen
#print axioms total74_gen
#print axioms kindCell74_gen
#print axioms kindBody_gen
#print axioms geomKind74_gen
#print axioms ldPreBfs_gen
#print axioms ldRound_gen
#print axioms ldd74Carve_gen
#print axioms bdRowHead74_gen
#print axioms bdIter74_gen
#print axioms bdFinal74_gen
#print axioms six_mem_leaves
#print axioms geomKind74_gen_word
#print axioms connected_of_total74_normal
#print axioms produce74_generatesAt

end UDG.Ram.BaseNPProduce
