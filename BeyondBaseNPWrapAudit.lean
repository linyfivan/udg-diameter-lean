module

public import BeyondBaseNPBfsAudit
public import SmallN74AllPairsAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPWrap

open UDG.Ram BaseNPLift BaseNPMergeSafe BaseNPSetupKeys BaseNPBfs BaseNPGeomClass
  BaselineAudit BeyondImp038Param Set

section Bridges

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem bfsCore_gen_of_input {ctx : Section74Context n} {mask : Fin n → ℕ} {k : ℕ}
    {σ : Store (wordWidth 96 n)}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    (hk : k < 2 ^ wordWidth 96 n) (bound : ∀ v, mask v ≤ 2)
    (dir : Dir74 σ.memory n ctx.Δ) (inp : InputAt σ.memory (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point σ.memory) (depth : Holds σ.memory (bfsDepth74 n) k)
    (marks : ∀ v : Fin n, Holds σ.memory (bfsSeed74 n + v) (mask v)) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) bfs74 σ := by
  rw [hpt] at inp ready
  exact bfsEntryAtD_generatesAt (Δ := ctx.Δ) ⟨hk, bound, dir, inp, ready, depth, marks⟩

public theorem bfsSeeds_gen_of_input {ctx : Section74Context n} {k : ℕ}
    {σ : Store (wordWidth 96 n)}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    (hk : k < 2 ^ wordWidth 96 n)
    (dir : Dir74 σ.memory n ctx.Δ) (inp : InputAt σ.memory (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point σ.memory) (depth : Holds σ.memory (bfsDepth74 n) k)
    (seeds : Finset (Fin n))
    (marks : ∀ v : Fin n, Holds σ.memory (bfsSeed74 n + v) (if v ∈ seeds then 1 else 0)) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) bfs74 σ :=
  bfsCore_gen_of_input hpt hk (fun v ↦ by split <;> omega) dir inp ready depth marks

end Bridges

section AllPairs

variable {n : ℕ} {point : UDG.Spec.Input n}

public theorem apSourceBody_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {m₀ m₁ : Mem (wordWidth 96 n)} {i : ℕ} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m₁)
    (dir : Dir74 m₀ n ctx.Δ) (input : InputAt m₀ (regionBase n .input) ctx.point)
    (inv : ApState (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx m₀ (i + 1) m₁) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (apSourceBody bfs74) σ := by
  have hbfs := bfs74_seeds
  obtain ⟨hle, h176, h177, h178, h179, ready₁, f₁⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hsi : n - (i + 1) < n := by omega
  have dir₁ : Dir74 m₁ n ctx.Δ := dir.of_same (f₁.same fun a h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  obtain ⟨dN, -, -, -, dB⟩ := dir₁
  have dW := dB .bfsWork
  unfold apSourceBody
  gstep copyWordCell_spec (by vr_read dN)
  gstep addConstCell_spec (by vr_read dW)
  gstep subCells_spec (by vr_read) (by vr_read)

  refine gseq hmem (by rfl) (apSeedLoop_spec (Sd := regionBase n .bfsWork + 16)
    (si := n - (i + 1)) hsi (by omega) (by omega) (by vr_val) (by vr_val) (by vr_val)
    (by vr_read h177)) ?_
  rintro m₄ k₄ ⟨marks, f₄, c₄⟩ σ₄ hmem
  have n4 : m₄ (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := by
    rw [f₄.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have w4 : m₄ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [f₄.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW

  gstep storeWordDeref_spec (p := regionBase n .bfsWork) n4 w4

  have fA : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + 16 + n)) m₁
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) := by
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.trans ?_ (f₄.mono fun a h ↦ by omega)
    vr_frame
  have fW5 := f₁.trans (fA.mono fun a h ↦ by omega)
  have dir₅ : Dir74 (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) n
      ctx.Δ := dir.of_same (fW5.same fun a h1 h2 ↦ by
        simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₅ := input.of_frame fW5 (by omega) (fun a h1 h2 ↦ by omega)
  have ready₅ : BfsReady74 ctx.point
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) :=
    hbfs.ready_frame ctx m₁ _ ready₁
      (fA.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fA.same fun a h1 h2 ↦ by omega) (fA.same fun a h1 h2 ↦ by omega)
      (fA.same fun a h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
      (bfsDepth74 n) n := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  let s : Fin n := ⟨n - (i + 1), hsi⟩
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
        (bfsSeed74 n + v) (if v ∈ ({s} : Finset (Fin n)) then 1 else 0) := by
    intro v
    have mv := marks v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hv : (v : ℕ) = n - (i + 1)
    · have mem : v ∈ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e1 : (if (v : ℕ) = n - (i + 1) then 1 else 0) = 1 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e1] at mv
      exact mv
    · have mem : v ∉ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e0 : (if (v : ℕ) = n - (i + 1) then 1 else 0) = 0 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e0] at mv
      exact mv
  rw [← hmem] at dir₅ input₅ ready₅ depth seedCells

  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact bfsSeeds_gen_of_input hpt (by omega) dir₅ input₅ ready₅ depth {s} seedCells

public theorem allPairsScan74_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (allPairsScan74 bfs74) σ := by
  have hbfs := bfs74_seeds
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have hN : dir74N = 193 := rfl
  have dN := dir.1
  unfold allPairsScan74
  gstep copyWordCell_spec dN
  gstep subCells_spec (by vr_read) (by vr_read)
  gstep subCells_spec (by vr_read) (by vr_read)
  gstep subCells_spec (by vr_read) (by vr_read)
  refine whileCell_gen (Inv := ApState (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx m)
    (fun r m' h ↦ ⟨h.2.1, by have := h.1; omega⟩)
    (fun r m' h ↦ MemSpec.mono (apSourceBody_spec hbfs dir input h) fun _ _ h ↦ h.1)
    (fun r τ h ↦ apSourceBody_gen hpt rfl dir input h) (N := n) ?_
  rw [hmem]
  refine ⟨le_rfl, by vr_read, by vr_val, ?_, ?_,
    hbfs.ready_update (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready
      (by omega)) (by omega)) (by omega)) (by omega), by vr_frame⟩
  · rw [Nat.sub_self, apMax_zero]
    vr_val
  · rw [Nat.sub_self, apFlag_zero]
    simp (disch := omega) only [cellUpdate_same]
    rfl

public theorem allPairs74_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point (allPairs74 bfs74) σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (allPairs74 bfs74) σ := by
  have e := h.pairs_inv
  unfold allPairs74
  exact GeneratesAt.seq
    (allPairsScan74_gen (ctx := Section74Context.ofInput point 0 (p38Delta n)) rfl rfl
      e.setup.dir e.input e.ready)
    fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

end AllPairs

section Seed

variable {w : ℕ} {L : Set ℝ}

public theorem nearCell_gen {e ptr cx dst p : ℕ} {xv yv xc yc : ℝ} {σ : Store w}
    (ptrCell : σ.memory (BitVec.ofNat w ptr) = some (.word (BitVec.ofNat w p)))
    (xvCell : σ.memory (BitVec.ofNat w p) = some (.real xv))
    (yvCell : σ.memory (BitVec.ofNat w (p + 1)) = some (.real yv))
    (xcCell : σ.memory (BitVec.ofNat w cx) = some (.real xc))
    (ycCell : σ.memory (BitVec.ofNat w (cx + 1)) = some (.real yc))
    (hxv : xv ∈ Adm L e) (hyv : yv ∈ Adm L e) (hxc : xc ∈ Adm L e) (hyc : yc ∈ Adm L e)
    (one : ((1 : ℚ) : ℝ) ∈ Adm L (e + 3)) :
    GeneratesAt (Adm L (e + 3)) (nearCell ptr cx dst) σ := by
  have yvCell' : σ.memory (BitVec.ofNat w p + BitVec.ofNat w 1) = some (.real yv) := by
    rw [BitVec.ofNat_add_ofNat]
    exact yvCell
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold nearCell loadRankArcControl storeRankArcControl
  repeat' gs2
  all_goals trivial

def SeedGI (n C I K0 Sd : ℕ) (m : Mem w) (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ n ∧ m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w i)) ∧
    m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (I + 1 + 2 * (n - i)))) ∧
    m' (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w (K0 + (n - i)))) ∧
    m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (Sd + (n - i)))) ∧
    FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m'

public theorem seedLoop_gen {n C I K0 Sd c lo hi e : ℕ} {m : Mem w} {σ : Store w}
    (hmem : σ.memory = m) {point : Fin n → ℝ × ℝ} {kind : Fin n → ℕ} {nbr : Bool} (hc : c < n)
    (ctrlI : C + 19 ≤ I) (inK : I + 2 * n + 1 ≤ K0) (kS : K0 + n ≤ Sd) (fit : Sd + n < 2 ^ w)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (kindFit : ∀ v, kind v < 2 ^ w)
    (input : InputAt m I point)
    (kindCells : ∀ v : Fin n,
      m (BitVec.ofNat w (K0 + v)) = some (.word (BitVec.ofNat w (kind v))))
    (nbrCell : m (BitVec.ofNat w (C + 3)) = some (.word (bitWord w nbr)))
    (loCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w lo)))
    (hiCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w hi)))
    (cxCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (I + 1 + 2 * c))))
    (xcCell : m (BitVec.ofNat w (C + 10)) = some (.real (point ⟨c, hc⟩).1))
    (ycCell : m (BitVec.ofNat w (C + 11)) = some (.real (point ⟨c, hc⟩).2))
    (cntCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w n)))
    (xpCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (I + 1))))
    (kpCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w K0)))
    (spCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Sd)))
    (hpt : ∀ v, (point v).1 ∈ Adm L e ∧ (point v).2 ∈ Adm L e)
    (one : ((1 : ℚ) : ℝ) ∈ Adm L (e + 3)) :
    GeneratesAt (Adm L (e + 3)) (seedLoop C) σ := by
  have step : ∀ i m', SeedGI n C I K0 Sd m (i + 1) m' →
      MemSpec (seedBody C) m' (fun _ m'' ↦ SeedGI n C I K0 Sd m i m'') := by
    rintro i m₁ ⟨hle, hcnt, hxp, hkp, hsp, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    have rx : m₁ (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) = some (.real (point v).1) := by
      rw [f.read (by omega) (by omega)]
      exact input.x_cell v
    have ry : m₁ (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
        some (.real (point v).2) := by
      rw [f.read (by omega) (by omega)]
      exact input.y_cell v
    have rk : m₁ (BitVec.ofNat w (K0 + (n - (i + 1)))) =
        some (.word (BitVec.ofNat w (kind v))) := by
      rw [f.read (by omega) (by omega)]
      exact kindCells v
    have r3 : m₁ (BitVec.ofNat w (C + 3)) = some (.word (bitWord w nbr)) := by
      rw [f.read (by omega) (by omega)]; exact nbrCell
    have r4 : m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w lo)) := by
      rw [f.read (by omega) (by omega)]; exact loCell
    have r5 : m₁ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w hi)) := by
      rw [f.read (by omega) (by omega)]; exact hiCell
    have r8 : m₁ (BitVec.ofNat w (C + 8)) =
        some (.word (BitVec.ofNat w (I + 1 + 2 * c))) := by
      rw [f.read (by omega) (by omega)]; exact cxCell
    have r10 : m₁ (BitVec.ofNat w (C + 10)) = some (.real (point ⟨c, hc⟩).1) := by
      rw [f.read (by omega) (by omega)]; exact xcCell
    have r11 : m₁ (BitVec.ofNat w (C + 11)) = some (.real (point ⟨c, hc⟩).2) := by
      rw [f.read (by omega) (by omega)]; exact ycCell
    unfold seedBody
    mstep nearCell_spec hxp rx ry r10 r11
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ nbr)
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by cell_read)
      (evalWordBinary_eq_ofNat (w := w) (a := I + 1 + 2 * (n - (i + 1))) (b := I + 1 + 2 * c)
        (by omega) (by omega))
    mstep wordOpCell_spec (op := .or) (by cell_read) (by cell_read)
      (evalWordBinary_or_bitWord w _ _)
    mstep derefWordCell_spec (p := K0 + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep wordOpCell_spec (op := .le) (by cell_read) (by cell_read)
      (evalWordBinary_le_ofNat (w := w) (a := lo) (b := kind v) loFit (kindFit v))
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := kind v) (b := hi) (kindFit v) hiFit)
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep storeWordDeref_spec (p := Sd + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨by omega, by cell_read, ?_, ?_, ?_, ?_⟩
    · cell_read [show I + 1 + 2 * (n - (i + 1)) + 2 = I + 1 + 2 * (n - i) by omega]
    · cell_read [show K0 + (n - (i + 1)) + 1 = K0 + (n - i) by omega]
    · cell_read [show Sd + (n - (i + 1)) + 1 = Sd + (n - i) by omega]
    · vr_frame
  have gen : ∀ i (τ : Store w), SeedGI n C I K0 Sd m (i + 1) τ.memory →
      GeneratesAt (Adm L (e + 3)) (seedBody C) τ := by
    rintro i τ ⟨hle, hcnt, hxp, hkp, hsp, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    have rx : τ.memory (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
        some (.real (point v).1) := by
      rw [f.read (by omega) (by omega)]
      exact input.x_cell v
    have ry : τ.memory (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
        some (.real (point v).2) := by
      rw [f.read (by omega) (by omega)]
      exact input.y_cell v
    have r10 : τ.memory (BitVec.ofNat w (C + 10)) = some (.real (point ⟨c, hc⟩).1) := by
      rw [f.read (by omega) (by omega)]; exact xcCell
    have r11 : τ.memory (BitVec.ofNat w (C + 10 + 1)) = some (.real (point ⟨c, hc⟩).2) := by
      rw [f.read (by omega) (by omega)]; exact ycCell
    unfold seedBody
    exact GeneratesAt.seq (nearCell_gen hxp rx ry r10 r11 (hpt v).1 (hpt v).2 (hpt _).1
      (hpt _).2 one) fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁
  unfold seedLoop
  refine whileCell_gen (Inv := SeedGI n C I K0 Sd m) (fun i m' h ↦ ⟨h.2.1, by have := h.1; omega⟩)
    step gen (N := n) ?_
  rw [hmem]
  exact ⟨le_rfl, cntCell, by simpa using xpCell, by simpa using kpCell, by simpa using spCell,
    FrameOn.refl _ _⟩

public theorem seedLoop_gseq {A : Set ℝ} {d : Stmt} {n C I K0 Sd c lo hi e : ℕ} {m : Mem w}
    {σ : Store w} (hmem : σ.memory = m) {point : Fin n → ℝ × ℝ} {kind : Fin n → ℕ}
    {nbr : Bool} (hc : c < n)
    (ctrlI : C + 19 ≤ I) (inK : I + 2 * n + 1 ≤ K0) (kS : K0 + n ≤ Sd) (fit : Sd + n < 2 ^ w)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (kindFit : ∀ v, kind v < 2 ^ w)
    (input : InputAt m I point)
    (kindCells : ∀ v : Fin n,
      m (BitVec.ofNat w (K0 + v)) = some (.word (BitVec.ofNat w (kind v))))
    (nbrCell : m (BitVec.ofNat w (C + 3)) = some (.word (bitWord w nbr)))
    (loCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w lo)))
    (hiCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w hi)))
    (cxCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (I + 1 + 2 * c))))
    (xcCell : m (BitVec.ofNat w (C + 10)) = some (.real (point ⟨c, hc⟩).1))
    (ycCell : m (BitVec.ofNat w (C + 11)) = some (.real (point ⟨c, hc⟩).2))
    (cntCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w n)))
    (xpCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (I + 1))))
    (kpCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w K0)))
    (spCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Sd)))
    (hpt : ∀ v, (point v).1 ∈ Adm L e ∧ (point v).2 ∈ Adm L e)
    (one : ((1 : ℚ) : ℝ) ∈ Adm L (e + 3)) (sub : Adm L (e + 3) ⊆ A)
    (hd : ∀ m' k, ((∀ v : Fin n, m' (BitVec.ofNat w (Sd + v)) =
        some (.word (bitWord w (seedBit point kind nbr lo hi ⟨c, hc⟩ v)))) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m' ∧
      k ≤ 110 * n + 3) → ∀ σ' : Store w, σ'.memory = m' → GeneratesAt A d σ') :
    GeneratesAt A (.seq (seedLoop C) d) σ :=
  gseqG hmem (GeneratesAt.mono sub (seedLoop_gen hmem hc ctrlI inK kS fit loFit hiFit kindFit
    input kindCells nbrCell loCell hiCell cxCell xcCell ycCell cntCell xpCell kpCell spCell hpt
    one))
    (seedLoop_spec hc ctrlI inK kS fit loFit hiFit kindFit input kindCells nbrCell loCell hiCell
      cxCell xcCell ycCell cntCell xpCell kpCell spCell) hd

end Seed

section Row

variable {n : ℕ} {point : UDG.Spec.Input n}

theorem one_adm (pt : UDG.Spec.Input n) (d : ℕ) : ((1 : ℚ) : ℝ) ∈ Adm (leaves pt) d := by
  have e1 : ((1 : ℚ) : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
  rw [e1]
  exact adm_leaf (m := 0) (int_mem_leaves (by norm_num) (by norm_num)) (by omega)

public theorem rowReport_gen {ctx : Section74Context n}
    (hpt : ctx.point = fun v ↦ halfCoordinates (point v))
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)}
    (hmem : σ.memory = m) {C P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (cxCell : Holds m (C + 8) (regionBase n .input + 1 + 2 * c)) (rcCell : Holds m (C + 9) r) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (rowReport bfs74 C) σ := by
  have hbfs := bfs74_seeds
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have seg256 := segments_fit n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dI := dB .input
  have dS := dB .staticData
  have dW := dB .bfsWork
  have hdI : dir74Base .input = 225 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hN : dir74N = 193 := rfl
  have xc0 := st.input.x_cell c
  have yc0 := st.input.y_cell c
  have hc := c.isLt
  have depthPt : ∀ v, (ctx.point v).1 ∈ Adm (leaves point) 1 ∧
      (ctx.point v).2 ∈ Adm (leaves point) 1 := fun v ↦ by
    rw [hpt]
    exact half_adm v
  unfold rowReport
  gstep derefRealCell_spec (p := regionBase n .input + 1 + 2 * c) cxCell
    (by rw [Nat.add_zero]; exact xc0)
  gstep derefRealCell_spec (p := regionBase n .input + 1 + 2 * c) (by vr_read cxCell)
    (by vr_read yc0)
  gstep copyWordCell_spec (by vr_read dN)
  gstep addConstCell_spec (by vr_read dI)
  gstep addConstCell_spec (by vr_read dS)
  gstep addConstCell_spec (by vr_read dW)

  have kind0 : ∀ v : Fin n, m (BitVec.ofNat _ (regionBase n .staticData + 16 + v)) =
      some (.word (BitVec.ofNat _ (ctx.kind v))) := fun v ↦ by
    have := st.kind v
    rwa [stVec_zero] at this
  refine seedLoop_gseq (L := leaves point) (e := 1) (point := ctx.point) (kind := ctx.kind)
    (nbr := nbr) (K0 := regionBase n .staticData + 16) (Sd := regionBase n .bfsWork + 16) hmem
    c.isLt (by omega) (by omega) (by omega) (by omega) loFit hiFit
    (fun v ↦ by have := ctx.cover v; rw [st.sigma_eq] at this; omega)
    (st.input.of_frame (W := fun i ↦ C + 10 ≤ i ∧ i < C + 16) (by vr_frame) (by omega)
      (fun i h1 h2 ↦ by omega))
    (fun v ↦ by vr_read kind0 v)
    (by vr_read nbrCell) (by vr_read loCell) (by vr_read hiCell) (by vr_read cxCell) (by vr_read)
    (by vr_read)
    (by vr_read) (by vr_read) (by vr_read) (by vr_read) depthPt (one_adm point 4)
    (Adm.mono _ (by norm_num)) ?_
  rintro m₇ k₇ ⟨seeds, f₇, c₇⟩ σ₇ hmem
  have fA : FrameOn (fun i ↦ (C + 10 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork + 16 ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m m₇ := by
    refine FrameOn.trans ?_ (f₇.mono fun i h ↦ by omega)
    vr_frame
  have k7 : m₇ (BitVec.ofNat _ (C + 2)) = some (.word (BitVec.ofNat _ k)) := by
    rw [fA.read (by omega) (by omega)]; exact kCell
  have w7 : m₇ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [fA.read (by omega) (by omega)]; exact dW

  gstep storeWordDeref_spec (p := regionBase n .bfsWork) k7 w7

  have fB : FrameOn (fun i ↦ (C + 10 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k))) :=
    (fA.mono fun i h ↦ by omega).update (by omega) (by omega)
  have st₈ := st.of_same (by omega) (fB.same fun i h1 h2 ↦ by
      simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
    (fB.same fun i h1 h2 ↦ by omega) (fB.same fun i h1 h2 ↦ by omega)
  have ready₈ : BfsReady74 ctx.point
      (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k))) :=
    hbfs.ready_frame ctx m _ ready
      (fB.same fun i h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fB.same fun i h1 h2 ↦ by omega) (fB.same fun i h1 h2 ↦ by omega)
      (fB.same fun i h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
      (bfsDepth74 n) k := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
        (bfsSeed74 n + v)
        (if v ∈ seedSet ctx.point ctx.kind nbr lo hi c then 1 else 0) := by
    intro v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega), seeds v, bitWord_eq_ofNat_ite]
    simp [seedSet]
  have dir₈ := st₈.dirs.dir
  have inp₈ := st₈.input
  rw [← hmem] at dir₈ inp₈ ready₈ depth seedCells

  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact bfsSeeds_gen_of_input hpt hk dir₈ inp₈ ready₈ depth _ seedCells

public theorem rowReport_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point (rowReport bfs74 128) σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) (rowReport bfs74 128) σ := by
  obtain ⟨L, c, P, r, k, lo, hi, nbr, E⟩ := h.row_inv
  exact rowReport_gen (main38Ctx_policy_check point L).2.1 rfl c E.st E.ready (by norm_num)
    (by norm_num) E.rowsLo E.rowsFit E.hk E.loFit E.hiFit E.wpCell E.kCell E.nbrCell E.loCell
    E.hiCell E.cxCell E.rcCell

end Row

#print axioms bfsCore_gen_of_input
#print axioms bfsSeeds_gen_of_input
#print axioms apSourceBody_gen
#print axioms allPairsScan74_gen
#print axioms allPairs74_generatesAt
#print axioms nearCell_gen
#print axioms seedLoop_gen
#print axioms seedLoop_gseq
#print axioms rowReport_gen
#print axioms rowReport_generatesAt

end UDG.Ram.BaseNPWrap
