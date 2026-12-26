module

public import BeyondBaseNPSetupKeysAudit
public import BeyondBaseNPOwnEnvAudit
public import BeyondBaseNPGeomClassAudit
public import Bfs74SeedsAudit
public import SavedArcFieldRamAudit
public import ArcFieldDescriptorQueryRamAudit
import all Bfs74SeedsAudit
import all Bfs74CellAudit
import all IndexedLowerArcRamAudit
import all ArcEndpointSearchRamAudit
import all BeyondBaseNPGeomClassAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPBfs

open UDG.Ram BaseNPLift BaseNPEnvelope BaseNPMergeSafe BaseNPSetupKeys BaseNPOwnEnv
  BaseNPGeomClass BaselineAudit Set

section Query

variable {w : ℕ} {L : Set ℝ} {d : ℕ}

public theorem savedField_gen {header centerBase endBase : ℕ} {R lo hi x : ℝ} {f : ℝ → ℝ}
    {σ : Store w} (pieces : List (ℝ × (ℝ × ℝ)))
    (valid : arcEndListValid (representsLowerHeight R f) lo hi pieces)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (endpoints : RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length σ.memory)
    (centers : RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1)
      (fun i ↦ (pieces.get i).2.2) σ.memory)
    (metadata : SavedArcFieldHeader header centerBase R σ.memory)
    (regs : RealCutRegisters σ 0 pieces.length x endBase)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d)
    (hc : ∀ q ∈ pieces, q.2.1 ∈ Adm L d ∧ q.2.2 ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (evaluateSavedArcField header) σ := by
  obtain ⟨rank, p, rankFit, atRank, -, -, comparison⟩ :=
    arcEndLookup_index (representsLowerHeight R f) pieces valid positive point
  have cutEq : (prefixCut (fun j ↦ decide (arcSavedEndpoint pieces j < x)) 0
      pieces.length).1 = rank :=
    prefixCut_eq _ 0 pieces.length rank (Nat.zero_le _) (by simpa using rankFit.le)
      (fun j _ hi ↦ by
        rw [decide_eq_decide]
        exact comparison j (by simpa using hi))
  have capacity := centers.capacity
  have endCap := endpoints.capacity
  unfold evaluateSavedArcField
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨k', out, run', searchRegs, -, searchMemory, -⟩ :=
    realCutSearch_exec (tape := tape) (cursor := c) endpoints regs (by simp) (by omega) (by omega)
  obtain rfl := exec_det run' run
  rw [cutEq] at searchRegs
  have q2 := searchRegs.queryReg
  refine GeneratesAt.seq ?_ fun tape₂ c₂ k₂ σ₂ c₂' run₂ ↦ ?_
  · refine GT.gen (Q := fun _ ↦ True) ?_
    unfold prepareSavedArcField
    repeat' gs
    all_goals trivial
  obtain ⟨ready, setup, inRadius, inQuery, pointer, index, setupMemory⟩ :=
    prepareSavedArcField_exec (tape := tape₂) (cursor := c₂) (searchMemory ▸ metadata) searchRegs
  obtain rfl := exec_det setup run₂
  have centers' : RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1)
      (fun i ↦ (pieces.get i).2.2) ready.memory := by
    rw [setupMemory, searchMemory]; exact centers
  unfold evaluateIndexedLowerArc
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) _) fun tape₃ c₃ k₃ σ₃ c₃' run₃ ↦ ?_
  obtain ⟨loaded, read, r0, r1, cx, cy, -⟩ :=
    loadLowerArcCenter_exec (tape := tape₃) (cursor := c₃) ⟨rank, rankFit⟩ centers' pointer index
  obtain rfl := exec_det read run₃
  have h0 : loaded.reg 0 = some (.real R) := r0.trans inRadius
  have h1 : loaded.reg 1 = some (.real x) := r1.trans inQuery
  obtain ⟨ha, hb⟩ := hc _ (List.get_mem pieces ⟨rank, rankFit⟩)
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold evaluateLowerArc
  refine GT.cons (GT.prim (Next.sub h1 cx (by adm) ?_))
  repeat' gs
  all_goals trivial

public theorem descQuery_gen {header xSlot ySlot descriptor centerBase endBase : ℕ}
    {R lo hi x : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w}
    (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (layout : ArcFieldDescriptorMemory descriptor (arcFieldPieceCount field) endBase centerBase
      σ.memory)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w descriptor)))
    (headerFits : header + 1 < 2 ^ w) (xFits : xSlot < 2 ^ w)
    (xCell : σ.memory (BitVec.ofNat w xSlot) = some (.real x))
    (radius : σ.memory (BitVec.ofNat w header) = some (.real R))
    (endFresh : header + 1 ∉ Ico endBase (endBase + arcFieldPieceCount field))
    (centerFresh : header + 1 ∉ Ico centerBase (centerBase + 2 * arcFieldPieceCount field))
    (arrays : match field with
      | none => True
      | some pieces =>
        RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length σ.memory ∧
        RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2)
          σ.memory)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d)
    (hc : ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L d ∧ q.2.2 ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (queryArcFieldAtDescriptor header xSlot ySlot) σ := by
  unfold queryArcFieldAtDescriptor
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k prepared c₁ run ↦ ?_
  obtain ⟨prepared', prep, -, regs, -, written⟩ :=
    prepareArcFieldDescriptor_steps (tape := tape) (cursor := c) layout pointer xFits xCell
      headerFits
  obtain rfl := exec_det run prep
  unfold queryOptionalArcField
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  unfold evaluateOptionalArcField
  refine GeneratesAt.ite (fun _ ↦ GeneratesAt.of_noNew (by rfl) _) fun v hv nz ↦ ?_
  have preserved (address : ℕ) (fits : address < 2 ^ w) (fresh : address ≠ header + 1) :
      prepared.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address) := by
    rw [written]
    dsimp only
    rw [ite_eq_right]
    intro equality
    apply fresh
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt headerFits]
      using congrArg BitVec.toNat equality
  cases field with
  | none =>
    rw [regs.length] at hv
    simp only [arcFieldPieceCount, Option.map_none, Option.getD_none, Option.some.injEq,
      Value.word.injEq] at hv
    exact (nz (by rw [← hv]; rfl)).elim
  | some pieces =>
    obtain ⟨height, -, valid, -⟩ := represents
    obtain ⟨ends, centers⟩ := arrays
    have endCapacity := ends.capacity
    have centerCapacity := centers.capacity
    simp only [arcFieldPieceCount, Option.map_some, Option.getD_some] at endFresh centerFresh regs
    have outsideEnds (address : ℕ) (lower : endBase ≤ address)
        (upper : address < endBase + pieces.length) : address ≠ header + 1 := by
      rintro rfl
      exact endFresh ⟨lower, upper⟩
    have outsideCenters (address : ℕ) (lower : centerBase ≤ address)
        (upper : address < centerBase + 2 * pieces.length) : address ≠ header + 1 := by
      rintro rfl
      exact centerFresh ⟨lower, upper⟩
    refine savedField_gen pieces valid positive point ⟨endCapacity, ?_⟩
      ⟨centerCapacity, ?_, ?_⟩ ⟨headerFits, ?_, ?_⟩ regs hx hR zero (hc pieces rfl)
    · intro i hi
      rw [preserved _ (by omega) (outsideEnds _ (by omega) (by omega))]
      exact ends.cells i hi
    · intro i
      have hi := i.isLt
      rw [preserved _ (by omega) (outsideCenters _ (by omega) (by omega))]
      exact centers.xCells i
    · intro i
      have hi := i.isLt
      rw [preserved _ (by omega) (outsideCenters _ (by omega) (by omega))]
      exact centers.yCells i
    · rwa [preserved _ (by omega) (by omega)]
    · simp [written]

public theorem bq74Query_gen {H xS yS pS bS p e : ℕ} {R lo hi x : ℝ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {σ : Store w}
    (packed : RankArcPackedFieldMemory p e (e + arcFieldPieceCount field) field σ.memory)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (point : x ∈ Icc lo hi) (pCell : Holds σ.memory pS p)
    (xCell : σ.memory (BitVec.ofNat w xS) = some (.real x))
    (rCell : σ.memory (BitVec.ofNat w H) = some (.real R))
    (dataAbove : H + 1 < e) (headerFits : H + 1 < 2 ^ w) (xFits : xS < 2 ^ w)
    (pFits : pS < 2 ^ w)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d)
    (hc : ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L d ∧ q.2.2 ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (bq74Query H xS yS pS bS) σ := by
  unfold bq74Query
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨hmem, hreg⟩ := lrac_inv run
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  refine descQuery_gen field represents positive point (by rw [hmem]; exact packed.descriptorCells)
    (by rw [hreg]; exact pCell) headerFits xFits (by rw [hmem]; exact xCell)
    (by rw [hmem]; exact rCell) (by simp only [Set.mem_Ico]; omega)
    (by simp only [Set.mem_Ico]; omega) (by rw [hmem]; cases field <;> exact packed.arrays)
    hx hR zero hc

end Query

section Leaf

variable {w : ℕ} {L : Set ℝ}

syntax "adm3" : tactic
macro_rules
  | `(tactic| adm3) => `(tactic| first
    | exact adm_leaf (by assumption) (by omega)
    | (refine adm_sub' (by omega) ?_ ?_ <;> adm3)
    | (refine adm_add' (by omega) ?_ ?_ <;> adm3)
    | (refine adm_mul' (by omega) ?_ ?_ <;> adm3)
    | (refine adm_div' (by omega) ?_ ?_ <;> adm3)
    | (refine adm_sqrt' (by omega) ?_; adm3)
    | (refine adm_floor' (by omega) ?_; adm3))

macro "gs3" : tactic => `(tactic| first
  | refine GT.cons ?_
  | refine GT.prim (Next.sub (by rd) (by rd) (by adm3) ?_)
  | refine GT.prim (Next.add (by rd) (by rd) (by adm3) ?_)
  | refine GT.prim (Next.mul (by rd) (by rd) (by adm3) ?_)
  | (refine GT.prim (Next.sqrt (by rd) ?_); intro _; refine ⟨by adm3, ?_⟩)
  | refine GT.prim (Next.floor (by rd) (by adm3) ?_)
  | refine GT.prim (Next.realConst (by adm3) ?_)
  | (refine GT.prim (Next.cmp rfl ?_); intro _)
  | (refine GT.prim (Next.wordConst ?_); intro _)
  | refine GT.prim (Next.loadR (by rd) (by rd) ?_)
  | (refine GT.prim (Next.load ?_); intro _ _ _ _)
  | refine GT.prim (Next.storeK (by rd) (by rd) ?_)
  | (refine GT.prim (Next.store ?_); intro _ _ _ _))

public theorem proj74Project_gen {xS yS iS jS rS d : ℕ} {x y a b : ℝ} {σ : Store w}
    (xc : σ.memory (BitVec.ofNat w xS) = some (.real x))
    (yc : σ.memory (BitVec.ofNat w yS) = some (.real y))
    (ic : σ.memory (BitVec.ofNat w iS) = some (.real a))
    (jc : σ.memory (BitVec.ofNat w jS) = some (.real b))
    (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) (ha : a ∈ Adm L d) (hb : b ∈ Adm L d) :
    GeneratesAt (Adm L (d + 2)) (proj74Project xS yS iS jS rS) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold proj74Project loadRealReg projectCellOffset storeRealReg
  repeat' gs3
  all_goals trivial

end Leaf

section Scan

variable {w : ℕ} {L : Set ℝ}

public theorem bq74Ask_gen {inB dB u p e K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {pt : ℝ × ℝ}
    {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (low : 128 ≤ inB) (inD : inB + 2 * u + 2 < dB) (dP : dB + u < p) (pE : p + 3 ≤ e)
    (fits : e + 3 * K < 2 ^ w) (hK : arcFieldPieceCount field = K)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (inSlab : cellTransverse i j pt ∈ Icc lo hi)
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c10 : Holds m 10 u)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c99 : Holds m 99 inB) (c113 : Holds m 113 p)
    (h1 : pt.1 ∈ Adm L 1) (h2 : pt.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (hR : R ∈ Adm L 3) (zero : ((0 : ℚ) : ℝ) ∈ Adm L 3)
    (hc : ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L 3 ∧ q.2.2 ∈ Adm L 3) :
    GeneratesAt (Adm L 8) bq74Ask σ := by
  subst hK
  unfold bq74Ask
  gstep bumpCell_spec (mult := 2) c99 c10
  gstep derefRealCell_spec (p := inB + 2 * u) (x := pt.1) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := inB + 2 * u) (x := pt.2) (by cell_read) (by cell_read)
  refine gseqG hmem ((proj74Project_gen (d := 1) (by rw [hmem]; cell_read) (by rw [hmem]; cell_read)
      (by rw [hmem]; cell_read) (by rw [hmem]; cell_read) h1 h2 hi hj).mono (Adm.mono L (by omega)))
    (proj74Project_spec (p := pt) (i := i) (j := j) (by cell_read) (by cell_read)
      (by cell_read) (by cell_read)) ?_
  intro _ _ hw σc hmem
  obtain ⟨-, rfl⟩ := hw
  have hx : cellTransverse i j pt ∈ Adm L 3 := by
    rw [show cellTransverse i j pt = (i : ℝ) * pt.2 - (j : ℝ) * pt.1 by
      unfold cellTransverse; ring]
    adm3
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact bq74Query_gen (d := 3) (p := p) (e := e) (by rw [hmem]; exact packed.of_same (by pj_same) (by pj_same) (by pj_same))
    represents positive inSlab (by rw [hmem]; hold_read) (by rw [hmem]; cell_read)
    (by rw [hmem]; cell_read) (by omega) (by omega) (by omega) (by omega) hx hR zero hc

public theorem bq74Check_gen {n inB dB u d p e K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {pt : ℝ × ℝ}
    {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (low : 128 ≤ inB) (inD : inB + 2 * u + 2 < dB) (dP : dB + u < p) (pE : p + 3 ≤ e)
    (fits : e + 3 * K < 2 ^ w) (hK : arcFieldPieceCount field = K) (nFit : n < 2 ^ w)
    (dLe : d ≤ n)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (inSlab : cellTransverse i j pt ∈ Icc lo hi)
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (dC : Holds m (dB + u) d)
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c10 : Holds m 10 u)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c99 : Holds m 99 inB) (c101 : Holds m 101 dB) (c102 : Holds m 102 n)
    (c113 : Holds m 113 p)
    (h1 : pt.1 ∈ Adm L 1) (h2 : pt.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (hR : R ∈ Adm L 3) (zero : ((0 : ℚ) : ℝ) ∈ Adm L 3)
    (hc : ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L 3 ∧ q.2.2 ∈ Adm L 3) :
    GeneratesAt (Adm L 8) bq74Check σ := by
  unfold bq74Check
  gstep bumpCell_spec (mult := 1) c101 c10
  gstep derefWordCell_spec (p := dB + u) (v := BitVec.ofNat w d) (by cell_read) (by cell_read)
  gstep bq74EqCells_spec (a := d) (b := n) (by hold_read) (by hold_read) (by omega) nFit
  refine iteCell_gen hmem (fun σ₁ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁) fun σ₁ v h₁ _ _ ↦ ?_
  exact bq74Ask_gen h₁ low inD dP pE fits hK
    (packed.of_same (by pj_same) (by pj_same) (by pj_same)) represents positive inSlab
    (by cell_read) (by cell_read) (by cell_read) (by hold_read) (by cell_read) (by cell_read)
    (by hold_read) (by hold_read) h1 h2 hi hj hR zero hc

public theorem bq74ScanBody_gen {n inB sB dB a u mk d p e K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {pt : ℝ × ℝ}
    {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (low : 128 ≤ inB) (inS : inB + 2 * u + 2 < sB) (sD : sB + u < dB) (dP : dB + u < p)
    (pE : p + 3 ≤ e) (fits : e + 3 * K < 2 ^ w) (hK : arcFieldPieceCount field = K)
    (nFit : n < 2 ^ w) (aLow : 22 ≤ a) (aFit : a < 2 ^ w) (mkLe : mk ≤ 2) (dLe : d ≤ n)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (inSlab : cellTransverse i j pt ∈ Icc lo hi)
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (mC : Holds m (sB + u) mk) (dC : Holds m (dB + u) d) (vC : Holds m a u)
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c6 : Holds m 6 a)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c99 : Holds m 99 inB) (c100 : Holds m 100 sB) (c101 : Holds m 101 dB)
    (c102 : Holds m 102 n) (c113 : Holds m 113 p)
    (h1 : pt.1 ∈ Adm L 1) (h2 : pt.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (hR : R ∈ Adm L 3) (zero : ((0 : ℚ) : ℝ) ∈ Adm L 3)
    (hc : ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L 3 ∧ q.2.2 ∈ Adm L 3) :
    GeneratesAt (Adm L 8) bq74ScanBody σ := by
  unfold bq74ScanBody
  gstep derefWordCell_spec (p := a) (v := BitVec.ofNat w u) c6 (by cell_read)
  gstep bumpCell_spec (mult := 1) (a := sB) (b := u) (by cell_read) (by cell_read)
  gstep derefWordCell_spec (p := sB + u) (v := BitVec.ofNat w mk) (by cell_read) (by cell_read)
  gstep storeConstCell_spec (k := 2) (dst := 13)
  gstep bq74EqCells_spec (a := mk) (b := 2) (by hold_read) (by hold_read) (by omega) (by omega)
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  refine iteCell_gen hmem (fun σ₁ h₁ ↦ ?_) fun σ₁ v _ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁
  exact bq74Check_gen h₁ low (by omega) dP pE fits hK nFit dLe
    (packed.of_same (by pj_same) (by pj_same) (by pj_same)) represents positive inSlab
    (by cell_read) (by cell_read) (by hold_read) (by cell_read) (by hold_read) (by cell_read)
    (by cell_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read) h1 h2 hi hj hR
    zero hc

@[expose] public def ScanGInv (n dB vb T : ℕ) (m : Mem w) (r : ℕ) (m' : Mem w) : Prop :=
  r ≤ T ∧ Holds m' 5 r ∧ Holds m' 6 (vb + (T - r)) ∧ (∃ h, Holds m' 4 h) ∧
    (∀ v : Fin n, ∃ dv, dv ≤ n ∧ Holds m' (dB + v) dv) ∧ Keeps 22 dB (dB + n) m m' ∧
    Same 0 1 m m'

public theorem bq74Scan_gen {n T inB sB dB vb p e lv K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))}
    {point : Fin n → ℝ × ℝ} {mask dist : Fin n → ℕ} {hit : Fin n → Prop} [DecidablePred hit]
    {blue : List (Fin n)} {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (len : blue.length = T) (nodup : blue.Nodup)
    (low : 128 ≤ inB) (inS : inB + 2 * n + 2 < sB) (sD : sB + n ≤ dB) (dV : dB + n ≤ vb)
    (vP : vb + T ≤ p) (pE : p + 3 ≤ e) (fits : e + 3 * K < 2 ^ w)
    (hK : arcFieldPieceCount field = K)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (query : ∀ u ∈ blue, cellTransverse i j (point u) ∈ Icc lo hi ∧
      (target (cellTransverse i j (point u)) ≤ ((cellForward i j (point u) : ℝ) : WithTop ℝ) ↔
        hit u))
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (marks : ∀ u : Fin n, Holds m (sB + u) (mask u)) (markLe : ∀ u, mask u ≤ 2)
    (dists : ∀ u : Fin n, Holds m (dB + u) (dist u)) (distLe : ∀ u, dist u ≤ n)
    (verts : ∀ k (h : k < blue.length), Holds m (vb + k) blue[k])
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c4 : Holds m 4 0) (c5 : Holds m 5 T)
    (c6 : Holds m 6 vb)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c100 : Holds m 100 sB) (c101 : Holds m 101 dB)
    (c102 : Holds m 102 n) (c113 : Holds m 113 p) (lvLe : lv ≤ n)
    (hpt : ∀ u, (point u).1 ∈ Adm L 1 ∧ (point u).2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (hR : R ∈ Adm L 3) (zero : ((0 : ℚ) : ℝ) ∈ Adm L 3)
    (hc : ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L 3 ∧ q.2.2 ∈ Adm L 3) :
    GeneratesAt (Adm L 8) (whileCell 5 bq74ScanBody) σ := by
  have nFit : n < 2 ^ w := by omega
  subst len
  have rdK : ∀ {m₁ : Mem w}, Keeps 22 dB (dB + n) m m₁ → ∀ a x, a < 2 ^ w → 22 ≤ a →
      (a < dB ∨ dB + n ≤ a) → m (BitVec.ofNat w a) = x → m₁ (BitVec.ofNat w a) = x :=
    fun keep a x fa la wa h ↦ (keep.read fa la wa).trans h

  have pre : ∀ r m₁, ScanGInv n dB vb blue.length m (r + 1) m₁ →
      ∃ d, ∃ hdT : d < blue.length, blue.length - (r + 1) = d ∧ ∃ dv, dv ≤ n ∧
        Holds m₁ (dB + blue[d]) dv ∧ ∃ h, Holds m₁ 4 h := by
    rintro r m₁ ⟨hr, -, -, ⟨h, h4⟩, dd, -, -⟩
    refine ⟨blue.length - (r + 1), by omega, rfl, ?_⟩
    obtain ⟨dv, dvLe, hd⟩ := dd blue[blue.length - (r + 1)]
    exact ⟨dv, dvLe, hd, h, h4⟩
  refine whileCell_gen (Inv := ScanGInv n dB vb blue.length m)
    (fun r m₁ h ↦ ⟨h.2.1, by have := h.1; omega⟩) ?_ ?_ (N := blue.length) ?_
  · intro r m₁ inv
    obtain ⟨d, hdT, hd, dv, dvLe, hdv, h, h4⟩ := pre r m₁ inv
    obtain ⟨hr, h5, h6, -, dd, keep, same⟩ := inv
    rw [hd] at h6
    have uLt := (blue[d]).isLt
    obtain ⟨xu, yu⟩ := coords blue[d]
    obtain ⟨slab, iff⟩ := query blue[d] (List.getElem_mem hdT)
    refine MemSpec.mono (bq74ScanBody_spec (c := r) (a := vb + d) (u := blue[d])
      (mk := mask blue[d]) (d := dv) (hit := hit blue[d]) (pt := point blue[d]) (h := h)
      low (by omega) (by omega) (by omega) pE fits hK nFit (by omega) (by omega) (markLe _)
      dvLe (packed.of_same (keep.same (by omega) (Or.inr (by omega)))
        (keep.same (by omega) (Or.inr (by omega))) (keep.same (by omega) (Or.inr (by omega))))
      represents positive slab iff
      (rdK keep _ _ (by omega) (by omega) (by omega) xu)
      (rdK keep _ _ (by omega) (by omega) (by omega) yu)
      (rdK keep _ _ (by omega) (by omega) (by omega) (marks _)) hdv
      (rdK keep _ _ (by omega) (by omega) (by omega) (verts d hdT))
      ((same.read (by omega) (by omega) (by omega)).trans c0) h4 h5 h6
      (rdK keep _ _ (by omega) (by omega) (by omega) c94)
      (rdK keep _ _ (by omega) (by omega) (by omega) c95)
      (rdK keep _ _ (by omega) (by omega) (by omega) c96)
      (rdK keep _ _ (by omega) (by omega) (by omega) c99)
      (rdK keep _ _ (by omega) (by omega) (by omega) c100)
      (rdK keep _ _ (by omega) (by omega) (by omega) c101)
      (rdK keep _ _ (by omega) (by omega) (by omega) c102)
      (rdK keep _ _ (by omega) (by omega) (by omega) c113)) ?_
    rintro k m₂ ⟨d5, d6, d4, dhit, dmiss, dkeep, dsame, -⟩
    refine ⟨by omega, d5, ?_, ⟨_, d4⟩, fun v ↦ ?_, keep.trans (dkeep.mono le_rfl (by omega)
      (by omega)), same.trans dsame⟩
    · rw [show blue.length - r = d + 1 by omega, ← Nat.add_assoc]
      exact d6
    · by_cases hv : v = blue[d]
      · subst hv
        by_cases hh : mask blue[d] ≠ 2 ∧ (dv = n ∧ hit blue[d])
        · exact ⟨lv, lvLe, dhit hh⟩
        · exact ⟨dv, dvLe, (dmiss hh).trans hdv⟩
      · have ne : (v : ℕ) ≠ (blue[d] : ℕ) := fun e ↦ hv (Fin.ext e)
        obtain ⟨dw, dwLe, hw⟩ := dd v
        have := v.isLt
        exact ⟨dw, dwLe, (dkeep.read (by omega) (by omega) (by omega)).trans hw⟩
  · intro r τ inv
    obtain ⟨d, hdT, hd, dv, dvLe, hdv, h, h4⟩ := pre r τ.memory inv
    obtain ⟨hr, h5, h6, -, dd, keep, same⟩ := inv
    rw [hd] at h6
    have uLt := (blue[d]).isLt
    obtain ⟨xu, yu⟩ := coords blue[d]
    obtain ⟨slab, -⟩ := query blue[d] (List.getElem_mem hdT)
    exact bq74ScanBody_gen rfl (a := vb + d) (u := blue[d]) (mk := mask blue[d]) (d := dv)
      (pt := point blue[d])
      low (by omega) (by omega) (by omega) pE fits hK nFit (by omega) (by omega) (markLe _)
      dvLe (packed.of_same (keep.same (by omega) (Or.inr (by omega)))
        (keep.same (by omega) (Or.inr (by omega))) (keep.same (by omega) (Or.inr (by omega))))
      represents positive slab
      (rdK keep _ _ (by omega) (by omega) (by omega) xu)
      (rdK keep _ _ (by omega) (by omega) (by omega) yu)
      (rdK keep _ _ (by omega) (by omega) (by omega) (marks _)) hdv
      (rdK keep _ _ (by omega) (by omega) (by omega) (verts d hdT))
      ((same.read (by omega) (by omega) (by omega)).trans c0) h6
      (rdK keep _ _ (by omega) (by omega) (by omega) c94)
      (rdK keep _ _ (by omega) (by omega) (by omega) c95)
      (rdK keep _ _ (by omega) (by omega) (by omega) c99)
      (rdK keep _ _ (by omega) (by omega) (by omega) c100)
      (rdK keep _ _ (by omega) (by omega) (by omega) c101)
      (rdK keep _ _ (by omega) (by omega) (by omega) c102)
      (rdK keep _ _ (by omega) (by omega) (by omega) c113)
      (hpt _).1 (hpt _).2 hi hj hR zero hc
  · rw [hmem]
    exact ⟨le_rfl, c5, by simpa using c6, ⟨0, c4⟩, fun v ↦ ⟨dist v, distLe v, dists v⟩,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩

end Scan

section Proj

variable {w : ℕ} {L : Set ℝ}

public theorem bq74ProjBody_gen {inB q a u : ℕ} {pt : ℝ × ℝ} {i j : ℤ} {m : Mem w}
    {σ : Store w} (hmem : σ.memory = m)
    (wBig : 256 < 2 ^ w) (qLow : 72 ≤ q) (qFit : q + 2 < 2 ^ w) (inLow : 72 ≤ inB)
    (inFit : inB + 2 * u + 2 < 2 ^ w)
    (c65 : Holds m 65 a) (ca : Holds m a u) (c99 : Holds m 99 inB)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (h1 : pt.1 ∈ Adm L 1) (h2 : pt.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) :
    GeneratesAt (Adm L 3) bq74ProjBody σ := by
  unfold bq74ProjBody
  gstep derefWordCell_spec (p := a) (v := BitVec.ofNat w u) c65 (by cell_read)
  gstep bumpCell_spec (mult := 2) (a := inB) (b := u) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := inB + 2 * u) (x := pt.1) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := inB + 2 * u) (x := pt.2) (by cell_read) (by cell_read)
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact proj74Project_gen (d := 1) (by rw [hmem]; cell_read) (by rw [hmem]; cell_read)
    (by rw [hmem]; cell_read) (by rw [hmem]; cell_read) h1 h2 hi hj

@[expose] public def ProjGInv (rb S M : ℕ) (m : Mem w) (r : ℕ) (m' : Mem w) : Prop :=
  r ≤ M ∧ Holds m' 64 r ∧ Holds m' 65 (rb + (M - r)) ∧ Holds m' 66 (S + 2 * (M - r)) ∧
    Keeps 72 S (S + 2 * M) m m' ∧ Same 0 64 m m'

public theorem bq74ProjLoop_gen {n inB rb S M : ℕ} {point : Fin n → ℝ × ℝ}
    {reds : List (Fin n)} {i j : ℤ} {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (wBig : 256 < 2 ^ w) (len : reds.length = M) (inLow : 128 ≤ inB) (inS : inB + 2 * n + 2 ≤ S)
    (rbLow : 72 ≤ rb) (rbS : rb + M ≤ S) (fit : S + 2 * M < 2 ^ w)
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (redsAt : ∀ k (h : k < reds.length), Holds m (rb + k) reds[k])
    (c64 : Holds m 64 M) (c65 : Holds m 65 rb) (c66 : Holds m 66 S)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ))) (c99 : Holds m 99 inB)
    (hpt : ∀ u, (point u).1 ∈ Adm L 1 ∧ (point u).2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) :
    GeneratesAt (Adm L 3) (whileCell 64 bq74ProjBody) σ := by
  subst len
  have rdK : ∀ {m₁ : Mem w}, Keeps 72 S (S + 2 * reds.length) m m₁ → ∀ a x, a < 2 ^ w →
      72 ≤ a → (a < S ∨ S + 2 * reds.length ≤ a) → m (BitVec.ofNat w a) = x →
      m₁ (BitVec.ofNat w a) = x :=
    fun keep a x fa la wa h ↦ (keep.read fa la wa).trans h
  refine whileCell_gen (Inv := ProjGInv rb S reds.length m)
    (fun r m₁ h ↦ ⟨h.2.1, by have := h.1; omega⟩) ?_ ?_ (N := reds.length) ?_
  · rintro r m₁ ⟨hr, h64, h65, h66, keep, same⟩
    generalize hd : reds.length - (r + 1) = d at h65 h66
    have hdT : d < reds.length := by omega
    have uLt := (reds[d]).isLt
    obtain ⟨xu, yu⟩ := coords reds[d]
    refine MemSpec.mono (bq74ProjBody_spec (c := r) (a := rb + d) (q := S + 2 * d) (u := reds[d])
      (pt := point reds[d]) (i := i) (j := j) wBig (by omega) (by omega) (by omega) (by omega)
      h64 h65 h66 (rdK keep _ _ (by omega) (by omega) (by omega) (redsAt d hdT))
      (rdK keep _ _ (by omega) (by omega) (by omega) c99)
      (rdK keep _ _ (by omega) (by omega) (by omega) c94)
      (rdK keep _ _ (by omega) (by omega) (by omega) c95)
      (rdK keep _ _ (by omega) (by omega) (by omega) xu)
      (rdK keep _ _ (by omega) (by omega) (by omega) yu)) ?_
    rintro k m₂ ⟨e64, e65, e66, -, -, ekeep, esame, -⟩
    refine ⟨by omega, e64, ?_, ?_, keep.trans (ekeep.mono le_rfl (by omega) (by omega)),
      same.trans esame⟩
    · rw [show reds.length - r = d + 1 by omega, show rb + (d + 1) = rb + d + 1 by ring]
      exact e65
    · rw [show reds.length - r = d + 1 by omega, show S + 2 * (d + 1) = S + 2 * d + 2 by ring]
      exact e66
  · rintro r τ ⟨hr, h64, h65, h66, keep, same⟩
    generalize hd : reds.length - (r + 1) = d at h65 h66
    have hdT : d < reds.length := by omega
    have uLt := (reds[d]).isLt
    obtain ⟨xu, yu⟩ := coords reds[d]
    exact bq74ProjBody_gen rfl (a := rb + d) (q := S + 2 * d) (u := reds[d])
      (pt := point reds[d]) (i := i) (j := j) wBig (by omega) (by omega) (by omega) (by omega)
      h65 (rdK keep _ _ (by omega) (by omega) (by omega) (redsAt d hdT))
      (rdK keep _ _ (by omega) (by omega) (by omega) c99)
      (rdK keep _ _ (by omega) (by omega) (by omega) c94)
      (rdK keep _ _ (by omega) (by omega) (by omega) c95)
      (rdK keep _ _ (by omega) (by omega) (by omega) xu)
      (rdK keep _ _ (by omega) (by omega) (by omega) yu) (hpt _).1 (hpt _).2 hi hj
  · rw [hmem]
    exact ⟨le_rfl, c64, by simpa using c65, by simpa using c66, Keeps.refl _ _ _ _,
      Same.refl _ _ _⟩

end Proj

section SetupB

variable {w : ℕ} {L : Set ℝ}

set_option maxHeartbeats 1600000 in

public theorem bq74SetupB_gen {sv inB : ℕ} {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    {p : ℝ × ℝ} {i j : ℤ}
    (fits : 256 < 2 ^ w) (inLow : 128 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (sCell : Holds m 82 sv) (inCell : Holds m 99 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (h1 : p.1 ∈ Adm L 1) (h2 : p.2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 1)
    (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 1) (quarter : ((1 / 4 : ℚ) : ℝ) ∈ Adm L 1) :
    GeneratesAt (Adm L 8) bq74SetupB σ := by
  unfold bq74SetupB
  gstep bumpCell_spec (mult := 2) inCell sCell
  gstep derefRealCell_spec (p := inB + 2 * sv) (x := p.1) (by cell_read) (by cell_read)
  gstep derefRealCell_spec (p := inB + 2 * sv) (x := p.2) (by cell_read) (by cell_read)
  have c84 : σc.memory (BitVec.ofNat w 84) = some (.real p.1) := by rw [hmem]; cell_read
  have c85 : σc.memory (BitVec.ofNat w 85) = some (.real p.2) := by rw [hmem]; cell_read
  have c94 : σc.memory (BitVec.ofNat w 94) = some (.real (i : ℝ)) := by rw [hmem]; cell_read
  have c95 : σc.memory (BitVec.ofNat w 95) = some (.real (j : ℝ)) := by rw [hmem]; cell_read
  have f : (83 : ℕ) < 2 ^ w := by omega
  clear hmem
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold proj74Cell computeHalfUnitCell proj74RealConst proj74RealOp proj74Project
    projectCellOffset proj74RealUnary loadRealReg storeRealReg
  repeat' gs3
  all_goals trivial

end SetupB

section FrontBack

variable {w : ℕ} {L : Set ℝ}

public theorem bq74Front_gen {n R4 inB sB dB P st sz vt t cs csz M rb S Lbase base p dE : ℕ}
    {q0 : Fin n} {point : Fin n → ℝ × ℝ} {reds : List (Fin n)} {i j : ℤ}
    {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (len : reds.length = M)
    (inLow : 256 ≤ inB) (inR : inB + 2 * n + 3 ≤ R4)
    (fitA : P + st + sz + vt + t + cs + 16 < 2 ^ w)
    (rbLow : 128 ≤ rb) (rbS : rb + M ≤ S) (inS : inB + 2 * n + 2 ≤ S) (fit : S + 2 * M < 2 ^ w)
    (hN : Holds m 193 n) (hI : Holds m 225 inB) (hR : Holds m 228 R4) (hT : Holds m 93 t)
    (hSt : Holds m (P + 2) (P + st)) (hSz : Holds m (P + 3) (P + sz))
    (hVt : Holds m (P + 4) (P + vt)) (hCs : Holds m (P + st + t) cs)
    (hCz : Holds m (P + sz + t) csz) (hQ : Holds m (P + vt + cs) q0)
    (hL : Holds m (P + 11) Lbase) (hB : Holds m (P + 12) base) (hS : Holds m (P + 13) S)
    (hpp : Holds m (P + 14) p) (hE : Holds m (P + 15) dE)
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (redsAt : ∀ k (h : k < reds.length), Holds m (rb + k) reds[k])
    (c91 : Holds m 91 M) (c92 : Holds m 92 rb)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (hpt : ∀ u, (point u).1 ∈ Adm L 1 ∧ (point u).2 ∈ Adm L 1) (hi : (i : ℝ) ∈ Adm L 1)
    (hj : (j : ℝ) ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 1)
    (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 1) (quarter : ((1 / 4 : ℚ) : ℝ) ∈ Adm L 1) :
    GeneratesAt (Adm L 8) bq74Front σ := by
  subst len
  have hw : 256 < 2 ^ w := by omega
  have hq := q0.isLt
  unfold bq74Front
  refine gseq hmem (by rfl) (bq74SetupA_spec hs hd hp (by omega) fitA hN hI hR hT hSt hSz hVt
    hCs hCz hQ) ?_
  rintro m1 k1 ⟨a98, a99, a100, a101, a102, a103, a104, a82, aSame, aKeep, rfl⟩ σ1 hm1
  obtain ⟨xq, yq⟩ := coords q0
  have x1 := (aKeep.read (by omega) (by omega) (by omega)).trans xq
  have y1 := (aKeep.read (by omega) (by omega) (by omega)).trans yq
  have i1 := (aSame.read (by omega) (by omega) (by omega)).trans c94
  have j1 := (aSame.read (by omega) (by omega) (by omega)).trans c95
  refine gseqG hm1 ((bq74SetupB_gen (i := i) (j := j) hm1 hw (by omega) (by omega) a82 a99 x1 y1
    i1 j1 (hpt q0).1 (hpt q0).2 hi hj two half quarter).mono (Adm.mono L le_rfl))
    (bq74SetupB_spec (i := i) (j := j) hw (by omega) (by omega) a82 a99 x1 y1 i1 j1) ?_
  rintro m2 k2 ⟨b110, b111, b112, bS0, bS89, bKeep, rfl⟩ σ2 hm2
  have tr2 : ∀ a x, a < 2 ^ w → 115 ≤ a → m (BitVec.ofNat w a) = x →
      m2 (BitVec.ofNat w a) = x := fun a x fa la h ↦
    (bKeep.read fa (by omega) (by omega)).trans ((aKeep.read fa (by omega) (by omega)).trans h)
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ2) fun tape c k σ3 c₃ run ↦ ?_
  have spec3 := bq74SetupC_spec (M := reds.length) (by omega) (by omega)
    ((bS89.read (by omega) (by omega) (by omega)).trans
      ((aSame.read (by omega) (by omega) (by omega)).trans c91))
    ((bS89.read (by omega) (by omega) (by omega)).trans a98)
    (tr2 _ _ (by omega) (by omega) hL) (tr2 _ _ (by omega) (by omega) hB)
    (tr2 _ _ (by omega) (by omega) hS) (tr2 _ _ (by omega) (by omega) hpp)
    (tr2 _ _ (by omega) (by omega) hE)
  rw [← hm2] at spec3
  obtain ⟨c106, c107, c108, c109, c113, c114, cS0, cS110, cKeep, -⟩ := MemSpec.reached spec3 run
  rw [hm2] at cS0 cS110 cKeep
  obtain ⟨m3, hmem⟩ : ∃ m3, σ3.memory = m3 := ⟨_, rfl⟩
  rw [hmem] at c106 c107 c108 c109 c113 c114 cS0 cS110 cKeep
  have tr3 : ∀ a x, a < 2 ^ w → 115 ≤ a → m (BitVec.ofNat w a) = x →
      m3 (BitVec.ofNat w a) = x := fun a x fa la h ↦
    (cKeep.read fa (by omega) (by omega)).trans (tr2 a x fa la h)
  have lowA : ∀ a x, a < 2 ^ w → 91 ≤ a → a < 98 → m (BitVec.ofNat w a) = x →
      m3 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (cS0.read fa (by omega) (by omega)).trans ((bS89.read fa (by omega) (by omega)).trans
      ((aSame.read fa (by omega) (by omega)).trans h))
  have midA : ∀ a x, a < 2 ^ w → 98 ≤ a → a < 106 → m1 (BitVec.ofNat w a) = x →
      m3 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (cS0.read fa (by omega) (by omega)).trans ((bS89.read fa (by omega) (by omega)).trans h)
  have d91 := lowA _ _ (by omega) (by omega) (by omega) c91
  have d92 := lowA _ _ (by omega) (by omega) (by omega) c92
  have d94 := lowA _ _ (by omega) (by omega) (by omega) c94
  have d95 := lowA _ _ (by omega) (by omega) (by omega) c95
  have d99 := midA _ _ (by omega) (by omega) (by omega) a99
  have co3 : ∀ u : Fin n, m3 (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m3 (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2) := fun u ↦ by
    have := u.isLt
    exact ⟨tr3 _ _ (by omega) (by omega) (coords u).1, tr3 _ _ (by omega) (by omega) (coords u).2⟩
  have rd3 : ∀ k (h : k < reds.length), Holds m3 (rb + k) reds[k] := fun k h ↦
    tr3 _ _ (by omega) (by omega) (redsAt k h)
  gstep copyWordCell_spec (v := BitVec.ofNat w reds.length) d91
  gstep copyWordCell_spec (v := BitVec.ofNat w rb) (by cell_read)
  gstep copyWordCell_spec (v := BitVec.ofNat w S) (by cell_read)
  exact (bq74ProjLoop_gen (reds := reds) (point := point) (i := i) (j := j)
    (S := S) (rb := rb) (inB := inB) hmem hw rfl (by omega) inS (by omega) rbS fit
    (fun u ↦ by
      have := u.isLt
      obtain ⟨x1, x2⟩ := co3 u
      exact ⟨by cell_read, by cell_read⟩)
    (fun k h ↦ by
      have := rd3 k h
      hold_read)
    (by hold_read) (by hold_read) (by hold_read) (by cell_read) (by cell_read) (by hold_read)
    hpt hi hj).mono (Adm.mono L (by omega))

public theorem bq74Back_gen {n M T inB sB dB vb S0 Lbase base p dE lv D N : ℕ} {lo R hi : ℝ}
    {i j : ℤ} {centers : List (ℝ × ℝ)} {target : ℝ → WithTop ℝ}
    {point : Fin n → ℝ × ℝ} {mask dist : Fin n → ℕ} {hit : Fin n → Prop} [DecidablePred hit]
    {blue : List (Fin n)} {m : Mem w} {σ : Store w} (hmem : σ.memory = m)
    {S : Set (ℝ × ℝ)} {E : Set ℝ}
    (hlen : centers.length = M) (hD : Nat.clog 2 M = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (represents : arcFieldRepresents R lo hi (ownArcFieldList centers R lo hi) target)
    (inLow : 128 ≤ inB) (inS : inB + 2 * n + 2 < sB) (sD : sB + n ≤ dB) (dV : dB + n ≤ vb)
    (vL : vb + T ≤ Lbase) (lensLow : 128 ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (srcAbove : base + D * (9 * N) + 3 * N ≤ S0)
    (srcBelow : S0 + 2 * M ≤ p) (descBelow : p + 3 ≤ dE) (fits : dE + 3 * M < 2 ^ w)
    (cells : OwnCells m 106 M S0 Lbase base p dE lo R hi) (source : SrcCenters m S0 2 centers)
    (len : blue.length = T) (nodup : blue.Nodup)
    (query : ∀ u ∈ blue, cellTransverse i j (point u) ∈ Icc lo hi ∧
      (target (cellTransverse i j (point u)) ≤ ((cellForward i j (point u) : ℝ) : WithTop ℝ) ↔
        hit u))
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (marks : ∀ u : Fin n, Holds m (sB + u) (mask u)) (markLe : ∀ u, mask u ≤ 2)
    (dists : ∀ u : Fin n, Holds m (dB + u) (dist u)) (distLe : ∀ u, dist u ≤ n)
    (verts : ∀ k (h : k < blue.length), Holds m (vb + k) blue[k])
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c100 : Holds m 100 sB) (c101 : Holds m 101 dB)
    (c102 : Holds m 102 n) (c103 : Holds m 103 vb) (c104 : Holds m 104 T) (lvLe : lv ≤ n)
    (geom : GeomPremises L 3 8 S E R lo) (hc : ∀ q ∈ centers, q ∈ S) (hhi : hi ∈ E)
    (hpt : ∀ u, (point u).1 ∈ Adm L 1 ∧ (point u).2 ∈ Adm L 1) (hci : (i : ℝ) ∈ Adm L 1)
    (hcj : (j : ℝ) ∈ Adm L 1) (zero : ((0 : ℚ) : ℝ) ∈ Adm L 3) :
    GeneratesAt (Adm L 19) bq74Back σ := by
  subst hlen
  obtain ⟨hS, hR, hE, two, four, hlo⟩ := geom
  have safe := cacheOwn74_safe (L := L) (σ := σ) hD hN positive full (by norm_num) (by omega)
    lensBelow srcAbove srcBelow descBelow fits (hmem ▸ cells) (hmem ▸ source) hS hR hE two four
    hlo hc hhi
  unfold bq74Back
  refine gseqG hmem safe.2.1 (cacheOwn74_spec hD hN positive full (by norm_num) (by omega)
    lensBelow srcAbove srcBelow descBelow fits cells source) ?_
  rintro m1 k1 ⟨packed, -, pieceLe, keep1, same1, -, -, -⟩ σ1 hmem
  obtain ⟨K, hK⟩ : ∃ K, arcFieldPieceCount (ownArcFieldList centers R lo hi) = K := ⟨_, rfl⟩
  rw [hK] at packed pieceLe keep1
  have good := safe.2.2
  have hcF : ∀ pieces, ownArcFieldList centers R lo hi = some pieces → ∀ q ∈ pieces,
      q.2.1 ∈ Adm L 3 ∧ q.2.2 ∈ Adm L 3 := fun pieces hp q hq ↦ hS _ (good pieces hp q hq).1
  have sm : ∀ a x, a < 2 ^ w → 91 ≤ a → a < 115 → m (BitVec.ofNat w a) = x →
      m1 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦ (same1.read fa la (by omega)).trans h
  have kp : ∀ a x, a < 2 ^ w → 128 ≤ a → a < Lbase → m (BitVec.ofNat w a) = x →
      m1 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (keep1.read fa (by omega) (Or.inl ua)).trans h
  have e111 : m1 (BitVec.ofNat w 111) = some (.real R) :=
    sm _ _ (by omega) (by omega) (by omega) cells.radiusCell
  have e113 : Holds m1 113 p := sm _ _ (by omega) (by omega) (by omega) cells.descCell
  have e94 := sm _ _ (by omega) (by omega) (by omega) c94
  have e95 := sm _ _ (by omega) (by omega) (by omega) c95
  have e96 := sm _ _ (by omega) (by omega) (by omega) c96
  have e99 := sm _ _ (by omega) (by omega) (by omega) c99
  have e100 := sm _ _ (by omega) (by omega) (by omega) c100
  have e101 := sm _ _ (by omega) (by omega) (by omega) c101
  have e102 := sm _ _ (by omega) (by omega) (by omega) c102
  have e103 := sm _ _ (by omega) (by omega) (by omega) c103
  have e104 := sm _ _ (by omega) (by omega) (by omega) c104
  have co1 : ∀ u : Fin n, m1 (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m1 (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2) := fun u ↦ by
    have := u.isLt
    exact ⟨kp _ _ (by omega) (by omega) (by omega) (coords u).1,
      kp _ _ (by omega) (by omega) (by omega) (coords u).2⟩
  have mk1 : ∀ u : Fin n, Holds m1 (sB + u) (mask u) := fun u ↦ by
    have := u.isLt
    exact kp _ _ (by omega) (by omega) (by omega) (marks u)
  have ds1 : ∀ u : Fin n, Holds m1 (dB + u) (dist u) := fun u ↦ by
    have := u.isLt
    exact kp _ _ (by omega) (by omega) (by omega) (dists u)
  have vs1 : ∀ k (h : k < blue.length), Holds m1 (vb + k) blue[k] := fun k h ↦
    kp _ _ (by omega) (by omega) (by omega) (verts k h)
  gstep copyRealCell_spec (x := R) e111
  gstep storeConstCell_spec (k := 0) (dst := 4)
  gstep copyWordCell_spec (v := BitVec.ofNat w T) (by cell_read)
  gstep copyWordCell_spec (v := BitVec.ofNat w vb) (by cell_read)
  exact (bq74Scan_gen (K := K) (field := ownArcFieldList centers R lo hi)
    (target := target) (hit := hit) (blue := blue) (point := point) (mask := mask) (dist := dist)
    (i := i) (j := j) (R := R) (lo := lo) (hi := hi) (lv := lv) (p := p) (e := dE)
    hmem len nodup inLow inS sD dV (by omega) descBelow (by omega) hK
    (packed.of_same (by pj_same) (by pj_same) (by pj_same)) represents positive query
    (fun u ↦ by
      have := u.isLt
      obtain ⟨x1, x2⟩ := co1 u
      exact ⟨by cell_read, by cell_read⟩)
    (fun u ↦ by
      have := u.isLt
      have := mk1 u
      hold_read) markLe
    (fun u ↦ by
      have := u.isLt
      have := ds1 u
      hold_read) distLe
    (fun k h ↦ by
      have := vs1 k h
      hold_read)
    (by cell_read) (by hold_read) (by hold_read) (by hold_read) (by cell_read) (by cell_read)
    (by hold_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read)
    lvLe hpt hci hcj hR zero hcF).mono (Adm.mono L (by omega))

end FrontBack

section Batch

variable {L : Set ℝ}

open Classical in

public theorem bfsBatch74_gen {n Δ rb lv : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {t : Fin D.C} {i j : ℤ} {mask dist : Fin n → ℕ} {reds : List (Fin n)}
    {σ : Store (wordWidth 96 n)} {S : Set (ℝ × ℝ)} {E : Set ℝ}
    (distinct : i ≠ 0 ∨ j ≠ 0) (valid : D.Valid point) (dict : BfsDictAt σ.memory D)
    (dir : Dir74 σ.memory n Δ) (input : InputAt σ.memory (regionBase n .input) point)
    (marks : ∀ v : Fin n, Holds σ.memory (bfsSeed74 n + v) (mask v)) (markLe : ∀ v, mask v ≤ 2)
    (dists : ∀ v : Fin n, Holds σ.memory (bfsDist74 n + v) (dist v)) (distLe : ∀ v, dist v ≤ n)
    (redLen : reds.length ≤ n)
    (redsAt : ∀ k (h : k < reds.length), Holds σ.memory (rb + k) reds[k])
    (rbLow : bfsPrivate74 n + bp74Static n ≤ rb)
    (rbHigh : rb + reds.length ≤ bfsPrivate74 n + bp74Lens n)
    (offset : ∀ r ∈ reds, halfUnitCell (point r) = ((D.cellAt t).1 + i, (D.cellAt t).2 + j))
    (c91 : Holds σ.memory 91 reds.length) (c92 : Holds σ.memory 92 rb)
    (c93 : Holds σ.memory 93 t)
    (c94 : σ.memory (BitVec.ofNat (wordWidth 96 n) 94) = some (.real (i : ℝ)))
    (c95 : σ.memory (BitVec.ofNat (wordWidth 96 n) 95) = some (.real (j : ℝ)))
    (c96 : Holds σ.memory 96 lv) (lvLe : lv ≤ n)
    (hpt : ∀ u, (point u).1 ∈ Adm L 1 ∧ (point u).2 ∈ Adm L 1) (hci : (i : ℝ) ∈ Adm L 1)
    (hcj : (j : ℝ) ∈ Adm L 1) (two : ((2 : ℚ) : ℝ) ∈ Adm L 1)
    (half : ((1 / 2 : ℚ) : ℝ) ∈ Adm L 1) (quarter : ((1 / 4 : ℚ) : ℝ) ∈ Adm L 1)
    (zero : ((0 : ℚ) : ℝ) ∈ Adm L 3)
    (geom : GeomPremises L 3 8 S E ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
      (cellTransverseSlab i j (D.cellAt t)).1)
    (hhi : (cellTransverseSlab i j (D.cellAt t)).2 ∈ E)
    (hcS : ∀ r ∈ reds, (cellTransverse i j (point r), cellForward i j (point r)) ∈ S) :
    GeneratesAt (Adm L 19) bfsBatch74 σ := by
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at dict dir input marks dists redsAt c91 c92 c93 c94 c95 c96

  obtain ⟨R4, hR4⟩ : ∃ R4, regionBase n .bfsWork = R4 := ⟨_, rfl⟩
  obtain ⟨inB, hinB⟩ : ∃ x, regionBase n .input = x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, bfsPrivate74 n = P := ⟨_, rfl⟩
  have seedE : bfsSeed74 n = R4 + 16 := by rw [← hR4]; rfl
  have distE : bfsDist74 n = R4 + 16 + n + 1 := by rw [← hR4]; unfold bfsDist74; ring
  have privE : R4 + 16 + n + 1 + n + 1 = P := by rw [← hP, ← hR4]; unfold bfsPrivate74; ring
  obtain ⟨bIn, -, -, bBfs, -⟩ := static74_bases n
  rw [hinB] at bIn
  rw [hR4] at bBfs
  have q := quadratic_le_seg n
  have seg2 : 2 * n + 3 ≤ seg n := by nlinarith
  have lowS := low_le_seg n
  have fitP := bfs74_private_fits n
  have sfit := static74_fits n
  rw [hP, hR4] at fitP
  rw [hR4] at sfit
  have hc := bp74Cells_eq n
  have hSt : bp74Start n = 33 + n := by unfold bp74Start bp74CellOf; ring
  have hSz : bp74Size n = 34 + 2 * n := by unfold bp74Size bp74Start bp74CellOf; ring
  have hVt : bp74Vert n = 35 + 3 * n := by unfold bp74Vert bp74Size bp74Start bp74CellOf; ring
  have hStat := bp74Static_eq n
  have hLens : bp74Lens n = bp74Static n + 7 * (n + 1) + 128 := by
    unfold bp74Lens bp74Frame bp74Spare bp74ListB bp74ListA bp74Stamp
    ring
  have hCells : bp74Cells n = bp74Pieces n + 3 * (n + 1) := rfl
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := bp74_own_fits redLen
  rw [hP] at o1 o2 o3 o4 o5 o6 o7 rbLow rbHigh

  have csLe := D.cellStart_add_cellSize_le t
  have szPos := valid.cellSize_pos t
  have tC := t.isLt
  have CN := valid.C_le
  have q0lt : D.cellStart t < n := by omega
  obtain ⟨q0, hq0⟩ : ∃ q : Fin n, D.vert ⟨D.cellStart t, q0lt⟩ = q := ⟨_, rfl⟩

  have hN : Holds m 193 n := dir.1
  have hI : Holds m 225 inB := by
    have := dir.2.2.2.2 .input
    rw [hinB] at this
    exact this
  have hR : Holds m 228 R4 := by
    have := dir.2.2.2.2 .bfsWork
    rw [hR4] at this
    exact this
  obtain ⟨h2, h3, h4, h11, h12, h13, h14, h15⟩ := bq74_header dict
  rw [hP] at h2 h3 h4 h11 h12 h13 h14 h15
  have hStart : Holds m (P + bp74Start n + t) (D.cellStart t) := by
    have := dict.start t
    rw [hP] at this
    exact this
  have hSize : Holds m (P + bp74Size n + t) (D.cellSize t) := by
    have := dict.size t
    rw [hP] at this
    exact this
  have hQ : Holds m (P + bp74Vert n + D.cellStart t) q0 := by
    have := dict.vert ⟨D.cellStart t, q0lt⟩
    rw [hP, hq0] at this
    exact this
  have coords : ∀ u : Fin n,
      m (BitVec.ofNat _ (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat _ (inB + 2 * u + 2)) = some (.real (point u).2) := fun u ↦ by
    have := bq74_coords input u
    rw [hinB] at this
    exact this

  have offsetF : ∀ r ∈ reds.toFinset,
      halfUnitCell (point r) = ((D.cellAt t).1 + i, (D.cellAt t).2 + j) :=
    fun r hr ↦ offset r (List.mem_toFinset.mp hr)
  obtain ⟨rep, -, blueHit⟩ := bfsBatchField_hit reds reds.toFinset
    (fun r ↦ List.mem_toFinset.symm) point (D.cellAt t) distinct offsetF
  obtain ⟨positive, fullF⟩ := bfsBatch_full reds.toFinset point (D.cellAt t) distinct offsetF
  have full : ∀ c ∈ reds.map (fun r ↦ (cellTransverse i j (point r), cellForward i j (point r))),
      ∀ x ∈ Icc (cellTransverseSlab i j (D.cellAt t)).1 (cellTransverseSlab i j (D.cellAt t)).2,
        0 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (x - c.1) ^ 2 := by
    intro c hc x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact fullF r (List.mem_toFinset.mpr hr) x hx
  have query : ∀ u ∈ bq74Blue D t,
      cellTransverse i j (point u) ∈
        Icc (cellTransverseSlab i j (D.cellAt t)).1 (cellTransverseSlab i j (D.cellAt t)).2 ∧
      (attachedArcThreshold reds.toFinset (fun r ↦ lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
          (cellTransverse i j (point r)) (cellForward i j (point r))
          (cellTransverse i j (point u))) ≤ ((cellForward i j (point u) : ℝ) : WithTop ℝ) ↔
        ∃ r ∈ reds, squaredSeparation (point r) (point u) ≤ 1) := by
    intro u hu
    have hc : halfUnitCell (point u) = D.cellAt t := by
      rw [← valid.cellAt_cellOf u, (bq74Blue_mem valid t u).mp hu]
    obtain ⟨s, iff⟩ := blueHit (point u) hc
    refine ⟨s, iff.trans ?_⟩
    simp only [List.mem_toFinset]

  unfold bfsBatch74
  refine gseqG hmem (bq74Front_gen (R4 := R4) (inB := inB) (sB := R4 + 16)
    (dB := R4 + 16 + n + 1) (P := P) (st := bp74Start n) (sz := bp74Size n) (vt := bp74Vert n)
    (t := t) (cs := D.cellStart t) (csz := D.cellSize t) (M := reds.length) (rb := rb)
    (S := P + bp74Src n) (Lbase := P + bp74Lens n) (base := P + bp74OwnBase n)
    (p := P + bp74Desc n) (dE := P + bp74Pieces n) (q0 := q0)
    (point := point) (reds := reds) (i := i) (j := j) hmem
    rfl rfl privE rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hN hI hR c93 h2 h3 h4 hStart hSize hQ h11 h12 h13 h14 h15 coords redsAt c91 c92
    c94 c95 hpt hci hcj two half quarter |>.mono (Adm.mono L (by omega)))
    (bq74Front_spec (R4 := R4) (inB := inB) (sB := R4 + 16)
    (dB := R4 + 16 + n + 1) (P := P) (st := bp74Start n) (sz := bp74Size n) (vt := bp74Vert n)
    (t := t) (cs := D.cellStart t) (csz := D.cellSize t) (M := reds.length) (rb := rb)
    (S := P + bp74Src n) (Lbase := P + bp74Lens n) (base := P + bp74OwnBase n)
    (p := P + bp74Desc n) (dE := P + bp74Pieces n) (q0 := q0) (cell := halfUnitCell (point q0))
    (point := point) (reds := reds) (i := i) (j := j)
    rfl rfl privE rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hN hI hR c93 h2 h3 h4 hStart hSize hQ h11 h12 h13 h14 h15 coords redsAt c91 c92
    c94 c95) ?_
  rintro m1 k1 ⟨own1, src1, f99, f100, f101, f102, f103, f104, fKeep, fSame, -⟩ σ1 hm1
  have q0cell : D.cellOf q0 = t := by
    rw [← hq0]
    exact (valid.vert_cellOf_eq_iff t ⟨D.cellStart t, q0lt⟩).mpr
      ⟨le_rfl, by show D.cellStart t < D.cellStart t + D.cellSize t; omega⟩
  have hq0cell : halfUnitCell (point q0) = D.cellAt t := by
    rw [← valid.cellAt_cellOf q0, q0cell]
  rw [hq0cell] at own1
  have kf : ∀ a x, a < 2 ^ wordWidth 96 n → 128 ≤ a → a < P + bp74Src n →
      m (BitVec.ofNat _ a) = x → m1 (BitVec.ofNat _ a) = x := fun a x fa la ua h ↦
    (fKeep.read fa la (Or.inl ua)).trans h
  have lowF : ∀ a x, a < 2 ^ wordWidth 96 n → 91 ≤ a → a < 98 →
      m (BitVec.ofNat _ a) = x → m1 (BitVec.ofNat _ a) = x := fun a x fa la ua h ↦
    (fSame.read fa la ua).trans h
  exact bq74Back_gen (M := reds.length) (T := D.cellSize t) (inB := inB)
    (sB := R4 + 16) (dB := R4 + 16 + n + 1) (vb := P + bp74Vert n + D.cellStart t)
    (S0 := P + bp74Src n) (Lbase := P + bp74Lens n) (base := P + bp74OwnBase n)
    (p := P + bp74Desc n) (dE := P + bp74Pieces n) (lv := lv) (D := Nat.clog 2 reds.length)
    (N := 2 ^ Nat.clog 2 reds.length)
    (centers := reds.map fun r ↦ (cellTransverse i j (point r), cellForward i j (point r)))
    (target := fun x ↦ attachedArcThreshold reds.toFinset (fun r ↦
      lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) (cellTransverse i j (point r))
        (cellForward i j (point r)) x))
    (hit := fun u ↦ ∃ r ∈ reds, squaredSeparation (point r) (point u) ≤ 1)
    (blue := bq74Blue D t) (point := point) (mask := mask) (dist := dist) (i := i) (j := j)
    hm1 (List.length_map _) rfl rfl positive full rep (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) o2 o3 o4 o5 (by omega) own1 src1 (bq74Blue_length D t)
    (bq74Blue_nodup D t) query
    (fun u ↦ by
      have := u.isLt
      exact ⟨kf _ _ (by omega) (by omega) (by omega) (coords u).1,
        kf _ _ (by omega) (by omega) (by omega) (coords u).2⟩)
    (fun u ↦ by
      have := u.isLt
      have := marks u
      rw [seedE] at this
      exact kf _ _ (by omega) (by omega) (by omega) this) markLe
    (fun u ↦ by
      have := u.isLt
      have := dists u
      rw [distE] at this
      exact kf _ _ (by omega) (by omega) (by omega) this) distLe
    (fun k h ↦ by
      have hk := bq74Blue_length D t
      have := dict.vert ⟨D.cellStart t + k, by omega⟩
      rw [hP, show P + bp74Vert n + ((⟨D.cellStart t + k, by omega⟩ : Fin n) : ℕ) =
        P + bp74Vert n + D.cellStart t + k by simp only [Fin.val_mk]; omega] at this
      rw [bq74Blue_getElem D t k h]
      exact kf _ _ (by omega) (by omega) (by omega) this)
    (lowF _ _ (by omega) (by omega) (by omega) c94) (lowF _ _ (by omega) (by omega) (by omega) c95)
    (lowF _ _ (by omega) (by omega) (by omega) c96) f99 f100 f101 f102 f103 f104 lvLe
    geom (fun c hc ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      exact hcS r hr) hhi hpt hci hcj zero

end Batch

section Cell

variable {n Δ : ℕ}

public theorem proj74RealConst_gen {w dst d : ℕ} {L : Set ℝ} {q : ℚ} {σ : Store w}
    (hq : ((q : ℚ) : ℝ) ∈ Adm L d) : GeneratesAt (Adm L d) (proj74RealConst dst q) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold proj74RealConst storeRealReg
  repeat' gs3
  all_goals trivial

theorem leafConsts (pt : UDG.Spec.Input n) :
    ((2 : ℚ) : ℝ) ∈ Adm (leaves pt) 1 ∧ ((1 / 2 : ℚ) : ℝ) ∈ Adm (leaves pt) 1 ∧
      ((1 / 4 : ℚ) : ℝ) ∈ Adm (leaves pt) 1 ∧ ((0 : ℚ) : ℝ) ∈ Adm (leaves pt) 3 := by
  have e2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  have e4 : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
  have e0 : ((0 : ℚ) : ℝ) = ((0 : ℤ) : ℝ) := by norm_num
  refine ⟨adm_leaf (m := 0) ?_ (by omega), adm_leaf (m := 0) ?_ (by omega),
    adm_leaf (m := 0) ?_ (by omega), adm_leaf (m := 0) ?_ (by omega)⟩
  · rw [e2]; exact two_mem_leaves
  · exact half_mem_leaves (point := pt) _
  · rw [e4]; exact quarter_mem_leaves
  · rw [e0]; exact int_mem_leaves (by norm_num) (by norm_num)

theorem bc74Off_gen (pt : UDG.Spec.Input n) {X : Bc74 n} {m0 : Mem (wordWidth 96 n)}
    (S : Bc74Start X Δ m0)
    (hIn : InputAt m0 (regionBase n .input) fun v ↦ halfCoordinates (pt v))
    {T : List (Fin X.D.C)} {o : ℕ} {m : Mem (wordWidth 96 n)} {σ : Store (wordWidth 96 n)}
    (hmem : σ.memory = m) (ho : o ∈ cl74Offs) (I : Bc74Inv X m0 T T m)
    (Tnd : (T ++ tgt74 X.D X.c o).Nodup) :
    GeneratesAt (Adm (leaves pt) 19) (bc74Off o) σ := by
  obtain ⟨two, half, quarter, zero⟩ := leafConsts pt
  obtain ⟨o25, o12⟩ := cl74Offs_mem.mp ho
  obtain ⟨dir, -, dict, -, fc, -, -⟩ := S.env I.frames
  obtain ⟨-, -, -, h5, -, -, h10⟩ := bc74_header dict
  obtain ⟨hS1, hS2, hS3, hS4, hSt, hLA, hSp, hFr, hLe, _, hCe, hSeed, hDi, hP, hIn', hB, lo, fit⟩ :=
    bc74_lay n
  obtain ⟨rl, cl, szl, csl⟩ := S.bounds
  have nbL := S.nbLow
  have nbH := S.nbHigh
  have hi := S.hi
  have cC := X.c.isLt
  have h228 : Holds m 228 (regionBase n .bfsWork) := dir.2.2.2.2 .bfsWork
  have hnb : Holds m (bfsPrivate74 n + bp74Nbr n + 25 * X.c + o) (X.D.nbr X.c o) :=
    dict.nbr X.c ⟨o, o25⟩
  have nbrLe := X.D.nbr_le X.c o
  unfold bc74Off
  refine gseq hmem (by rfl) (bc74OffPre_spec (R4 := regionBase n .bfsWork) (sB := bfsSeed74 n)
    (dB := bfsDist74 n) (P := bfsPrivate74 n) (F := bfsPrivate74 n + bp74Frame n)
    (nbB := bfsPrivate74 n + bp74Nbr n) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) dir.1 h228 h10 fc h5 hnb) ?_
  rintro m1 k1 ⟨p48, ps91, ps128, rfl⟩ σ1 hm1
  have I1 : Bc74Inv X m0 T T m1 :=
    I.of_low S (ps91.mono le_rfl (by omega)) (ps91.mono (by omega) le_rfl) ps128
  refine iteCell_gen hm1 (fun σ₁ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁) fun σ₁ v hmem v48 nz ↦ ?_
  have h0 : X.D.nbr X.c o ≠ 0 := by
    intro h
    rw [h] at p48
    unfold Holds at p48
    rw [p48, Option.some.injEq, Value.word.injEq] at v48
    exact nz (by rw [← v48]; rfl)
  obtain ⟨hpt, t, ht, htgt, q, -, hiB, hjB, hred, geom, hhi⟩ := bc74Off_geom pt S hIn ho h0
  have cellT : X.D.cellAt t = gridOffsetCell (X.D.cellAt X.c) o :=
    (tgt74_mem S.valid).mp (by rw [htgt]; exact List.mem_singleton_self t)
  have tC := t.isLt
  have hci : ((2 - ((o / 5 : ℕ) : ℤ) : ℤ) : ℝ) ∈ Adm (leaves pt) 1 :=
    adm_leaf (m := 0) (int_mem_leaves hiB.1 (by have := hiB.2; unfold bfsI at this; omega))
      (by omega)
  have hcj : ((2 - ((o % 5 : ℕ) : ℤ) : ℤ) : ℝ) ∈ Adm (leaves pt) 1 :=
    adm_leaf (m := 0) (int_mem_leaves hjB.1 (by have := hjB.2; unfold bfsJ at this; omega))
      (by omega)
  have hq : ∀ k : ℤ, ((k : ℝ) ∈ Adm (leaves pt) 1) →
      ((((k : ℤ) : ℚ) : ℝ) ∈ Adm (leaves pt) 1) := fun k h ↦ by
    rw [Rat.cast_intCast]; exact h
  unfold bc74OffHit
  gstep subConstCell_spec (dst := 93) (a := X.D.nbr X.c o) (k := 1) (by cell_read)
  gstepG (proj74RealConst_gen (adm_leaf (hq _ hci) (by omega))) ;
    proj74RealConst_spec (dst := 94) (q := (((2 : ℤ) - ((o / 5 : ℕ) : ℤ) : ℤ) : ℚ))
  gstepG (proj74RealConst_gen (adm_leaf (hq _ hcj) (by omega))) ;
    proj74RealConst_spec (dst := 95) (q := (((2 : ℤ) - ((o % 5 : ℕ) : ℤ) : ℤ) : ℚ))
  have I2 : Bc74Inv X m0 T T σc.memory := by
    rw [hmem]; exact I1.of_low S (by pj_same) (by pj_same) (by pj_same)
  obtain ⟨dir2, input2, dict2, marks2, -, -, -⟩ := S.env I2.frames
  have tE : X.D.nbr X.c o - 1 = t := by omega
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  refine bfsBatch74_gen (Δ := Δ) (rb := bfsPrivate74 n + bp74Spare n)
    (lv := X.i + 1) (point := X.point) (D := X.D) (t := t) (i := 2 - ((o / 5 : ℕ) : ℤ))
    (j := 2 - ((o % 5 : ℕ) : ℤ)) (mask := X.mask) (dist := X.dK T) (reds := X.reds)
    (by omega) S.valid dict2 dir2 input2 marks2 S.markLe I2.dists
    (Bc74.dK_le T S.hi S.distLe) rl I2.reds (by omega) (by omega) ?_ I2.c91 I2.c92
    (by rw [hmem]; hold_read [tE]) (by rw [hmem]; cell_read [Rat.cast_intCast])
    (by rw [hmem]; cell_read [Rat.cast_intCast]) I2.c96 (by omega)
    (fun u ↦ by rw [hpt]; exact half_adm u) hci hcj two half quarter zero geom hhi
    (fun r hr ↦ hred _ (List.mem_map_of_mem hr))
  intro r hr
  obtain ⟨hrc, -, -⟩ := (mem_cellReds74 S.valid).mp hr
  rw [← S.valid.cellAt_cellOf r, hrc, cellT]
  unfold gridOffsetCell
  exact Prod.ext (by simp only; ring) (by simp only; ring)

theorem bc74Loop_gen (pt : UDG.Spec.Input n) {X : Bc74 n} {m0 : Mem (wordWidth 96 n)}
    (S : Bc74Start X Δ m0)
    (hIn : InputAt m0 (regionBase n .input) fun v ↦ halfCoordinates (pt v)) :
    ∀ (os : List ℕ) (T : List (Fin X.D.C)) (σ : Store (wordWidth 96 n)),
    (∀ o ∈ os, o ∈ cl74Offs) → Bc74Inv X m0 T T σ.memory →
    (T ++ os.flatMap (tgt74 X.D X.c)).Nodup →
    GeneratesAt (Adm (leaves pt) 19) (bc74Loop os) σ
  | [], T, σ, _, _, _ => by
    simp only [bc74Loop]
    exact GeneratesAt.of_noNew (by rfl) σ
  | o :: os, T, σ, hos, I, nd => by
    simp only [bc74Loop]
    have e : T ++ (o :: os).flatMap (tgt74 X.D X.c) =
        (T ++ tgt74 X.D X.c o) ++ os.flatMap (tgt74 X.D X.c) := by
      rw [List.flatMap_cons, List.append_assoc]
    rw [e] at nd
    have nd1 := nd.sublist (List.sublist_append_left _ _)
    refine gseqG rfl (bc74Off_gen pt S hIn rfl (hos o List.mem_cons_self) I nd1)
      (bc74Off_inv S (hos o List.mem_cons_self) I nd1) ?_
    rintro m1 k1 ⟨I1, -⟩ σ1 hm1
    exact bc74Loop_gen pt S hIn os (T ++ tgt74 X.D X.c o) σ1
      (fun o' h ↦ hos o' (List.mem_cons_of_mem _ h)) (hm1 ▸ I1) nd

public theorem bfsCell74_gen (pt : UDG.Spec.Input n) {nb i : ℕ} {point : Fin n → ℝ × ℝ}
    {D : CellDict74 n} {c : Fin D.C} {mask dist : Fin n → ℕ} {stamp : Fin D.C → ℕ}
    {L : List (Fin D.C)} {σ : Store (wordWidth 96 n)}
    (valid : D.Valid point) (dict : BfsDictAt σ.memory D) (dir : Dir74 σ.memory n Δ)
    (input : InputAt σ.memory (regionBase n .input) point)
    (marks : ∀ v : Fin n, Holds σ.memory (bfsSeed74 n + v) (mask v)) (markLe : ∀ v, mask v ≤ 2)
    (dists : ∀ v : Fin n, Holds σ.memory (bfsDist74 n + v) (dist v)) (distLe : ∀ v, dist v ≤ n)
    (hi : i < n)
    (stamps : ∀ t : Fin D.C, Holds σ.memory (bfsPrivate74 n + bp74Stamp n + t) (stamp t))
    (stampLe : ∀ t, stamp t ≤ n)
    (nbLow : bfsPrivate74 n + bp74ListA n ≤ nb)
    (nbHigh : nb + (n + 1) ≤ bfsPrivate74 n + bp74Spare n)
    (listNodup : L.Nodup) (stamped : ∀ t ∈ L, stamp t = i + 1)
    (list : ∀ k (h : k < L.length), Holds σ.memory (nb + k) L[k])
    (fc : Holds σ.memory (bfsPrivate74 n + bp74Frame n) c)
    (fi : Holds σ.memory (bfsPrivate74 n + bp74Frame n + 1) i)
    (fnb : Holds σ.memory (bfsPrivate74 n + bp74Frame n + 2) nb)
    (flen : Holds σ.memory (bfsPrivate74 n + bp74Frame n + 3) L.length)
    (hIn : InputAt σ.memory (regionBase n .input) fun v ↦ halfCoordinates (pt v)) :
    GeneratesAt (Adm (leaves pt) 19) bfsCell74 σ := by
  let X : Bc74 n := ⟨point, D, mask, dist, stamp, c, i, nb, L⟩
  have S : Bc74Start X Δ σ.memory := ⟨valid, dict, dir, input, marks, markLe, dists, distLe, hi,
    stamps, stampLe, nbLow, nbHigh, listNodup, stamped, list, fc, fi, fnb, flen⟩
  unfold bfsCell74
  refine gseq rfl (by rfl) (bc74Head_inv S) ?_
  rintro m1 k1 ⟨I1, -⟩ σ1 hm1
  have nd : ([X.c] ++ cl74Offs.flatMap (tgt74 X.D X.c)).Nodup := cellTouched74_nodup valid c
  exact bc74Loop_gen pt S hIn cl74Offs [X.c] σ1 (fun o h ↦ h) (hm1 ▸ I1) nd

end Cell

section Driver

variable {w : ℕ} {A : Set ℝ}

public theorem whileGhost_gen {G : Type} {slot : ℕ} {body : Stmt} (Inv : G → Mem w → Prop)
    (step : ∀ g m (v : BitVec w), Inv g m → m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 →
      MemSpec body m (fun _ m' ↦ ∃ g', Inv g' m'))
    (gen : ∀ g (σ : Store w) (v : BitVec w), Inv g σ.memory →
      σ.memory (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 → GeneratesAt A body σ)
    {g : G} {σ : Store w} (start : Inv g σ.memory) :
    GeneratesAt A (whileCell slot body) σ := by
  unfold whileCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew rfl σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨m1, r1⟩ := lrac_inv run
  refine GeneratesAt.loop
    (P := fun τ ↦ ∃ g, Inv g τ.memory ∧ τ.reg 6 = τ.memory (BitVec.ofNat w slot)) ?_ ?_
    ⟨g, m1 ▸ start, by rw [r1, m1]⟩
  · rintro τ v ⟨g, hI, hr⟩ ht nz
    rw [hr] at ht
    exact GeneratesAt.seq (gen g τ v hI ht nz) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew rfl σ₂
  · rintro τ v tape c k τ' c' ⟨g, hI, hr⟩ ht nz run
    rw [hr] at ht
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨g', hI'⟩ := MemSpec.reached (step g τ.memory v hI ht nz) r1
      obtain ⟨m2, r2'⟩ := lrac_inv r2
      exact ⟨g', m2 ▸ hI', by rw [r2', m2]⟩

end Driver

section Engine

variable {n Δ k : ℕ}

theorem bs74Pair_gen (pt : UDG.Spec.Input n) {D : CellDict74 n} {mask : Fin n → ℕ}
    {m0 : Mem (wordWidth 96 n)}
    (E : Bs74Env (fun v ↦ halfCoordinates (pt v)) D mask Δ k m0)
    {i cb nb : ℕ} {CL : List (Fin D.C)}
    (LS : Bs74LS (fun v ↦ halfCoordinates (pt v)) D mask i cb nb CL) {r : ℕ}
    {NL : List (Fin D.C)} {st : Fin D.C → ℕ} {σ : Store (wordWidth 96 n)}
    (I : Bs74PI (fun v ↦ halfCoordinates (pt v)) D mask m0 i cb nb CL (r + 1) NL st σ.memory)
    (hidx : CL.length - (r + 1) < CL.length) :
    GeneratesAt (Adm (leaves pt) 19) bs74Pair σ := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  have hr := I.hr
  have cN := E.valid.C_le
  have hi := LS.hi
  have cbnb := LS.cbnb
  have clLen0 : CL.length ≤ D.C := by simpa using LS.clNodup.length_le_card
  have clLen : CL.length ≤ n := clLen0.trans cN
  have nlLen0 : NL.length ≤ D.C := by simpa using I.nlNodup.length_le_card
  have nlLen : NL.length ≤ n := nlLen0.trans cN
  set c := CL[CL.length - (r + 1)] with hc
  have cC := c.isLt
  obtain ⟨dict, -, -, -, -, h193, h228⟩ := E.at I.gf
  obtain ⟨-, -, -, -, -, hF⟩ := bs74_header dict
  unfold bs74Pair
  refine gseq rfl (by rfl) (bs74PairPre_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (r := r + 1) (len := CL.length) (cb := cb) (c := c)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr (by omega) (by omega)
    h193 h228 hF I.fr I.flen I.fcb (I.cl _ hidx)) ?_
  rintro m1 k1 ⟨w0, fr1, rfl⟩ σ1 hm1
  have tr1 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → a ≠ bfsPrivate74 n + bp74Frame n →
      Holds σ.memory a v → Holds m1 a v := fun a v fa la ne h ↦ (fr1 a fa la ne).trans h
  have g1 : Bs74GF m0 m1 := I.gf.of_frame (fun a fa la ha ↦ fr1 a fa la (by omega))
  obtain ⟨dict1, dir1, inp1, marks1, -, -, -⟩ := E.at g1
  rw [← hm1] at dict1 dir1 inp1 marks1 w0 tr1
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact bfsCell74_gen pt (Δ := Δ) (nb := nb) (i := i) (point := fun v ↦ halfCoordinates (pt v))
    (D := D) (c := c) (mask := mask)
    (dist := bs74Dist (fun v ↦ halfCoordinates (pt v)) D mask i (CL.take (CL.length - (r + 1))))
    (stamp := st) (L := NL) E.valid dict1 dir1 inp1 marks1 E.markLe
    (fun v ↦ tr1 _ _ (by have := v.isLt; omega) (by omega) (by have := v.isLt; omega)
      (I.dists v))
    (bs74Dist_le hi _) hi
    (fun t ↦ tr1 _ _ (by have := t.isLt; omega) (by omega) (by have := t.isLt; omega)
      (I.stamps t))
    (fun t ↦ (I.stLe t).trans (by omega)) (by omega) (by omega) I.nlNodup
    (fun t ht ↦ (I.stIff t).mpr ht)
    (fun j h ↦ tr1 _ _ (by omega) (by omega) (by omega) (I.nl j h)) w0
    (tr1 _ _ (by omega) (by omega) (by omega) I.fi) (tr1 _ _ (by omega) (by omega) (by omega) I.fnb)
    (tr1 _ _ (by omega) (by omega) (by omega) I.fnl) inp1

theorem bs74Layer_gen (pt : UDG.Spec.Input n) {D : CellDict74 n} {mask : Fin n → ℕ}
    {m0 : Mem (wordWidth 96 n)}
    (E : Bs74Env (fun v ↦ halfCoordinates (pt v)) D mask Δ k m0)
    {i cb nb : ℕ} {CL : List (Fin D.C)} {st : Fin D.C → ℕ} {σ : Store (wordWidth 96 n)}
    (I : Bs74LI (fun v ↦ halfCoordinates (pt v)) D mask k m0 i cb nb CL st σ.memory)
    (go : CL.length ≠ 0 ∧ i ≠ k) :
    GeneratesAt (Adm (leaves pt) 19) bs74Layer σ := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  have cN := E.valid.C_le
  have clLen0 : CL.length ≤ D.C := by simpa using I.clNodup.length_le_card
  have hik := I.hik
  have kLt := E.kLt
  obtain ⟨hi, -⟩ := bs74_layer_lt I.clMem go.1
  have LS : Bs74LS (fun v ↦ halfCoordinates (pt v)) D mask i cb nb CL :=
    ⟨hi, I.cbnb, I.clNodup, I.clMem⟩
  have cbnb := I.cbnb
  obtain ⟨dict, -, -, -, -, h193, h228⟩ := E.at I.gf
  obtain ⟨-, -, -, -, -, hF⟩ := bs74_header dict
  unfold bs74Layer
  refine gseq rfl (by rfl) (bs74LayerPre_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (len := CL.length) (by omega) (by omega) (by omega)
    (by omega) (by omega) h193 h228 hF I.flen) ?_
  rintro m1 k1 ⟨q3, q6, q31, fr1, rfl⟩ σ1 hm1
  have tr1 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → a ≠ bfsPrivate74 n + bp74Frame n + 3 →
      a ≠ bfsPrivate74 n + bp74Frame n + 6 → Holds σ.memory a v → Holds m1 a v :=
    fun a v fa la n1 n2 h ↦ (fr1 a fa la n1 n2).trans h
  have P0 : Bs74PI (fun v ↦ halfCoordinates (pt v)) D mask m0 i cb nb CL CL.length [] st m1 := by
    refine ⟨I.gf.of_frame (fun a fa la ha ↦ fr1 a fa la (by omega) (by omega)), le_rfl,
      fun v ↦ ?_, fun j h ↦ ?_, tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.fi,
      tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.fnb, q3,
      tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.fcb,
      tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.flen, q6, q31, List.nodup_nil,
      fun t ↦ ?_, fun j h ↦ absurd h (by simp),
      fun t ↦ tr1 _ _ (by have := t.isLt; omega) (by omega) (by have := t.isLt; omega)
        (by have := t.isLt; omega) (I.stamps t), fun t ↦ (I.stLe t).trans (by omega),
      fun t ↦ ⟨fun e ↦ absurd e (by have := I.stLe t; omega), fun h ↦ absurd h (by simp)⟩⟩
    · have := v.isLt
      have e : bs74Dist (fun v ↦ halfCoordinates (pt v)) D mask i
          (CL.take (CL.length - CL.length)) v =
          seedDist (maskedGraph (thresholdGraph (fun v ↦ halfCoordinates (pt v)) 1) mask)
            (maskSeeds mask) i v := by
        unfold bs74Dist bs74New
        rw [Nat.sub_self, List.take_zero, if_neg (fun h ↦ by simp at h)]
      rw [e]
      exact tr1 _ _ (by omega) (by omega) (by omega) (by omega) (I.dists v)
    · rcases cbnb with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        exact tr1 _ _ (by omega) (by omega) (by omega) (by omega) (I.cl j h)
    · rw [Nat.sub_self, List.take_zero]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro v _ h
      unfold bs74New at h
      simp at h
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  refine whileCell_gen
    (Inv := fun r m' ↦ ∃ NL st', Bs74PI (fun v ↦ halfCoordinates (pt v)) D mask m0 i cb nb CL r
      NL st' m')
    (fun r m' h ↦ by
      obtain ⟨NL, st', J⟩ := h
      exact ⟨J.c31, by have := J.hr; omega⟩)
    (fun r m' h ↦ by
      obtain ⟨NL, st', J⟩ := h
      have hidx : CL.length - (r + 1) < CL.length := by have := J.hr; omega
      exact MemSpec.mono (bs74Pair_step E LS J hidx) fun _ _ h ↦ h.1)
    (fun r τ h ↦ by
      obtain ⟨NL, st', J⟩ := h
      have hidx : CL.length - (r + 1) < CL.length := by have := J.hr; omega
      exact bs74Pair_gen pt E LS J hidx) (N := CL.length) ?_
  rw [hm1]
  exact ⟨[], st, P0⟩

theorem bfs74_genEnv (pt : UDG.Spec.Input n) {D : CellDict74 n} {mask : Fin n → ℕ}
    {σ : Store (wordWidth 96 n)}
    (E : Bs74Env (fun v ↦ halfCoordinates (pt v)) D mask Δ k σ.memory) :
    GeneratesAt (Adm (leaves pt) 19) bfs74 σ := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  have cN := E.valid.C_le
  have kLt := E.kLt
  unfold bfs74
  refine gseq rfl (by rfl) (bs74Init_spec E) ?_
  rintro m1 k1 ⟨g1, CL, nd, mem, lst, dst, stp, f1, f2, f4, f5, ck1⟩ σ1 hm1
  have clLen0 : CL.length ≤ D.C := by simpa using nd.length_le_card
  obtain ⟨dict1, -, -, -, depth1, h193, h228⟩ := E.at g1
  obtain ⟨-, -, -, -, -, hF⟩ := bs74_header dict1
  refine gseq hm1 (by rfl) (bs74Flag_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (len := CL.length) (i := 0) (k := k) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) kLt h193 h228 hF f5 f1 depth1) ?_
  rintro m2 k2 ⟨fl, s2, ck2⟩ σ2 hm2
  have tr2 : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n → Holds m1 a v → Holds m2 a v :=
    fun a v la fa h ↦ h.of_same s2 fa la fa
  have LI0 : Bs74LI (fun v ↦ halfCoordinates (pt v)) D mask k σ.memory 0
      (bfsPrivate74 n + bp74ListA n) (bfsPrivate74 n + bp74ListB n) CL (fun _ ↦ 0) m2 :=
    ⟨g1.of_frame (fun a fa la _ ↦ s2.read fa la fa), Nat.zero_le _, Or.inl ⟨rfl, rfl⟩,
      fun v ↦ tr2 _ _ (by omega) (by have := v.isLt; omega) (dst v), nd, mem,
      fun j h ↦ tr2 _ _ (by omega) (by omega) (lst j h), tr2 _ _ (by omega) (by omega) f1,
      tr2 _ _ (by omega) (by omega) f2, tr2 _ _ (by omega) (by omega) f4,
      tr2 _ _ (by omega) (by omega) f5,
      fun t ↦ tr2 _ _ (by omega) (by have := t.isLt; omega) (stp t), fun _ ↦ le_rfl⟩
  have go_of : ∀ (i : ℕ) (m' : Mem (wordWidth 96 n)) (CL' : List (Fin D.C)) (v : BitVec _),
      Holds m' 30 (if CL'.length ≠ 0 ∧ i ≠ k then 1 else 0) →
      m' (BitVec.ofNat _ 30) = some (.word v) → v ≠ 0 → CL'.length ≠ 0 ∧ i ≠ k := by
    intro i m' CL' v fl' hv hz
    by_contra h
    rw [if_neg h] at fl'
    rw [fl'] at hv
    apply hz
    rw [← Value.word.inj (Option.some.inj hv)]
    rfl
  refine whileGhost_gen (G := ℕ)
    (fun i m' ↦ ∃ cb nb CL st, Bs74LI (fun v ↦ halfCoordinates (pt v)) D mask k σ.memory i cb nb
      CL st m' ∧ Holds m' 30 (if CL.length ≠ 0 ∧ i ≠ k then 1 else 0)) ?_ ?_ (g := 0) ?_
  · rintro i m' v ⟨cb, nb, CL', st, J, fl'⟩ hv hz
    exact MemSpec.mono (bs74Layer_step E J (go_of i m' CL' v fl' hv hz)) fun _ _ h ↦ ⟨i + 1, h.1⟩
  · rintro i τ v ⟨cb, nb, CL', st, J, fl'⟩ hv hz
    exact bs74Layer_gen pt E J (go_of i τ.memory CL' v fl' hv hz)
  · rw [hm2]
    exact ⟨_, _, CL, _, LI0, fl⟩

end Engine

section Catalogue

variable {n : ℕ} {point : UDG.Spec.Input n}

@[expose] public def D_bfs : ℕ := 19

public theorem D_bfs_eq : D_bfs = mergeDepth 3 8 := rfl

public theorem bfsEntryAtD_generatesAt {Δ k : ℕ} {mask : Fin n → ℕ}
    {σ : Store (wordWidth 96 n)} (h : BfsEntryAtD Δ point σ.memory mask k) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) D_bfs) bfs74 σ := by
  obtain ⟨D, valid, dict⟩ := h.ready
  exact bfs74_genEnv point (Δ := Δ) (k := k)
    ⟨valid, dict, h.dir, h.input, h.marks, h.maskLe, h.depth, h.depthFits⟩

public theorem bfs74_generatesAt {σ : Store (wordWidth 96 n)}
    (h : BaselineEntry38 point bfs74 σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) D_bfs) bfs74 σ := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  exact bfsEntryAtD_generatesAt e

end Catalogue

#print axioms savedField_gen
#print axioms descQuery_gen
#print axioms bq74Query_gen
#print axioms bq74Scan_gen
#print axioms bq74ProjLoop_gen
#print axioms bq74SetupB_gen
#print axioms bq74Front_gen
#print axioms bq74Back_gen
#print axioms bfsBatch74_gen
#print axioms bfsCell74_gen
#print axioms whileGhost_gen
#print axioms bfsEntryAtD_generatesAt
#print axioms bfs74_generatesAt

end UDG.Ram.BaseNPBfs
