module

public import BeyondBaseNPBfsAudit
public import BinaryRankReportRunsAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPReporter

open UDG.Ram BaseNPLift BaseNPEnvelope BaseNPMergeSafe BaseNPBfs BaselineAudit Set

section Rules

variable {w : ℕ} {A : Set ℝ}

public theorem GeneratesAt.seq_exec {a d : Stmt} {σ : Store w} {Q : Store w → Prop}
    (ha : GeneratesAt A a σ)
    (spec : ∀ (tape : BitTape) (c : ℕ), ∃ (k : ℕ) (σ₁ : Store w),
      Exec tape a σ c k (.normal σ₁ c) ∧ Q σ₁)
    (hd : ∀ σ₁ : Store w, Q σ₁ → GeneratesAt A d σ₁) :
    GeneratesAt A (.seq a d) σ := by
  refine GeneratesAt.seq ha fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨k', σ', run', q⟩ := spec tape c
  obtain rfl := exec_det run run'
  exact hd _ q

end Rules

section Field

variable {w : ℕ} {L : Set ℝ} {d : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ} {R : ℝ}

public theorem goodNode_mode {node : RankArcCacheNode} (hn : GoodNode S E R node)
    (mode : RankArcFieldMode) : GoodField S E R (mode.field node) := by
  cases mode
  · exact hn.1
  · exact hn.2.1
  · exact hn.2.2

public theorem goodField_centres {field : Option (List (ℝ × (ℝ × ℝ)))}
    (good : GoodField S E R field) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) :
    ∀ pieces, field = some pieces → ∀ q ∈ pieces, q.2.1 ∈ Adm L d ∧ q.2.2 ∈ Adm L d :=
  fun pieces eq q mem ↦ hS q.2 (good pieces eq q mem).1

public theorem queryRankArcNodeField_gen {node header xSlot ySlot inheritedSlot centerBase endBase : ℕ}
    {lo hi x : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w}
    (mode : RankArcFieldMode) (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (layout : ArcFieldDescriptorMemory (node + mode.offset) (arcFieldPieceCount field)
      endBase centerBase σ.memory)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w node)))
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
    (good : GoodField S E R field) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (queryRankArcNodeField mode header xSlot ySlot inheritedSlot) σ := by
  unfold queryRankArcNodeField
  refine GeneratesAt.seq_exec (Q := fun s ↦ s.reg 4 = some (.word (BitVec.ofNat w (node + mode.offset)))
      ∧ s.memory = σ.memory) (GeneratesAt.of_noNew (by rfl) σ) (fun tape c ↦ ?_) fun s ⟨reg, mem⟩ ↦ ?_
  · obtain ⟨selected, select, -, dereference, unchanged, -⟩ :=
      selectRankArcNodeDescriptor_steps (tape := tape) (cursor := c) mode pointer layout.capacity
    exact ⟨_, _, select, dereference, unchanged⟩
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by cases mode <;> rfl) σ₂
  exact descQuery_gen field represents positive point (by rw [mem]; exact layout) reg headerFits xFits
    (by rw [mem]; exact xCell) (by rw [mem]; exact radius) endFresh centerFresh
    (by rw [mem]; exact arrays) hx hR zero (goodField_centres good hS)

end Field

section Visit

variable {w : ℕ} {L : Set ℝ} {d : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem queryAndRestore_gen {maxFrames lo hi address childCount vectorBase : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ} {node : RankArcCacheNode} {σ : Store w}
    (mode : RankArcFieldMode) (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase node
      σ.memory)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right)
    (point : x ∈ Icc left right)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w address)))
    (good : GoodNode S E R node) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (queryAndRestoreRankArcField slots mode) σ := by
  obtain ⟨target, represents⟩ := valid mode
  obtain ⟨ends, centers, field, clean⟩ := packed.fields mode
  have scratchIn : slots.radius + 1 ∈ slots.mutable maxFrames := Or.inr (by simp)
  have endsFresh : slots.radius + 1 ∉ Ico ends (ends + arcFieldPieceCount (mode.field node)) :=
    fun mem ↦ disjoint_left.mp clean (Or.inl (Or.inr mem)) scratchIn
  have centersFresh :
      slots.radius + 1 ∉ Ico centers (centers + 2 * arcFieldPieceCount (mode.field node)) :=
    fun mem ↦ disjoint_left.mp clean (Or.inr mem) scratchIn
  have arrays : match mode.field node with
      | none => True
      | some pieces =>
        RealCutMemory (arcSavedEndpoint pieces) ends pieces.length σ.memory ∧
        RedCenterMemory centers (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2)
          σ.memory := by
    generalize mode.field node = f at field ⊢
    cases f <;> exact field.arrays
  unfold queryAndRestoreRankArcField
  refine GeneratesAt.seq ?_ fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  exact queryRankArcNodeField_gen mode (mode.field node) represents positive point
    field.descriptorCells pointer space.headerFits metadata.xFit metadata.queryX metadata.radius
    endsFresh centersFresh arrays (goodNode_mode good mode) hS hx hR zero

public theorem dispatchRankArcVisit_gen {maxFrames lo hi address childCount vectorBase : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ} {node : RankArcCacheNode}
    {stackEnd inherited : BitVec w} {σ : Store w} (avoid contained : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase node
      σ.memory)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right)
    (point : x ∈ Icc left right)
    (flag : σ.reg 7 = some (comparisonWord w contained))
    (frame : RankArcFrameMemory slots.frame (BitVec.ofNat w address) stackEnd inherited σ.memory)
    (good : GoodNode S E R node) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (dispatchRankArcVisit slots avoid) σ := by
  unfold dispatchRankArcVisit
  refine GeneratesAt.seq_exec (Q := fun s ↦ s.reg 4 = some (.word (BitVec.ofNat w address)) ∧
      s.memory = σ.memory) (GeneratesAt.of_noNew (by rfl) σ) (fun tape c ↦ ?_)
      fun s ⟨reg, mem⟩ ↦ ?_
  · obtain ⟨prepared, prep, -, pointer, -, unchanged⟩ :=
      prepareRankArcDispatch_steps (tape := tape) (cursor := c) contained frame packed.children flag
    exact ⟨_, _, prep, pointer, unchanged⟩
  have metadata' : RankArcQueryMetadata slots maxFrames lo hi R x y s.memory := by
    rw [mem]; exact metadata
  have packed' : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase
      node s.memory := by
    rw [mem]; exact packed
  refine GeneratesAt.ite (fun _ ↦ ?_) fun _ _ _ ↦ ?_
  · unfold expandRankArcVisit
    exact GeneratesAt.seq (queryAndRestore_gen .own space metadata' packed' valid positive point reg
      good hS hx hR zero) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  · unfold terminalRankArcVisit
    exact GeneratesAt.seq (queryAndRestore_gen _ space metadata' packed' valid positive point reg
      good hS hx hR zero) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem visitRankArcNode_gen {maxFrames address lo hi count vectorBase : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ} {node : RankArcCacheNode}
    {pending : List (BitVec w × BitVec w)} {inherited : BitVec w} {σ : Store w} (avoid : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address count vectorBase node
      σ.memory)
    (ready : RankArcStackReady slots.stack ((BitVec.ofNat w address, inherited) :: pending) σ)
    (enough : pending.length + 1 ≤ maxFrames)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right)
    (point : x ∈ Icc left right)
    (good : GoodNode S E R node) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (visitRankArcNode slots avoid) σ := by
  unfold visitRankArcNode
  refine GeneratesAt.seq_exec (Q := fun s ↦
      RankArcFrameMemory slots.frame (BitVec.ofNat w address)
        (BitVec.ofNat w (slots.stack + 2 * pending.length)) inherited s.memory ∧
      s.reg 7 = some (comparisonWord w (decide (lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi))) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory s.memory)
    (GeneratesAt.of_noNew (by rfl) σ) (fun tape c ↦ ?_) fun s ⟨frame, flag, update⟩ ↦ ?_
  · obtain ⟨saved, start, frame, -, -, flag, update⟩ :=
      startRankArcPackedVisit_steps (tape := tape) (cursor := c) space metadata packed ready enough
    exact ⟨_, _, start, frame, flag, update⟩
  refine GeneratesAt.ite (fun _ ↦ GeneratesAt.of_noNew (by rfl) s) fun _ _ _ ↦ ?_
  exact dispatchRankArcVisit_gen avoid _ space (metadata.congr update) (packed.congr update) valid
    positive point flag frame good hS hx hR zero

@[expose] public def WorkGood (S : Set (ℝ × ℝ)) (E : Set ℝ) (R : ℝ)
    (pending : List RankArcWork) : Prop :=
  ∀ item ∈ pending, GoodCache S E R item.tree

public theorem visitRankArcWork_gen {maxFrames pieceCap lo hi : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {σ : Store w} (avoid : Bool) (item : RankArcWork)
    (tail : List RankArcWork)
    (space : RankArcQuerySpace w slots maxFrames) (positive : left < right)
    (point : x ∈ Icc left right)
    (live : RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y (item :: tail) σ)
    (good : GoodCache S E R item.tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (visitRankArcNode slots avoid) σ := by
  rcases live with ⟨encoded, ramStack, packedList, metadata, budget, -, -⟩
  cases encoded with
  | nil => cases packedList
  | cons root rawTail =>
    obtain ⟨rootPacked, tailLink⟩ := List.forall₂_cons.mp packedList
    obtain ⟨address, pointer, ancestor, packedTree, validTree, -⟩ := rootPacked
    have rootEq : root = (BitVec.ofNat w address, if item.inheritedHit then 1 else 0) :=
      Prod.ext pointer ancestor
    rw [rootEq] at ramStack
    have oldLength := (rankArcWork_length_le_budget lo hi (item :: tail)).trans budget
    have fits : rawTail.length + 1 ≤ maxFrames := by
      simpa only [List.length_cons, tailLink.length_eq] using oldLength
    rcases item with ⟨depth, tree, inherited⟩
    cases packedTree with
    | leaf packed =>
      exact visitRankArcNode_gen avoid space metadata packed ramStack fits validTree positive point
        good hS hx hR zero
    | branch childAddr packed vectorFits clean cells descend =>
      exact visitRankArcNode_gen avoid space metadata packed ramStack fits validTree.1 positive
        point good.1 hS hx hR zero

end Visit

section Work

variable {S : Set (ℝ × ℝ)} {E : Set ℝ} {R : ℝ}

public theorem stepRankArcWork_good (avoid : Bool) (Rq x y : ℝ) (lo hi : ℕ) {item : RankArcWork}
    {tail next : List RankArcWork} (good : WorkGood S E R (item :: tail))
    (eq : stepRankArcWork avoid Rq x y lo hi item tail = some next) : WorkGood S E R next := by
  have tailGood : WorkGood S E R tail := fun i mem ↦ good i (List.mem_cons_of_mem _ mem)
  have headGood : GoodCache S E R item.tree := good item List.mem_cons_self
  rcases item with ⟨depth, tree, inherited⟩
  cases tree with
  | leaf node =>
    simp only [stepRankArcWork] at eq
    split_ifs at eq <;> (injection eq with eq; subst eq; exact tailGood)
  | branch node last children =>
    simp only [stepRankArcWork] at eq
    split_ifs at eq <;> injection eq with eq <;> subst eq
    all_goals first
      | exact tailGood
      | intro i mem
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp mem
          exact headGood.2 j
        · exact tailGood i mem

end Work

section Range

variable {w : ℕ} {L : Set ℝ} {d : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

@[expose] public def RangeGenInv (slots : RankArcQuerySlots) (maxFrames pieceCap lo hi : ℕ)
    (R left right x y : ℝ) (S : Set (ℝ × ℝ)) (E : Set ℝ) (τ : Store w) : Prop :=
  τ.reg 7 = some (.word 0) ∨
    ∃ pending, RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y pending τ ∧
      WorkGood S E R pending

theorem rangeGenInv_live {slots : RankArcQuerySlots} {maxFrames pieceCap lo hi : ℕ}
    {R left right x y : ℝ} {τ : Store w} {v : BitVec w}
    (inv : RangeGenInv slots maxFrames pieceCap lo hi R left right x y S E τ)
    (test : τ.reg 7 = some (.word v)) (nz : v ≠ 0) :
    ∃ item tail, RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y (item :: tail) τ ∧
      WorkGood S E R (item :: tail) := by
  rcases inv with stop | ⟨pending, live, good⟩
  · rw [stop] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    exact (nz test.symm).elim
  · cases pending with
    | nil =>
      obtain ⟨-, -, -, -, -, -, flag⟩ := live
      rw [test] at flag
      simp [comparisonWord] at flag
      exact (nz flag).elim
    | cons item tail => exact ⟨item, tail, live, good⟩

public theorem queryRankArcRange_gen {maxFrames pieceCap lo hi depth rootAddress : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ}
    {tree : RankThresholdTree RankArcCacheNode depth} {σ : Store w} (avoid : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress tree)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (rootReg : σ.reg 4 = some (.word (BitVec.ofNat w rootAddress)))
    (budget : rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ maxFrames)
    (good : GoodCache S E R tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (queryRankArcRange slots avoid) σ := by
  unfold queryRankArcRange
  refine GeneratesAt.seq_exec (Q := fun s ↦
      RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y [⟨depth, tree, false⟩] s)
    (GeneratesAt.of_noNew (by rfl) σ) (fun tape c ↦ ?_) fun s ready ↦ ?_
  · obtain ⟨initialized, init, ready, -⟩ :=
      initRankArcWork_steps (tape := tape) (cursor := c) space metadata packed valid cap rootReg
        (by simpa [rankArcWorkBudget] using budget)
    exact ⟨_, _, init, ready⟩
  refine GeneratesAt.loop
    (P := RangeGenInv slots maxFrames pieceCap lo hi R left right x y S E)
    (fun τ v inv test nz ↦ ?_) (fun τ v tape c k τ' c' inv test nz run ↦ ?_)
    (Or.inr ⟨_, ready, fun i mem ↦ by
      obtain rfl := List.mem_singleton.mp mem
      exact good⟩)
  · obtain ⟨item, tail, live, workGood⟩ := rangeGenInv_live inv test nz
    exact visitRankArcWork_gen avoid item tail space positive point live
      (workGood item List.mem_cons_self) hS hx hR zero
  · obtain ⟨item, tail, live, workGood⟩ := rangeGenInv_live inv test nz
    obtain ⟨k', out, run', -, follow⟩ :=
      visitRankArcNode_refines (tape := tape) (cursor := c) avoid item tail space positive point live
    obtain rfl := exec_det run run'
    rcases step : stepRankArcWork avoid R x y lo hi item tail with _ | next
    · rw [step] at follow
      exact Or.inl follow.1
    · rw [step] at follow
      exact Or.inr ⟨next, follow.1, stepRankArcWork_good avoid R x y lo hi workGood step⟩

end Range

section Classify

variable {w : ℕ} {L : Set ℝ} {d : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem classifyPackedRankArcRange_gen {maxFrames pieceCap lo hi depth rootSlot rootAddress : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ}
    {tree : RankThresholdTree RankArcCacheNode depth} {σ : Store w}
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress tree)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (rootFits : rootSlot < 2 ^ w) (rootClean : rootSlot ∉ slots.mutable maxFrames)
    (rootCell : σ.memory (BitVec.ofNat w rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (budget : rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ maxFrames)
    (good : GoodCache S E R tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (classifyPackedRankArcRange slots rootSlot) σ := by
  unfold classifyPackedRankArcRange

  refine GeneratesAt.seq_exec (Q := fun s ↦ s.reg 4 = some (.word (BitVec.ofNat w rootAddress)) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory s.memory)
    (GeneratesAt.of_noNew (by rfl) σ) (fun tape c ↦ ?_) fun s ⟨rootReg, firstUpdate⟩ ↦ ?_
  · obtain ⟨first, rootRead, rootReg, firstMemory, -⟩ :=
      loadRankArcControl_exec (tape := tape) (cursor := c) 4 4 rootFits rootCell
    exact ⟨_, _, rootRead, rootReg, fun _ _ _ ↦ by rw [firstMemory]⟩

  refine GeneratesAt.seq_exec (Q := fun t ↦
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory t.memory)
    (queryRankArcRange_gen false space (metadata.congr firstUpdate) (packed.congr firstUpdate) valid
      cap positive point rootReg budget good hS hx hR zero) (fun tape c ↦ ?_)
    fun t coveredMemory ↦ ?_
  · obtain ⟨k, covered, coverRun, -, coverUpdate, -, -⟩ :=
      queryRankArcRange_steps (tape := tape) (cursor := c) false space
        (metadata.congr firstUpdate) (packed.congr firstUpdate) valid cap positive point rootReg budget
    exact ⟨_, _, coverRun, firstUpdate.trans coverUpdate⟩
  refine GeneratesAt.ite (fun _ ↦ ?_) fun _ _ _ ↦ GeneratesAt.of_noNew (by rfl) t

  refine GeneratesAt.seq_exec (Q := fun s ↦ s.reg 4 = some (.word (BitVec.ofNat w rootAddress)) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory s.memory)
    (GeneratesAt.of_noNew (by rfl) t) (fun tape c ↦ ?_) fun s ⟨rootReg, secondUpdate⟩ ↦ ?_
  · obtain ⟨second, secondRead, secondRoot, secondMemory, -⟩ :=
      loadRankArcControl_exec (tape := tape) (cursor := c) (σ := t) 4 4 rootFits
        ((coveredMemory rootSlot rootFits rootClean).trans rootCell)
    exact ⟨_, _, secondRead, secondRoot, fun a afit clean ↦ by rw [secondMemory, coveredMemory a afit clean]⟩
  exact GeneratesAt.seq (queryRankArcRange_gen true space (metadata.congr secondUpdate)
    (packed.congr secondUpdate) valid cap positive point rootReg budget good hS hx hR zero)
    fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

end Classify

section Report

variable {w : ℕ} {L : Set ℝ} {d : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

theorem reportLt_eval' {lo hi : ℕ} (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w lo)) (.word (BitVec.ofNat w hi)) =
      some (.word (if lo < hi then 1 else 0)) := by
  simp [evalWordBinary, comparisonWord, BitVec.ult, Nat.mod_eq_of_lt loFit, Nat.mod_eq_of_lt hiFit]

public theorem reportBody_gen {depth pieceCap P rootAddress bound : ℕ}
    {Lay : BinaryReportLayout} {R left right x y : ℝ}
    {tree : RankThresholdTree RankArcCacheNode depth}
    {total : List (ℕ × ℕ)} {f : ReportFrame} {tail : List ReportFrame} {emitted : List (ℕ × ℕ)}
    {σ : Store w}
    (space : BinaryReportSpace w Lay)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ Lay.maxFrames)
    (ready : BinaryReportReady Lay rootAddress bound R x y tree total (f :: tail) emitted σ)
    (good : GoodCache S E R tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (reportBody Lay) σ := by
  obtain ⟨stack, fit, -, topC, -, -, -, -, rootC, radC, xC, yC, packed, -⟩ := ready
  rcases f with ⟨lo, hi, h⟩
  obtain ⟨loFit, hiFit, hFit, loCell, hiCell, hCell, tailCells⟩ := stack
  have nodup := space.headersNodup
  simp [BinaryReportLayout.headers] at nodup
  obtain ⟨⟨tO, tH, tQ, tQ1⟩, ⟨oH, oQ, oQ1⟩, hQ, hQ1⟩ := nodup
  have apart := space.headersApart
  simp [BinaryReportLayout.headers, BinaryReportLayout.stackArea, BinaryReportLayout.outArea] at apart
  obtain ⟨⟨tMut, tS, tA⟩, ⟨oMut, oS, oA⟩, ⟨hMut, hS', hA⟩, ⟨qMut, qS, qA⟩, q1Mut, q1S, q1A⟩ := apart
  have stackFits := space.stackFits
  have topFits := space.topFits
  have heightFits := space.heightFits
  have boundsFit := space.boundsFit
  have fitLen : tail.length + h ≤ Lay.height := by simpa [FramesFit] using fit.1
  have writesTop : Lay.topSlot ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesHeight : Lay.heightSlot ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesQ : Lay.query.queryBounds ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesQ1 : Lay.query.queryBounds + 1 ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesMut : Lay.query.mutable Lay.maxFrames ⊆ Lay.writes := fun a ha ↦ by
    simp [BinaryReportLayout.writes, ha]
  have readNot {a : ℕ}
      (ha : a ∈ [Lay.rootSlot, Lay.baseSlot, Lay.query.radius, Lay.query.queryX, Lay.query.queryY]) :
      a ∉ Lay.writes := space.readClean a ha
  unfold reportBody

  refine GeneratesAt.seq_exec (Q := fun s ↦ s.reg 1 = some (.word (BitVec.ofNat w lo)) ∧
      s.reg 2 = some (.word (BitVec.ofNat w hi)) ∧ s.reg 3 = some (.word (BitVec.ofNat w h)) ∧
      RankArcMemoryPreserved Lay.writes σ.memory s.memory)
    (GeneratesAt.of_noNew (by rfl) σ) (fun tape c ↦ ?_) fun s1 ⟨r11, r12, r13, pres1⟩ ↦ ?_
  · obtain ⟨s1, pop, r11, r12, r13, m1⟩ := popReportFrame_exec (f := ⟨lo, hi, h⟩) (tail := tail)
      (σ := σ) (tape := tape) (cursor := c) topFits (by omega)
      (by simp only [Set.mem_Ico, not_and, not_lt]; omega) (by simpa using topC)
      ⟨loFit, hiFit, hFit, loCell, hiCell, hCell, tailCells⟩
    refine ⟨_, _, pop, r11, r12, r13, ?_⟩
    rw [m1]
    exact (RankArcMemoryPreserved.write topFits).mono (Set.singleton_subset_iff.mpr writesTop)

  refine GeneratesAt.seq_exec (Q := fun s ↦ s.reg 1 = some (.word (BitVec.ofNat w lo)) ∧
      s.reg 2 = some (.word (BitVec.ofNat w hi)) ∧ s.reg 3 = some (.word (BitVec.ofNat w h)) ∧
      s.memory = s1.memory)
    (GeneratesAt.of_noNew (by rfl) s1) (fun tape c ↦ ?_) fun s2 ⟨r21, r22, r23, m2⟩ ↦ ?_
  · refine ⟨1, s1.writeWord 0 (if lo < hi then 1 else 0),
      Exec.wordBinary .lt 0 1 2 r11 r12 (reportLt_eval' loFit hiFit), ?_⟩
    simp [Store.writeWord, r11, r12, r13]
  refine GeneratesAt.seq (GeneratesAt.ite (fun _ ↦ GeneratesAt.of_noNew (by rfl) s2)
    fun _ _ _ ↦ ?_) fun _ _ _ σ₄ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₄

  refine GeneratesAt.seq_exec (Q := fun s ↦
      s.memory (BitVec.ofNat w Lay.query.queryBounds) = some (.word (BitVec.ofNat w lo)) ∧
      s.memory (BitVec.ofNat w (Lay.query.queryBounds + 1)) = some (.word (BitVec.ofNat w hi)) ∧
      RankArcMemoryPreserved Lay.writes σ.memory s.memory)
    (GeneratesAt.of_noNew (by rfl) s2) (fun tape c ↦ ?_) fun s3 ⟨q3, q13, pres3⟩ ↦ ?_
  · obtain ⟨s3, stage, -, m3⟩ := stageReportQuery_exec (σ := s2) (tape := tape) (cursor := c)
      boundsFit heightFits r21 r22 r23
    refine ⟨_, _, stage, ?_, ?_, ?_⟩
    · rw [m3]
      simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true]
    · rw [m3]
      simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true]
    · rw [m3]
      have pres2 : RankArcMemoryPreserved Lay.writes σ.memory s2.memory := by rw [m2]; exact pres1
      exact ((pres2.write_after writesQ (by omega)).write_after writesQ1 boundsFit).write_after
        writesHeight heightFits

  have rootNotMut : Lay.rootSlot ∉ Lay.query.mutable Lay.maxFrames :=
    fun hm ↦ readNot (a := Lay.rootSlot) (by simp) (writesMut hm)
  have queryMeta : RankArcQueryMetadata Lay.query Lay.maxFrames lo hi R x y s3.memory := by
    refine ⟨boundsFit, space.radiusFit, space.xFit, space.yFit, loFit, hiFit, ?_, q3, q13,
      (pres3 _ space.radiusFit (readNot (by simp))).trans radC,
      (pres3 _ space.xFit (readNot (by simp))).trans xC,
      (pres3 _ space.yFit (readNot (by simp))).trans yC⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact qMut
    · exact q1Mut
    · exact space.metaClean _ (by simp)
    · exact space.metaClean _ (by simp)
    · exact space.metaClean _ (by simp)
  exact GeneratesAt.seq (classifyPackedRankArcRange_gen space.query queryMeta
    (RankArcPackedTreeMemory.mono writesMut (packed.congr pres3)) valid cap positive point
    space.rootFits rootNotMut ((pres3 _ space.rootFits (readNot (by simp))).trans rootC)
    ((probes lo hi).trans budget) good hS hx hR zero) fun _ _ _ σ₄ _ _ ↦
      GeneratesAt.of_noNew (by rfl) σ₄

public theorem reportLoop_gen {depth pieceCap P rootAddress bound : ℕ}
    {Lay : BinaryReportLayout} {R left right x y : ℝ}
    {tree : RankThresholdTree RankArcCacheNode depth}
    {total : List (ℕ × ℕ)} {frames : List ReportFrame} {emitted : List (ℕ × ℕ)} {σ : Store w}
    (space : BinaryReportSpace w Lay)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ Lay.maxFrames) (totalCap : total.length ≤ Lay.outCap)
    (ready : BinaryReportReady Lay rootAddress bound R x y tree total frames emitted σ)
    (good : GoodCache S E R tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (.loop 7 (reportBody Lay)) σ := by
  have live : ∀ (τ : Store w) (v : BitVec w),
      (∃ frames emitted, BinaryReportReady Lay rootAddress bound R x y tree total frames emitted τ) →
      τ.reg 7 = some (.word v) → v ≠ 0 →
      ∃ f tail emitted, BinaryReportReady Lay rootAddress bound R x y tree total (f :: tail) emitted τ := by
    rintro τ v ⟨frames, emitted, ready⟩ test nz
    cases frames with
    | nil =>
      have flag := ready.test
      rw [test] at flag
      simp only [List.length_nil, Nat.mul_zero, Option.some.injEq, Value.word.injEq] at flag
      exact (nz (by rw [flag]; rfl)).elim
    | cons f tail => exact ⟨f, tail, emitted, ready⟩
  refine GeneratesAt.loop
    (P := fun τ ↦ ∃ frames emitted, BinaryReportReady Lay rootAddress bound R x y tree total frames emitted τ)
    (fun τ v inv test nz ↦ ?_) (fun τ v tape c k τ' c' inv test nz run ↦ ?_) ⟨frames, emitted, ready⟩
  · obtain ⟨f, tail, emitted, ready⟩ := live τ v inv test nz
    exact reportBody_gen space valid cap positive point probes budget ready good hS hx hR zero
  · obtain ⟨f, tail, emitted, ready⟩ := live τ v inv test nz
    obtain ⟨k', out, run', -, next, -⟩ := reportBody_step (tape := tape) (cursor := c) space valid cap
      positive point probes budget totalCap ready
    obtain rfl := exec_det run run'
    exact ⟨_, _, next⟩

end Report

section Program

variable {w : ℕ} {L : Set ℝ} {d : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem binaryReportProgram_gen {depth pieceCap P rootAddress lo hi : ℕ}
    {Lay : BinaryReportLayout} {R left right x y : ℝ}
    {tree : RankThresholdTree RankArcCacheNode depth} {σ : Store w}
    (space : BinaryReportSpace w Lay)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ Lay.maxFrames) (capacity : hi - lo ≤ Lay.outCap)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (heightFit : Lay.height < 2 ^ w)
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (heightReg : σ.reg 3 = some (.word (BitVec.ofNat w Lay.height)))
    (outReg : σ.reg 4 = some (.word (BitVec.ofNat w Lay.outBase)))
    (baseCell : σ.memory (BitVec.ofNat w Lay.baseSlot) = some (.word (BitVec.ofNat w Lay.stackBase)))
    (rootCell : σ.memory (BitVec.ofNat w Lay.rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (radiusCell : σ.memory (BitVec.ofNat w Lay.query.radius) = some (.real R))
    (xCell : σ.memory (BitVec.ofNat w Lay.query.queryX) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w Lay.query.queryY) = some (.real y))
    (packed : RankArcPackedTreeMemory Lay.writes σ.memory rootAddress tree)
    (good : GoodCache S E R tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (binaryReportProgram Lay) σ := by
  let report := binaryRankReport (cachedRankArcClassifier R x y tree) Lay.height lo hi
  have stackFits := space.stackFits
  have wordFits := space.wordFits
  have oneFits : 1 < 2 ^ w := by omega
  have writesTop : Lay.topSlot ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesOut : Lay.outSlot ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesStack (k : ℕ) (hk : k < 3) : Lay.stackBase + k ∈ Lay.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.stackArea]
    omega
  have nodup := space.headersNodup
  simp [BinaryReportLayout.headers] at nodup
  have apart := space.headersApart
  simp [BinaryReportLayout.headers, BinaryReportLayout.stackArea, BinaryReportLayout.outArea] at apart
  have tO : Lay.topSlot ≠ Lay.outSlot := nodup.1.1
  have tS := apart.1.2.1
  have topFits := space.topFits
  have outFits := space.outFits
  have oS := apart.2.1.2.1
  have readNot {a : ℕ}
      (ha : a ∈ [Lay.rootSlot, Lay.baseSlot, Lay.query.radius, Lay.query.queryX, Lay.query.queryY]) :
      a ∉ Lay.writes := space.readClean a ha
  have rawLength := binaryRankReport_rawLength_bounds (cachedRankArcClassifier R x y tree) Lay.height lo hi
  unfold binaryReportProgram
  refine GeneratesAt.seq_exec (Q := fun s ↦
      BinaryReportReady Lay rootAddress (lo + hi) R x y tree report.1 [⟨lo, hi, Lay.height⟩] [] s)
    (GeneratesAt.of_noNew (by rfl) σ) (fun tape cursor ↦ ?_) fun s ready ↦
      reportLoop_gen space valid cap positive point probes budget (by simp only [report]; omega) ready
        good hS hx hR zero

  obtain ⟨u1, e1, r15, m1, g1⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 5 7
    space.baseFits baseCell
  let u2 := u1.writeWord 6 1
  have e2 : Exec tape (.prim (.wordConst 6 1)) u1 cursor 1 (.normal u2 cursor) := by
    simpa [u2] using (Exec.wordConst (σ := u1) (tape := tape) (cursor := cursor) 6 oneFits)
  have keep1 (r : Register) (h5 : r ≠ 5) (h7 : r ≠ 7) (h6 : r ≠ 6) : u2.reg r = σ.reg r := by
    simp [u2, Store.writeWord, h6, g1 r h5 h7]
  obtain ⟨u3, e3, r35, g3, m3⟩ := pushFrameWords_exec (σ := u2) (tape := tape) (cursor := cursor)
    (p := Lay.stackBase) (A := BitVec.ofNat w lo) (B := BitVec.ofNat w hi)
    (C := BitVec.ofNat w Lay.height)
    1 2 3 (by decide) (by decide) (by decide) (by simpa [u2, Store.writeWord] using r15) (by simp [u2])
    (by rw [keep1 1 (by decide) (by decide) (by decide)]; exact loReg)
    (by rw [keep1 2 (by decide) (by decide) (by decide)]; exact hiReg)
    (by rw [keep1 3 (by decide) (by decide) (by decide)]; exact heightReg)
  obtain ⟨u4, e4, m4, g4⟩ := storeRankArcControl_exec (σ := u3) (tape := tape) (cursor := cursor)
    (value := BitVec.ofNat w (Lay.stackBase + 3)) 5 7 (by decide) space.topFits r35
  obtain ⟨u5, e5, m5, _⟩ := storeRankArcControl_exec (σ := u4) (tape := tape) (cursor := cursor)
    (value := BitVec.ofNat w Lay.outBase) 4 7 (by decide) space.outFits
    (by rw [g4 4 (by decide), g3 4 (by decide), keep1 4 (by decide) (by decide) (by decide)]
        exact outReg)
  let u6 := u5.writeWord 7 (BitVec.ofNat w 3)
  have e6 : Exec tape (.prim (.wordConst 7 3)) u5 cursor 1 (.normal u6 cursor) :=
    Exec.wordConst 7 wordFits
  have init : Exec tape (initBinaryReport Lay) σ cursor 14 (.normal u6 cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5 e6))))
  have mem6 : u6.memory = fun i ↦
      if i = BitVec.ofNat w Lay.outSlot then some (.word (BitVec.ofNat w Lay.outBase))
      else if i = BitVec.ofNat w Lay.topSlot then some (.word (BitVec.ofNat w (Lay.stackBase + 3)))
      else if i = BitVec.ofNat w (Lay.stackBase + 2) then some (.word (BitVec.ofNat w Lay.height))
      else if i = BitVec.ofNat w (Lay.stackBase + 1) then some (.word (BitVec.ofNat w hi))
      else if i = BitVec.ofNat w Lay.stackBase then some (.word (BitVec.ofNat w lo)) else σ.memory i := by
    simp only [u6, Store.writeWord, m5, m4, m3, u2, m1]
  have pres6 : RankArcMemoryPreserved Lay.writes σ.memory u6.memory := by
    rw [mem6]
    exact (((((RankArcMemoryPreserved.refl _ _).write_after (by simpa using writesStack 0 (by omega))
      (by omega)).write_after (writesStack 1 (by omega)) (by omega)).write_after
      (writesStack 2 (by omega)) (by omega)).write_after writesTop space.topFits).write_after
      writesOut space.outFits
  refine ⟨14, u6, init, ?_⟩
  refine ⟨⟨loFit, hiFit, heightFit, ?_, ?_, ?_, trivial⟩, by simp [FramesFit],
    by simp [FramesWithin], ?_, (pres6 _ space.baseFits (readNot (by simp))).trans baseCell, ?_, trivial,
    by simp [reportFrames, frameReport, report],
    (pres6 _ space.rootFits (readNot (by simp))).trans rootCell,
    (pres6 _ space.radiusFit (readNot (by simp))).trans radiusCell,
    (pres6 _ space.xFit (readNot (by simp))).trans xCell,
    (pres6 _ space.yFit (readNot (by simp))).trans yCell, packed.congr pres6, by simp [u6]⟩
  all_goals
    rw [mem6]
    simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true,
      List.length_nil, List.length_cons, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]

public theorem binaryReportRunsProgram_gen {depth pieceCap P rootAddress lo hi outBaseSlot destSlot : ℕ}
    {Lay : BinaryReportLayout} {R left right x y : ℝ}
    {tree : RankThresholdTree RankArcCacheNode depth} {σ : Store w}
    (space : BinaryReportSpace w Lay)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ Lay.maxFrames) (capacity : hi - lo ≤ Lay.outCap)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (heightFit : Lay.height < 2 ^ w)
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (heightReg : σ.reg 3 = some (.word (BitVec.ofNat w Lay.height)))
    (outReg : σ.reg 4 = some (.word (BitVec.ofNat w Lay.outBase)))
    (baseCell : σ.memory (BitVec.ofNat w Lay.baseSlot) = some (.word (BitVec.ofNat w Lay.stackBase)))
    (rootCell : σ.memory (BitVec.ofNat w Lay.rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (radiusCell : σ.memory (BitVec.ofNat w Lay.query.radius) = some (.real R))
    (xCell : σ.memory (BitVec.ofNat w Lay.query.queryX) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w Lay.query.queryY) = some (.real y))
    (packed : RankArcPackedTreeMemory Lay.writes σ.memory rootAddress tree)
    (good : GoodCache S E R tree) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hx : x ∈ Adm L d) (hR : R ∈ Adm L d) (zero : ((0 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 5)) (binaryReportRunsProgram Lay outBaseSlot destSlot) σ := by
  unfold binaryReportRunsProgram
  exact GeneratesAt.seq (binaryReportProgram_gen space valid cap positive point probes budget capacity
    loFit hiFit heightFit loReg hiReg heightReg outReg baseCell rootCell radiusCell xCell yCell packed
    good hS hx hR zero) fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

end Program

#print axioms GeneratesAt.seq_exec
#print axioms goodNode_mode
#print axioms queryRankArcNodeField_gen
#print axioms queryAndRestore_gen
#print axioms dispatchRankArcVisit_gen
#print axioms visitRankArcNode_gen
#print axioms visitRankArcWork_gen
#print axioms stepRankArcWork_good
#print axioms queryRankArcRange_gen
#print axioms classifyPackedRankArcRange_gen
#print axioms reportBody_gen
#print axioms reportLoop_gen
#print axioms binaryReportProgram_gen
#print axioms binaryReportRunsProgram_gen

end UDG.Ram.BaseNPReporter
