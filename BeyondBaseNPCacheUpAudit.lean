module

public import BeyondBaseNPOwnEnvAudit
public import Cache74UpAudit
public import ArcFieldDescriptorQueryRamAudit
import all IndexedLowerArcRamAudit
import all ArcEndpointSearchRamAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPCacheUp

open UDG.Ram BaseNPLift BaseNPEnvelope BaseNPMergeSafe BaseNPOwnEnv BaselineAudit Set

section Flat

variable {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ)
  {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem goodCache_kids {x : RankRouteNode A}
    (hx : GoodCache S E R (x.cache start stop center R lo hi)) :
    ∀ y ∈ rankRouteKids start stop x, GoodCache S E R (y.cache start stop center R lo hi) := by
  obtain ⟨h, tr, es⟩ := x
  cases tr with
  | leaf _ => simp [rankRouteKids]
  | branch interval last ch =>
    intro y mem
    simp only [rankRouteKids, List.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    exact hx.2 i

public theorem flatCache_good_of_root {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A)
    (root : GoodCache S E R (buildRankArcCacheList start stop center R lo hi tree recs)) :
    ∀ x ∈ rankRouteFlat start stop tree recs,
      GoodCache S E R (x.cache start stop center R lo hi) :=
  bfsForest_invariant _ (fun x : RankRouteNode A ↦ GoodCache S E R (x.cache start stop center R lo hi))
    (fun _ hx ↦ goodCache_kids start stop center R lo hi hx) _ _ (by
      intro x mem
      obtain rfl := List.mem_singleton.mp mem
      exact root)

public theorem flatCache_good {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : hi ∈ E) :
    ∀ x ∈ rankRouteFlat start stop tree recs,
      GoodCache S E R (x.cache start stop center R lo hi) :=
  flatCache_good_of_root start stop center R lo hi tree recs
    (buildRankArcCacheList_good (S := S) (E := E) (R := R) start stop center lo hi tree recs hc hhi)

public theorem flat_kid_mem {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    {x y : RankRouteNode A} (hx : x ∈ rankRouteFlat start stop tree recs)
    (hy : y ∈ rankRouteKids start stop x) : y ∈ rankRouteFlat start stop tree recs := by
  have e := rankRouteFlat_eq_cons start stop tree recs
  rw [e]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx, hy⟩)

public theorem upFields_good {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : hi ∈ E) {x : RankRouteNode A}
    (hx : x ∈ rankRouteFlat start stop tree recs) :
    GoodNode S E R (x.value start stop center R lo hi) ∧
      (∀ f ∈ upCoverFields start stop center R lo hi x, GoodField S E R f) ∧
      (∀ f ∈ upHitFields start stop center R lo hi x, GoodField S E R f) := by
  have all := flatCache_good (S := S) (E := E) start stop center R lo hi tree recs hc hhi
  refine ⟨(all x hx).root, ?_, ?_⟩
  · intro f mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    exact (all y (flat_kid_mem start stop tree recs hx hy)).root.2.1
  · intro f mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    exact (all y (flat_kid_mem start stop tree recs hx hy)).root.2.2

end Flat

section NodeUp

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem GeneratesAt.seq_memSpec {A : Set ℝ} {a b : Stmt} {σ : Store w}
    {P : ℕ → Mem w → Prop} (ha : GeneratesAt A a σ) (spec : MemSpec a σ.memory P)
    (k : ∀ (σ' : Store w) (n : ℕ), P n σ'.memory → GeneratesAt A b σ') :
    GeneratesAt A (.seq a b) σ :=
  GeneratesAt.seq ha fun _ _ _ σ₁ _ run ↦ k σ₁ _ (MemSpec.reached spec run)

public theorem nodeMergeOwn_gen {H W a eO cO ae ac se sc oe oc scrCap outCap : ℕ}
    {R lo hi : ℝ} {q p : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap)
    (hdrAbove : W + 17 ≤ a) (eAbove : a + 13 ≤ eO) (cAbove : a + 13 ≤ cO)
    (eBelow : eO + q.length ≤ ae) (cBelow : cO + 2 * q.length ≤ ae)
    (accRoom : p.length ≤ outCap) (room : 2 * (q.length + p.length) ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (aCell : σ.memory (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (ownCount : σ.memory (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w q.length)))
    (desc : ArcFieldDescriptorMemory (a + 4) q.length eO cO σ.memory)
    (ownWords : ArcRecordWords σ.memory eO cO q)
    (ownValid : ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi q)
    (acc : FoldAccMemory σ.memory H ae ac R lo hi (some p))
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodQ : GoodPieces S E R q) (goodP : GoodPieces S E R p) :
    GeneratesAt (Adm L (mergeDepth d e)) (nodeMergeOwn H W) σ := by
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := space
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  obtain ⟨flag, count, words, g, gValid⟩ := acc
  obtain ⟨f, fValid⟩ := ownValid
  obtain ⟨cap, d0, d1, d2⟩ := desc
  unfold nodeMergeOwn
  refine GeneratesAt.seq_spec (by rfl) (derefWordCell_spec (p := a) (off := 5) (dst := H + 3)
    aCell (by rw [show a + 5 = a + 4 + 1 by omega]; exact d1)) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨-, m₁⟩ := h₁
  refine GeneratesAt.seq_spec (by rfl) (derefWordCell_spec (p := a) (off := 6) (dst := H + 4)
    (by rw [m₁]; cell_read) (by rw [m₁, show a + 6 = a + 4 + 2 by omega]; cell_read))
    fun σ₂ k₂ h₂ ↦ ?_
  obtain ⟨-, m₂⟩ := h₂
  refine GeneratesAt.seq_spec (by rfl) (copyWordCell_spec (src := H + 14) (dst := H + 5)
    (by rw [m₂, m₁]; cell_read)) fun σ₃ k₃ h₃ ↦ ?_
  obtain ⟨-, m₃⟩ := h₃
  refine GeneratesAt.seq_spec (by rfl) (copyWordCell_spec (src := H + 12) (dst := H + 6)
    (by rw [m₃, m₂, m₁]; cell_read)) fun σ₄ k₄ h₄ ↦ ?_
  obtain ⟨-, m₄⟩ := h₄
  refine GeneratesAt.seq_spec (by rfl) (copyWordCell_spec (src := H + 13) (dst := H + 7)
    (by rw [m₄, m₃, m₂, m₁]; cell_read)) fun σ₅ k₅ h₅ ↦ ?_
  obtain ⟨-, m₅⟩ := h₅
  rw [m₄, m₃, m₂, m₁] at m₅
  exact cbPairMerge_gen (wantMin := true) (aE := eO) (aC := cO) (bE := ae) (bC := ac) (A := q) (B := p)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) scrOrdered (by omega) room fValid gValid
    (by rw [m₅]; cell_read) (by rw [m₅]; cell_read) (by rw [m₅]; cell_read) (by rw [m₅]; cell_read)
    (by rw [m₅]; cell_read) (by rw [m₅]; cell_read) (by rw [m₅]; cell_read) (by rw [m₅]; cell_read)
    (by rw [m₅]; cell_read) (by rw [m₅]; cell_read)
    (ArcRecordWords.congr (fun s hs ↦ by
      rw [m₅]; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) ownWords)
    (ArcRecordWords.congr (fun s hs ↦ by
      rw [m₅]; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) words)
    hS hR hE two four hlo goodQ goodP

public theorem nodeFinish_gen {H W off a t ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {own agg : Option (List (ℝ × (ℝ × ℝ)))} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (hdrAbove : W + 17 ≤ a) (topBelow : t ≤ ae)
    (accRoom : arcFieldPieceCount agg ≤ outCap)
    (scrRoom : 2 * (arcFieldPieceCount own + arcFieldPieceCount agg) ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (aCell : σ.memory (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (ownMem : NodeFieldMemory σ.memory (a + 4) (a + 13) t R lo hi own)
    (accMem : FoldAccMemory σ.memory H ae ac R lo hi agg)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodOwn : GoodField S E R own) (goodAgg : GoodField S E R agg) :
    GeneratesAt (Adm L (mergeDepth d e)) (nodeFinish H W off) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨eO, cO, packed, he, hc, arrays⟩ := ownMem
  unfold nodeFinish
  cases agg with
  | none =>
    exact GeneratesAt.ite_cell (by omega) accMem (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ)
      fun nz _ _ ↦ (nz rfl).elim
  | some p =>
    refine GeneratesAt.ite_cell (by omega) accMem.1
      (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ) fun _ τ hτ ↦ ?_
    refine GeneratesAt.seq_spec (by rfl) (derefWordCell_spec (p := a) (off := 4) (dst := H + 2)
      (by rw [hτ]; exact aCell) (by rw [hτ]; exact packed.descriptorCells.countCell))
      fun σ₁ k₁ h₁ ↦ ?_
    obtain ⟨-, m₁⟩ := h₁
    rw [hτ] at m₁
    cases own with
    | none =>
      exact GeneratesAt.ite_cell (by omega) (by rw [m₁]; cell_read)
        (fun _ τ' _ ↦ GeneratesAt.of_noNew (by rfl) τ') fun nz _ _ ↦ (nz rfl).elim
    | some q =>
      obtain ⟨-, qWords, -, -⟩ := packed.records
      obtain ⟨eBelow, cBelow, gq, qValid⟩ := arrays q rfl
      refine GeneratesAt.ite_cell (by omega) (by rw [m₁]; cell_read)
        (fun _ τ' _ ↦ GeneratesAt.of_noNew (by rfl) τ') fun _ τ' hτ' ↦ ?_
      rw [m₁] at hτ'
      have pRoom : p.length ≤ outCap := accRoom
      obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
      obtain ⟨f1, f2, f3, f4⟩ := accMem
      obtain ⟨cap, d0, d1, d2⟩ := packed.descriptorCells
      refine GeneratesAt.seq (nodeMergeOwn_gen (q := q) (p := p) (eO := eO) (cO := cO) space hdrAbove
        he hc (by omega) (by omega) accRoom scrRoom
        ⟨by rw [hτ']; cell_read, by rw [hτ']; cell_read, by rw [hτ']; cell_read,
          by rw [hτ']; cell_read, by rw [hτ']; cell_read, by rw [hτ']; cell_read,
          by rw [hτ']; cell_read, by rw [hτ']; cell_read⟩
        (by rw [hτ']; cell_read) (by rw [hτ']; cell_read)
        ⟨cap, by rw [hτ']; cell_read, by rw [hτ']; cell_read, by rw [hτ']; cell_read⟩
        (ArcRecordWords.congr (fun s hs ↦ by
          rw [hτ']; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) qWords) ⟨gq, qValid⟩
        ⟨by rw [hτ']; cell_read, by rw [hτ']; cell_read, ArcRecordWords.congr (fun s hs ↦ by
          rw [hτ']; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) f3, f4⟩
        hS hR hE two four hlo (goodOwn q rfl) (goodAgg p rfl))
        fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem cacheNodeUp_gen {H W a t vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {own : Option (List (ℝ × (ℝ × ℝ)))} {fsC fsH : List (Option (List (ℝ × (ℝ × ℝ))))}
    {addr : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (positive : lo < hi) (hdrAbove : W + 17 ≤ a) (hdrBelow : a + 13 ≤ t)
    (sameLength : fsH.length = fsC.length)
    (ptrAbove : a + 13 ≤ vb) (ptrBelow : vb + fsC.length ≤ t)
    (coverAccRoom : ∀ j ≤ fsC.length,
      arcFieldPieceCount (foldArcChildMax R lo (fsC.take j)) ≤ outCap)
    (coverScrRoom : ∀ j < fsC.length, 2 * (arcFieldPieceCount (foldArcChildMax R lo (fsC.take j)) +
      arcFieldPieceCount (fsC.getD j none)) ≤ scrCap)
    (hitAccRoom : ∀ j ≤ fsH.length,
      arcFieldPieceCount (foldArcChildMin R lo (fsH.take j)) ≤ outCap)
    (hitScrRoom : ∀ j < fsH.length, 2 * (arcFieldPieceCount (foldArcChildMin R lo (fsH.take j)) +
      arcFieldPieceCount (fsH.getD j none)) ≤ scrCap)
    (coverMergeRoom : 2 * (arcFieldPieceCount own +
      arcFieldPieceCount (foldArcChildMax R lo fsC)) ≤ scrCap)
    (hitMergeRoom : 2 * (arcFieldPieceCount own +
      arcFieldPieceCount (foldArcChildMin R lo fsH)) ≤ scrCap)
    (coverOut : arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) ≤ outCap)
    (hitOut : arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH)) ≤ outCap)
    (dataRoom : t + 3 * (arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) +
      arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH))) ≤ ae)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (aCell : σ.memory (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (tCell : σ.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)))
    (countCell : σ.memory (BitVec.ofNat w (a + 2)) = some (.word (BitVec.ofNat w fsC.length)))
    (vbCell : σ.memory (BitVec.ofNat w (a + 3)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fsC.length,
      σ.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (coverKids : ∀ j < fsC.length,
      FoldChildMemory σ.memory (a + 13) t (addr j + 7) R lo hi (fsC.getD j none))
    (hitKids : ∀ j < fsC.length,
      FoldChildMemory σ.memory (a + 13) t (addr j + 10) R lo hi (fsH.getD j none))
    (ownMem : NodeFieldMemory σ.memory (a + 4) (a + 13) t R lo hi own)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodOwn : GoodField S E R own) (goodC : ∀ f ∈ fsC, GoodField S E R f)
    (goodH : ∀ f ∈ fsH, GoodField S E R f) :
    GeneratesAt (Adm L (mergeDepth d e)) (cacheNodeUp H W) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  have aeT : t ≤ ae := by omega
  unfold cacheNodeUp
  refine GeneratesAt.seq_spec (by rfl) (nodeUpHeader_spec (by omega) (by omega) aCell countCell
    vbCell) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨c18, c19, keep1, -⟩ := h₁
  refine GeneratesAt.ite_cell (by omega) c18 (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ)
    fun nz τ hτ ↦ ?_
  have hL : fsC ≠ [] := by
    rintro rfl
    exact nz rfl
  rw [← hτ] at c18 c19 keep1
  have frame1 : FoldFrame H W ae oc outCap σ.memory τ.memory :=
    ⟨fun i fi ci wi ↦ keep1.read fi (Nat.zero_le _) (Or.inr (by omega)),
      keep1.same (Nat.zero_le _) (Or.inl (by omega)), keep1.same (Nat.zero_le _) (Or.inl (by omega)),
      keep1.same (Nat.zero_le _) (Or.inr (by omega))⟩
  have win1 : Same (a + 4) t σ.memory τ.memory := keep1.same (Nat.zero_le _) (Or.inr (by omega))
  have ctrl1 := control.frame (by omega) frame1
  have ptrs1 : ∀ j < fsC.length,
      τ.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))) := fun j hj ↦ by
    rw [keep1.read (by omega) (Nat.zero_le _) (Or.inr (by omega))]; exact ptrs j hj
  have kidsC1 : ∀ j < fsC.length,
      FoldChildMemory τ.memory (W + 17) ae (addr j + 7) R lo hi (fsC.getD j none) := fun j hj ↦
    ((coverKids j hj).frame (win1.mono (by omega) le_rfl)).widen (by omega) aeT
  unfold nodeUpBranch

  refine GeneratesAt.seq_memSpec (cbFoldMax_gen (off := 7) (vb := vb) (addr := addr) space positive
      hL (by omega) (by omega) coverAccRoom coverScrRoom ctrl1 c18 c19 ptrs1 kidsC1
      hS hR hE two four hlo goodC)
    (cbFoldMax_spec (off := 7) (vb := vb) (addr := addr) space positive hL (by omega) (by omega)
      coverAccRoom coverScrRoom ctrl1 c18 c19 ptrs1 kidsC1) fun σ₂ k₂ h₂ ↦ ?_
  obtain ⟨acc2, frame2, -⟩ := h₂
  have win2 : Same (a + 4) t σ.memory σ₂.memory :=
    win1.trans (frame2.keeps.same (by omega) (Or.inl (by omega)))
  have low2 : NodeUpLow H W σ.memory σ₂.memory :=
    (NodeUpLow.of_foldFrame (by omega) frame1).trans (NodeUpLow.of_foldFrame (by omega) frame2)
  have aggCRoom : arcFieldPieceCount (foldArcChildMax R lo fsC) ≤ outCap := by
    have := coverAccRoom fsC.length le_rfl
    rwa [List.take_length] at this
  have ctrl2 := control.of_nodeLow (by omega) low2
  have aCell2 : σ₂.memory (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)) := by
    cell_read [low2.node.read]
  have tCell2 : σ₂.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)) := by
    cell_read [frame2.gap.read, keep1.read]
  have own2 : NodeFieldMemory σ₂.memory (a + 4) (a + 13) t R lo hi own :=
    ownMem.frame (win2.mono le_rfl (by omega)) (win2.mono (by omega) le_rfl)

  refine GeneratesAt.seq_memSpec (nodeFinish_gen (off := 7) space ctrl hdrAbove aeT aggCRoom
      coverMergeRoom ctrl2 aCell2 own2 acc2 hS hR hE two four hlo goodOwn (cbFoldMax_good goodC))
    (nodeFinish_spec (off := 7) space ctrl positive (by omega) (by omega) hdrAbove hdrBelow aggCRoom
      coverMergeRoom coverOut (by omega) ctrl2 aCell2 tCell2 own2 acc2) fun σ₃ k₃ h₃ ↦ ?_
  obtain ⟨t₁, ht1, ht1', c22, cover3, keep3, same3, low3, -⟩ := h₃
  have low3' : NodeUpLow H W σ.memory σ₃.memory := low2.trans low3

  refine GeneratesAt.seq_spec (by rfl) (nodeUpHeader_spec (a := a) (vb := vb) (L := fsH.length)
    (by omega) (by omega)
    (by cell_read [low3'.node.read])
    (by rw [sameLength]; cell_read [keep3.read, frame2.keeps.read, keep1.read])
    (by cell_read [keep3.read, frame2.keeps.read, keep1.read])) fun σ₄ k₄ h₄ ↦ ?_
  obtain ⟨c18', c19', keep4, -⟩ := h₄
  have frame4 : FoldFrame H W ae oc outCap σ₃.memory σ₄.memory :=
    ⟨fun i fi ci wi ↦ keep4.read fi (Nat.zero_le _) (Or.inr (by omega)),
      keep4.same (Nat.zero_le _) (Or.inl (by omega)),
      keep4.same (Nat.zero_le _) (Or.inl (by omega)),
      keep4.same (Nat.zero_le _) (Or.inr (by omega))⟩
  have low4 : NodeUpLow H W σ.memory σ₄.memory := low3'.trans (NodeUpLow.of_foldFrame (by omega) frame4)
  have win4 : Same (a + 13) t σ.memory σ₄.memory :=
    (win2.mono (by omega) le_rfl).trans ((same3.mono (by omega) le_rfl).trans
      (keep4.same (Nat.zero_le _) (Or.inr (by omega))))
  have ctrl4 := control.of_nodeLow (by omega) low4
  have ptrs4 : ∀ j < fsH.length,
      σ₄.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))) := fun j hj ↦ by
    rw [win4.read (by omega) (by omega) (by omega)]; exact ptrs j (by omega)
  have kidsH4 : ∀ j < fsH.length,
      FoldChildMemory σ₄.memory (W + 17) ae (addr j + 10) R lo hi (fsH.getD j none) := fun j hj ↦
    ((hitKids j (by omega)).frame win4).widen (by omega) aeT

  refine GeneratesAt.seq_memSpec (cbFoldMin_gen (off := 10) (vb := vb) (addr := addr) space positive
      (by omega) (by omega) hitAccRoom hitScrRoom ctrl4 c18' c19' ptrs4 kidsH4
      hS hR hE two four hlo goodH)
    (cbFoldMin_spec (off := 10) (vb := vb) (addr := addr) space positive (by omega) (by omega)
      hitAccRoom hitScrRoom ctrl4 c18' c19' ptrs4 kidsH4) fun σ₅ k₅ h₅ ↦ ?_
  obtain ⟨acc5, frame5, -⟩ := h₅
  have low5 : NodeUpLow H W σ.memory σ₅.memory := low4.trans (NodeUpLow.of_foldFrame (by omega) frame5)
  have win5 : Same (a + 13) t σ.memory σ₅.memory :=
    win4.trans (frame5.keeps.same (by omega) (Or.inl (by omega)))
  have desc5 : Same (a + 4) (a + 4 + 3) σ.memory σ₅.memory :=
    (win2.mono le_rfl (by omega)).trans ((keep3.same (by omega) (Or.inl (by omega))).trans
      ((keep4.same (Nat.zero_le _) (Or.inr (by omega))).trans
        (frame5.keeps.same (by omega) (Or.inl (by omega)))))
  have aggHRoom : arcFieldPieceCount (foldArcChildMin R lo fsH) ≤ outCap := by
    have := hitAccRoom fsH.length le_rfl
    rwa [List.take_length] at this

  exact nodeFinish_gen (off := 10) (t := t₁) space ctrl hdrAbove (by omega) aggHRoom hitMergeRoom
    (control.of_nodeLow (by omega) low5) (by cell_read [low5.node.read])
    ((ownMem.frame desc5 win5).mono_top ht1) acc5 hS hR hE two four hlo goodOwn (cbFoldMin_good goodH)

public theorem cacheNodeUp_safe {H W a t vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {own : Option (List (ℝ × (ℝ × ℝ)))} {fsC fsH : List (Option (List (ℝ × (ℝ × ℝ))))}
    {addr : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (positive : lo < hi) (hdrAbove : W + 17 ≤ a) (hdrBelow : a + 13 ≤ t)
    (sameLength : fsH.length = fsC.length)
    (ptrAbove : a + 13 ≤ vb) (ptrBelow : vb + fsC.length ≤ t)
    (coverAccRoom : ∀ j ≤ fsC.length,
      arcFieldPieceCount (foldArcChildMax R lo (fsC.take j)) ≤ outCap)
    (coverScrRoom : ∀ j < fsC.length, 2 * (arcFieldPieceCount (foldArcChildMax R lo (fsC.take j)) +
      arcFieldPieceCount (fsC.getD j none)) ≤ scrCap)
    (hitAccRoom : ∀ j ≤ fsH.length,
      arcFieldPieceCount (foldArcChildMin R lo (fsH.take j)) ≤ outCap)
    (hitScrRoom : ∀ j < fsH.length, 2 * (arcFieldPieceCount (foldArcChildMin R lo (fsH.take j)) +
      arcFieldPieceCount (fsH.getD j none)) ≤ scrCap)
    (coverMergeRoom : 2 * (arcFieldPieceCount own +
      arcFieldPieceCount (foldArcChildMax R lo fsC)) ≤ scrCap)
    (hitMergeRoom : 2 * (arcFieldPieceCount own +
      arcFieldPieceCount (foldArcChildMin R lo fsH)) ≤ scrCap)
    (coverOut : arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) ≤ outCap)
    (hitOut : arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH)) ≤ outCap)
    (dataRoom : t + 3 * (arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) +
      arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH))) ≤ ae)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (aCell : σ.memory (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (tCell : σ.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)))
    (countCell : σ.memory (BitVec.ofNat w (a + 2)) = some (.word (BitVec.ofNat w fsC.length)))
    (vbCell : σ.memory (BitVec.ofNat w (a + 3)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fsC.length,
      σ.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (coverKids : ∀ j < fsC.length,
      FoldChildMemory σ.memory (a + 13) t (addr j + 7) R lo hi (fsC.getD j none))
    (hitKids : ∀ j < fsC.length,
      FoldChildMemory σ.memory (a + 13) t (addr j + 10) R lo hi (fsH.getD j none))
    (ownMem : NodeFieldMemory σ.memory (a + 4) (a + 13) t R lo hi own)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodOwn : GoodField S E R own) (goodC : ∀ f ∈ fsC, GoodField S E R f)
    (goodH : ∀ f ∈ fsH, GoodField S E R f) :
    MemSpec (cacheNodeUp H W) σ.memory (fun _ m' ↦ ∃ t',
      NodeFieldMemory m' (a + 7) (a + 13) t' R lo hi
        (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) ∧
      NodeFieldMemory m' (a + 10) (a + 13) t' R lo hi
        (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH))) ∧
      GeneratesAt (Adm L (mergeDepth d e)) (cacheNodeUp H W) σ ∧
      GoodField S E R (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) ∧
      GoodField S E R (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH)) :=
  ⟨MemSpec.mono (cacheNodeUp_spec space ctrl positive hdrAbove hdrBelow sameLength ptrAbove ptrBelow
      coverAccRoom coverScrRoom hitAccRoom hitScrRoom coverMergeRoom hitMergeRoom coverOut hitOut
      dataRoom control aCell tCell countCell vbCell ptrs coverKids hitKids ownMem)
      fun _ _ h ↦ by
        obtain ⟨t', -, -, -, -, cover, hit, -⟩ := h
        exact ⟨t', cover, hit⟩,
    cacheNodeUp_gen space ctrl positive hdrAbove hdrBelow sameLength ptrAbove ptrBelow
      coverAccRoom coverScrRoom hitAccRoom hitScrRoom coverMergeRoom hitMergeRoom coverOut hitOut
      dataRoom control aCell tCell countCell vbCell ptrs coverKids hitKids ownMem
      hS hR hE two four hlo goodOwn goodC goodH,
    mergeArcFieldMin_good lo _ _ goodOwn (cbFoldMax_good goodC),
    mergeArcFieldMin_good lo _ _ goodOwn (cbFoldMin_good goodH)⟩

end NodeUp

section UpLoop

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem cacheUpBody_gen {G H W nb t0 ae ac se sc oe oc scrCap outCap cap : ℕ}
    {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ} {R lo hi : ℝ}
    {depth : ℕ} {tree : RankThresholdTree (ℕ × ℕ) depth} {recs : List A}
    {Fl : List (RankRouteNode A)} {vb : ℕ → ℕ} {m₀ : Mem w} {σ : Store w} {i : ℕ}
    (hFl : Fl = rankRouteFlat start stop tree recs)
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loop : W + 17 ≤ G) (above : G + 2 ≤ nb) (positive : lo < hi)
    (dataAbove : nb + 13 * Fl.length ≤ t0)
    (dataRoom : t0 + 3 * (Fl.map (upDataWeight start stop center R lo hi)).sum ≤ ae)
    (caps : ∀ x ∈ Fl, UpTreeCaps R lo hi cap (x.cache start stop center R lo hi))
    (outLe : cap ≤ outCap) (scrLe : 4 * cap ≤ scrCap)
    (control : FoldControl m₀ H lo R ae ac se sc oe oc)
    (input : ∀ k x, Fl[k]? = some x →
      UpNodeInput m₀ start stop center R lo hi Fl nb t0 (vb k) k x)
    (inv : UpLoopInv start stop center R lo hi Fl G H W nb t0 (oc + 2 * outCap) m₀ (i + 1) σ.memory)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : hi ∈ E)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e) :
    GeneratesAt (Adm L (mergeDepth d e)) (cacheUpBody G H W) σ := by
  obtain ⟨iLe, cntCell, ptrCell, frame, t, t0t, tLe, tCell, done⟩ := inv
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fitsZ⟩ := sp
  have iLt : i < Fl.length := by omega
  obtain ⟨x, at_i⟩ : ∃ x, Fl[i]? = some x := ⟨Fl[i], List.getElem?_eq_getElem iLt⟩
  have sumLe := drop_sum_le (upDataWeight start stop center R lo hi) Fl (i + 1)
  have step := sum_drop_step (upDataWeight start stop center R lo hi) at_i
  have sumLe' := drop_sum_le (upDataWeight start stop center R lo hi) Fl i
  have xMem : x ∈ Fl := List.mem_of_getElem? at_i
  have capsX := caps x xMem
  have validX : RankArcNodeFieldsValid R lo hi (x.value start stop center R lo hi) :=
    RankArcTreeFieldsValid.rootValid capsX.valid
  have inp := input i x at_i
  have vA := inp.vbAbove
  have vB := inp.vbBelow
  obtain ⟨cAcc, cScr, hAcc, hScr, cMerge, hMerge, cOut, hOut⟩ :=
    upCaps_room start stop center R lo hi capsX outLe scrLe
  obtain ⟨vC, vH⟩ := upValue_eq start stop center R lo hi x
  have gx : upDataWeight start stop center R lo hi x =
      arcFieldPieceCount (x.value start stop center R lo hi).cover +
        arcFieldPieceCount (x.value start stop center R lo hi).hit := rfl
  have lenC := upCoverFields_length start stop center R lo hi x
  have lenH := upHitFields_length start stop center R lo hi x

  obtain ⟨goodNode, goodC, goodH⟩ := upFields_good (S := S) (E := E) start stop center R lo hi tree
    recs hc hhi (by rw [← hFl]; exact xMem)
  unfold cacheUpBody
  refine GeneratesAt.seq_spec (by rfl) (cacheUpHead_spec (i := i) ctrl loop above (by omega) cntCell
    ptrCell) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨c0, c1, c21, hKeep, hLow, hBases, hTop, hGap, hMid, -⟩ := h₁
  have fr01 : UpFrame G H W nb Fl.length t0 (oc + 2 * outCap) m₀ σ₁.memory :=
    frame.trans (UpFrame.of_low above (by omega) hKeep hLow hBases hGap hMid)
  have hdrI := fr01.hdr i iLt
  have kidsAt : ∀ j < x.childCount start stop, ∃ y,
      (rankRouteKids start stop x)[j]? = some y ∧
      Fl[bfsFirstChild (rankRouteKids start stop) Fl i + j]? = some y ∧
      i < bfsFirstChild (rankRouteKids start stop) Fl i := by
    intro j hj
    obtain ⟨y, hy⟩ : ∃ y, (rankRouteKids start stop x)[j]? = some y :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    refine ⟨y, hy, ?_, ?_⟩
    · subst hFl
      rw [rankRouteFlat_child start stop tree recs at_i hj, hy]
    · subst hFl
      exact rankRouteFlat_lt_firstChild start stop tree recs at_i (by omega)
  have kidField : ∀ j < x.childCount start stop,
      FoldChildMemory σ₁.memory (nb + 13 * i + 13) t
          (nb + 13 * (bfsFirstChild (rankRouteKids start stop) Fl i + j) + 7) R lo hi
          ((upCoverFields start stop center R lo hi x).getD j none) ∧
      FoldChildMemory σ₁.memory (nb + 13 * i + 13) t
          (nb + 13 * (bfsFirstChild (rankRouteKids start stop) Fl i + j) + 10) R lo hi
          ((upHitFields start stop center R lo hi x).getD j none) := by
    intro j hj
    obtain ⟨y, hy, child, lt⟩ := kidsAt j hj
    have kLt : bfsFirstChild (rankRouteKids start stop) Fl i + j < Fl.length :=
      (List.getElem?_eq_some_iff.mp child).1
    obtain ⟨dc, dh⟩ := done _ y (by omega) child
    rw [upCoverFields_getD start stop center R lo hi hy, upHitFields_getD start stop center R lo hi hy]
    have sC := (dc.frame (hKeep.same (by omega) (Or.inr (by omega)))
      (hKeep.same (by omega) (Or.inr (by omega))))
    have sH := (dh.frame (hKeep.same (by omega) (Or.inr (by omega)))
      (hKeep.same (by omega) (Or.inr (by omega))))
    exact ⟨sC.toFold (by omega) (by omega) (by omega) le_rfl,
      sH.toFold (by omega) (by omega) (by omega) le_rfl⟩
  have ownMem : NodeFieldMemory σ₁.memory (nb + 13 * i + 4) (nb + 13 * i + 13) t R lo hi
      (x.value start stop center R lo hi).own :=
    (((inp.ownField validX).frame (hdrI.mono (by omega) (by omega)) fr01.data).mono_base
      (by omega)).mono_top t0t
  exact cacheNodeUp_gen (a := nb + 13 * i) (t := t) (vb := vb i)
    (own := (x.value start stop center R lo hi).own)
    (fsC := upCoverFields start stop center R lo hi x)
    (fsH := upHitFields start stop center R lo hi x)
    (addr := fun j ↦ nb + 13 * (bfsFirstChild (rankRouteKids start stop) Fl i + j))
    space ctrl positive (by omega) (by omega) (by rw [lenC, lenH]) (by omega)
    (by rw [lenC]; omega) cAcc cScr hAcc hScr cMerge hMerge cOut hOut
    (by rw [vC, vH]; rw [gx] at step; omega)
    (control.of_low (by omega) fr01.low fr01.bases) c21
    (by rw [hTop.read (by omega) (by omega) (by omega)]; exact tCell)
    (by rw [lenC, hdrI.read (by omega) (by omega) (by omega)]; exact inp.countCell)
    (by rw [hdrI.read (by omega) (by omega) (by omega)]; exact inp.vbCell)
    (fun j hj ↦ by
      rw [lenC] at hj
      rw [fr01.data.read (by omega) (by omega) (by omega)]
      exact inp.ptrs j hj)
    (fun j hj ↦ (kidField j (by rwa [lenC] at hj)).1)
    (fun j hj ↦ (kidField j (by rwa [lenC] at hj)).2)
    ownMem hS hR hE two four hlo goodNode.1 goodC goodH

public theorem GeneratesAt.countdown {A : Set ℝ} {slot : ℕ} {body : Stmt}
    (Inv : ℕ → Mem w → Prop) (fits : slot < 2 ^ w)
    (cell : ∀ i m, Inv i m → m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w i)))
    (step : ∀ i m, Inv (i + 1) m → MemSpec body m (fun _ m' ↦ Inv i m'))
    (gen : ∀ i (τ : Store w), Inv (i + 1) τ.memory → GeneratesAt A body τ)
    {N : ℕ} {σ : Store w} (start : Inv N σ.memory) :
    GeneratesAt A (whileCell slot body) σ := by
  unfold whileCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₂ c₂ run₂ ↦ ?_
  obtain ⟨s2, e2, r6, m2, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c) 6 7 fits
    (cell N _ start)
  obtain rfl := exec_det run₂ e2
  refine GeneratesAt.loop (P := fun τ ↦ ∃ i, Inv i τ.memory ∧
      τ.reg 6 = some (.word (BitVec.ofNat w i))) ?_ ?_ ⟨N, by rw [m2]; exact start, r6⟩
  · rintro τ v ⟨i, hI, hr⟩ test nz
    rw [hr] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    subst test
    cases i with
    | zero => exact (nz rfl).elim
    | succ i =>
      exact GeneratesAt.seq (gen i τ hI) fun _ _ _ τ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) τ₁
  · rintro τ v tape c k τ' c' ⟨i, hI, hr⟩ test nz run
    rw [hr] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    subst test
    cases i with
    | zero => exact (nz rfl).elim
    | succ i =>
      cases run with
      | seqNormal r₁ r₂ =>
        have hI' := MemSpec.reached (step i _ hI) r₁
        rename_i τ₁ c₁ k₁ k₂
        obtain ⟨s3, e3, r6', m3, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c₁) 6 7
          fits (cell i _ hI')
        obtain rfl := exec_det r₂ e3
        exact ⟨i, by rw [m3]; exact hI', r6'⟩

public theorem cacheUp74_gen {G H W nb t0 ae ac se sc oe oc scrCap outCap cap : ℕ}
    {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ} {R lo hi : ℝ}
    {depth : ℕ} {tree : RankThresholdTree (ℕ × ℕ) depth} {recs : List A}
    {vb : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loopAbove : W + 17 ≤ G) (loopBelow : G + 2 ≤ 160) (nodesAbove : 256 ≤ nb)
    (positive : lo < hi)
    (dataAbove : nb + 13 * (rankRouteFlat start stop tree recs).length ≤ t0)
    (dataRoom : t0 + 3 * ((rankRouteFlat start stop tree recs).map
      (upDataWeight start stop center R lo hi)).sum ≤ ae)
    (caps : UpTreeCaps R lo hi cap (buildRankArcCacheList start stop center R lo hi tree recs))
    (outLe : cap ≤ outCap) (scrLe : 4 * cap ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w G) =
      some (.word (BitVec.ofNat w (rankRouteFlat start stop tree recs).length)))
    (baseCell : σ.memory (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w nb)))
    (topCell : σ.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t0)))
    (input : ∀ k x, (rankRouteFlat start stop tree recs)[k]? = some x →
      UpNodeInput σ.memory start stop center R lo hi (rankRouteFlat start stop tree recs) nb t0
        (vb k) k x)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : hi ∈ E)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e) :
    GeneratesAt (Adm L (mergeDepth d e)) (cacheUp74 G H W) σ := by
  set Fl := rankRouteFlat start stop tree recs with hFl
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fitsZ⟩ := sp
  have sumAll := drop_sum_le (upDataWeight start stop center R lo hi) Fl 0
  have capsAll := upTreeCaps_flat start stop center R lo hi tree recs caps
  unfold cacheUp74
  refine GeneratesAt.seq_spec (by rfl) (bumpCell_spec (dst := G + 1) (aSlot := G + 1) (bSlot := G)
    (mult := 13) baseCell countCell) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨-, m₁⟩ := h₁
  refine GeneratesAt.countdown
    (UpLoopInv start stop center R lo hi Fl G H W nb t0 (oc + 2 * outCap) σ.memory) (by omega)
    (fun i m' inv ↦ inv.2.1)
    (fun i m' inv ↦ MemSpec.mono (cacheUpBody_spec hFl space ctrl loopAbove (by omega) positive
      dataAbove dataRoom capsAll outLe scrLe control input inv) fun _ _ h ↦ h.1)
    (fun i τ inv ↦ cacheUpBody_gen hFl space ctrl loopAbove (by omega) positive dataAbove dataRoom
      capsAll outLe scrLe control input inv hc hhi hS hR hE two four hlo)
    (N := Fl.length) ?_
  rw [m₁]
  refine ⟨le_rfl, by cell_read, by cell_read, ?_, t0, le_rfl, by omega, by cell_read, ?_⟩
  · exact UpFrame.of_low (by omega) (by omega)
      (Keeps.cellUpdate _ _ (by omega) (Or.inl (by omega)))
      (Same.update (Same.refl _ _ _) (by omega) (by omega))
      (Same.update (Same.refl _ _ _) (by omega) (by omega))
      (Same.update (Same.refl _ _ _) (by omega) (by omega))
      (Same.update (Same.refl _ _ _) (by omega) (by omega))
  · intro k x hk hx
    have := (List.getElem?_eq_some_iff.mp hx).1
    omega

public theorem cacheUp74_safe {G H W nb t0 ae ac se sc oe oc scrCap outCap cap : ℕ}
    {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ} {R lo hi : ℝ}
    {depth : ℕ} {tree : RankThresholdTree (ℕ × ℕ) depth} {recs : List A}
    {vb : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loopAbove : W + 17 ≤ G) (loopBelow : G + 2 ≤ 160) (nodesAbove : 256 ≤ nb)
    (positive : lo < hi)
    (dataAbove : nb + 13 * (rankRouteFlat start stop tree recs).length ≤ t0)
    (dataRoom : t0 + 3 * ((rankRouteFlat start stop tree recs).map
      (upDataWeight start stop center R lo hi)).sum ≤ ae)
    (caps : UpTreeCaps R lo hi cap (buildRankArcCacheList start stop center R lo hi tree recs))
    (outLe : cap ≤ outCap) (scrLe : 4 * cap ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w G) =
      some (.word (BitVec.ofNat w (rankRouteFlat start stop tree recs).length)))
    (baseCell : σ.memory (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w nb)))
    (topCell : σ.memory (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t0)))
    (input : ∀ k x, (rankRouteFlat start stop tree recs)[k]? = some x →
      UpNodeInput σ.memory start stop center R lo hi (rankRouteFlat start stop tree recs) nb t0
        (vb k) k x)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : hi ∈ E)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e) :
    MemSpec (cacheUp74 G H W) σ.memory (fun _ m' ↦ ∃ T, ∀ mutable : Set ℕ,
      Disjoint mutable (Ico nb T) →
        RankArcPackedTreeMemory mutable m' nb
          (buildRankArcCacheList start stop center R lo hi tree recs)) ∧
      GeneratesAt (Adm L (mergeDepth d e)) (cacheUp74 G H W) σ ∧
      GoodCache S E R (buildRankArcCacheList start stop center R lo hi tree recs) :=
  ⟨MemSpec.mono (cacheUp74_spec space ctrl loopAbove loopBelow nodesAbove positive dataAbove
      dataRoom caps outLe scrLe control countCell baseCell topCell input) fun _ _ h ↦ by
        obtain ⟨T, -, -, -, packed, -⟩ := h
        exact ⟨T, packed⟩,
    cacheUp74_gen space ctrl loopAbove loopBelow nodesAbove positive dataAbove dataRoom caps outLe
      scrLe control countCell baseCell topCell input hc hhi hS hR hE two four hlo,
    buildRankArcCacheList_good start stop center lo hi tree recs hc hhi⟩

end UpLoop

section Query

variable {w : ℕ} {L : Set ℝ}

public theorem evaluateLowerArc_gen {B : ℕ} {R x a b : ℝ} {σ : Store w}
    (radius : σ.reg 0 = some (.real R)) (query : σ.reg 1 = some (.real x))
    (centerX : σ.reg 2 = some (.real a)) (centerY : σ.reg 3 = some (.real b))
    (hR : R ∈ Adm L B) (hx : x ∈ Adm L B) (ha : a ∈ Adm L B) (hb : b ∈ Adm L B)
    (zero : ((0 : ℚ) : ℝ) ∈ Adm L B) :
    GeneratesAt (Adm L (B + 5)) evaluateLowerArc σ := by
  refine (?_ : GT (Adm L (B + 5)) evaluateLowerArc σ (fun _ ↦ True)).gen
  unfold evaluateLowerArc
  refine GT.cons (GT.prim (Next.sub query centerX (by adm) ?_))
  repeat' gs
  all_goals trivial

public theorem prepareSavedArcField_gen {header D : ℕ} {x : ℝ} {σ : Store w}
    (query : σ.reg 2 = some (.real x)) (hx : x ∈ Adm L D) (zero : ((0 : ℚ) : ℝ) ∈ Adm L D) :
    GeneratesAt (Adm L D) (prepareSavedArcField header) σ := by
  refine (?_ : GT (Adm L D) (prepareSavedArcField header) σ (fun _ ↦ True)).gen
  unfold prepareSavedArcField
  repeat' (first
    | refine GT.prim (Next.add (by rd) (by rd) (by simpa using hx) ?_)
    | gs)
  all_goals trivial

public theorem evaluateSavedArcField_gen {header centerBase endBase B : ℕ} {R lo hi x : ℝ}
    {f : ℝ → ℝ} {σ : Store w}
    (pieces : List (ℝ × (ℝ × ℝ)))
    (valid : arcEndListValid (representsLowerHeight R f) lo hi pieces)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (endpoints : RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length σ.memory)
    (centers : RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1)
      (fun i ↦ (pieces.get i).2.2) σ.memory)
    (metadata : SavedArcFieldHeader header centerBase R σ.memory)
    (regs : RealCutRegisters σ 0 pieces.length x endBase)
    (hc : ∀ p ∈ pieces, p.2.1 ∈ Adm L B ∧ p.2.2 ∈ Adm L B)
    (hR : R ∈ Adm L B) (hx : x ∈ Adm L B) (zero : ((0 : ℚ) : ℝ) ∈ Adm L B) :
    GeneratesAt (Adm L (B + 5)) (evaluateSavedArcField header) σ := by
  obtain ⟨rank, p, rankFit, atRank, lookup, stop, comparison⟩ :=
    arcEndLookup_index (representsLowerHeight R f) pieces valid positive point
  have cutEq : (prefixCut (fun j ↦ decide (arcSavedEndpoint pieces j < x)) 0 pieces.length).1 =
      rank :=
    prefixCut_eq _ 0 pieces.length rank (Nat.zero_le _) (by simpa using rankFit.le)
      (fun j _ hi ↦ by
        rw [decide_eq_decide]
        exact comparison j (by simpa using hi))
  have capacity := centers.capacity
  let i : Fin pieces.length := ⟨rank, rankFit⟩
  unfold evaluateSavedArcField
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨k1, found, search, searchRegs, -, searchMemory, -⟩ :=
    realCutSearch_exec (tape := tape) (cursor := c) endpoints regs (by simp) (by omega) (by omega)
  obtain rfl := exec_det run₁ search
  rw [cutEq] at searchRegs
  refine GeneratesAt.seq (prepareSavedArcField_gen (header := header) searchRegs.queryReg
    (adm_leaf hx (by omega)) (adm_leaf zero (by omega))) fun tape c k σ₂ c₂ run₂ ↦ ?_
  obtain ⟨ready, setup, inRadius, inQuery, pointer, index, setupMemory⟩ :=
    prepareSavedArcField_exec (tape := tape) (cursor := c) (searchMemory ▸ metadata) searchRegs
  obtain rfl := exec_det run₂ setup
  have readyMemory := setupMemory.trans searchMemory
  unfold evaluateIndexedLowerArc
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ₂) fun tape c k σ₃ c₃ run₃ ↦ ?_
  obtain ⟨loaded, read, r0, r1, rX, rY, -⟩ := loadLowerArcCenter_exec (tape := tape) (cursor := c) i
    (readyMemory ▸ centers) pointer index
  obtain rfl := exec_det run₃ read
  have mem : pieces.get i ∈ pieces := List.get_mem _ _
  exact evaluateLowerArc_gen (r0.trans inRadius) (r1.trans inQuery) rX rY hR hx (hc _ mem).1
    (hc _ mem).2 zero

public theorem queryOptionalArcField_gen {header querySlot centerBase endBase B : ℕ}
    {R lo hi x : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w} {S : Set (ℝ × ℝ)} {E : Set ℝ}
    (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (point : x ∈ Icc lo hi)
    (memory : OptionalArcFieldMemory header centerBase endBase R field σ.memory)
    (regs : RealCutRegisters σ 0 (arcFieldPieceCount field) x endBase)
    (good : GoodField S E R field) (hS : ∀ p ∈ S, p.1 ∈ Adm L B ∧ p.2 ∈ Adm L B)
    (hR : R ∈ Adm L B) (hx : x ∈ Adm L B) (zero : ((0 : ℚ) : ℝ) ∈ Adm L B) :
    GeneratesAt (Adm L (B + 5)) (queryOptionalArcField header querySlot) σ := by
  unfold queryOptionalArcField
  refine GeneratesAt.seq ?_ fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁
  unfold evaluateOptionalArcField
  refine GeneratesAt.ite (fun _ ↦ GeneratesAt.of_noNew (by rfl) σ) fun v h nz ↦ ?_
  cases field with
  | none =>
    have len := regs.length
    rw [h] at len
    simp only [Option.some.injEq, Value.word.injEq] at len
    exact (nz len).elim
  | some pieces =>
    obtain ⟨height, _, valid, _⟩ := represents
    obtain ⟨endpoints, centers, metadata⟩ := memory
    have finiteRegs : RealCutRegisters σ 0 pieces.length x endBase := by
      simpa [arcFieldPieceCount] using regs
    exact evaluateSavedArcField_gen pieces valid positive point endpoints centers metadata finiteRegs
      (fun p mem ↦ hS _ (good pieces rfl p mem).1) hR hx zero

public theorem queryOptionalArcField_gen_depth {header querySlot centerBase endBase d q : ℕ}
    {R lo hi x : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w} {S : Set (ℝ × ℝ)} {E : Set ℝ}
    (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (point : x ∈ Icc lo hi)
    (memory : OptionalArcFieldMemory header centerBase endBase R field σ.memory)
    (regs : RealCutRegisters σ 0 (arcFieldPieceCount field) x endBase)
    (good : GoodField S E R field) (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d)
    (hR : R ∈ Adm L d) (hx : x ∈ Adm L q) (zero : ((0 : ℚ) : ℝ) ∈ L) :
    GeneratesAt (Adm L (max q d + 5)) (queryOptionalArcField header querySlot) σ :=
  queryOptionalArcField_gen field represents positive point memory regs good
    (fun p mem ↦ ⟨adm_leaf (hS p mem).1 (le_max_right _ _), adm_leaf (hS p mem).2 (le_max_right _ _)⟩)
    (adm_leaf hR (le_max_right _ _)) (adm_leaf hx (le_max_left _ _))
    (adm_leaf (m := 0) zero (Nat.zero_le _))

end Query

#print axioms upFields_good
#print axioms nodeFinish_gen
#print axioms cacheNodeUp_gen
#print axioms cacheNodeUp_safe
#print axioms cacheUpBody_gen
#print axioms GeneratesAt.countdown
#print axioms cacheUp74_gen
#print axioms cacheUp74_safe
#print axioms evaluateSavedArcField_gen
#print axioms queryOptionalArcField_gen
#print axioms queryOptionalArcField_gen_depth

end UDG.Ram.BaseNPCacheUp
