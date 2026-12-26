module

public import Piece74KeysAudit
public import Piece74GroundAudit
import all Section74SignatureRunSemantics
import all Section74SampledDescriptorAudit

namespace BaselineAudit
open UDG.Ram

public theorem buildSampledDescriptors_classes {m n w a b i j table p classes : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (sample : Fin m → Bool) (rows : Fin m → Fin n → Bool)
    (identifier : Fin n → ℕ) (source target : Fin n ≃ Fin n)
    (exactKey : ∀ x y, identifier x = identifier y ↔ SameSignature sample rows x y)
    (srcRespects : Respects sample (fun i x ↦ rows i (source.symm x)))
    (dstRespects : Respects sample (fun i x ↦ rows i (target.symm x)))
    (range : ∀ x, identifier x < classes)
    (sourceWords : PositionWords a (rankedSignatureKeys identifier source) σ.memory)
    (targetWords : PositionWords b (rankedSignatureKeys identifier target) σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w n)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w b)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w j))) (one : σ.reg 5 = some (.word 1))
    (srcTriples : σ.memory 8 = some (.word (BitVec.ofNat w i)))
    (srcTable : σ.memory 9 = some (.word (BitVec.ofNat w table)))
    (dstTriples : σ.memory 10 = some (.word (BitVec.ofNat w j)))
    (descriptorBase : σ.memory 12 = some (.word (BitVec.ofNat w p)))
    (dstTable : σ.memory 13 = some (.word (BitVec.ofNat w table)))
    (srcCount : σ.memory 14 = some (.word (BitVec.ofNat w n)))
    (srcBase : σ.memory 15 = some (.word (BitVec.ofNat w a)))
    (header : 16 ≤ a) (keyLayout : a + n ≤ b)
    (srcLayout : b + n ≤ i) (dstLayout : i + 3 * n ≤ j)
    (tableLayout : j + 3 * n ≤ table) (outLayout : table + 2 * classes ≤ p)
    (capacity : p + 4 * (Finset.univ.image (sampleSignature sample rows)).card < 2 ^ w) :
    let c := (Finset.univ.image (sampleSignature sample rows)).card
    ∃ (out : Store w) (blocks : List RowBlock) (members : RowBlock → Finset (Fin n)),
      Exec tape scanAndBuildDescriptors σ cursor (sampledDescriptorSteps n c) (.normal out cursor) ∧
      RowDescriptorWords out.memory p blocks ∧ blocks.length = c ∧
      RowBlockPartition source target blocks members ∧
      (∀ blk ∈ blocks, ∃ x₀ : Fin n, ∀ x, x ∈ members blk ↔ SameSignature sample rows x x₀) ∧
      (∀ addr, addr ≠ 11 → OutsidePositions i (3 * c) addr →
        OutsidePositions j (3 * c) addr → OutsidePositions table (2 * classes) addr →
        OutsidePositions p (4 * c) addr → out.memory addr = σ.memory addr) := by
  let c := (Finset.univ.image (sampleSignature sample rows)).card
  let sk := rankedSignatureKeys identifier source
  let tk := rankedSignatureKeys identifier target
  have sl : sk.length = n := rankedSignatureKeys_length identifier source
  have tl : tk.length = n := rankedSignatureKeys_length identifier target
  have sc : (signatureRuns sk).length = c :=
    rankedSignatureRuns_length_eq sample rows identifier source exactKey srcRespects
  have tc : (signatureRuns tk).length = c :=
    rankedSignatureRuns_length_eq sample rows identifier target exactKey dstRespects
  obtain ⟨unique, joined, members, projected, matched, partition⟩ :=
    exists_rankedSignatureDescriptorPartition sample rows identifier source target exactKey
      srcRespects dstRespects
  have joinedLen : joined.length = c := by
    have h := congrArg List.length projected
    change (signatureRuns tk).length = (targetSignatureRecords joined).length at h
    rw [tc] at h
    simpa only [targetSignatureRecords, List.length_map] using h.symm
  have sourceIds (r : SignatureRun) (hr : r ∈ signatureRuns sk) : r.key < classes := by
    obtain ⟨x, hx⟩ := (runKey_mem_iff identifier source r.key).mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact hx ▸ range x
  have fit (order : Fin n ≃ Fin n) (key : ℕ) (hk : key ∈ rankedSignatureKeys identifier order) :
      key < 2 ^ w := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    have hr := range (order.symm x)
    omega
  obtain ⟨out, exec, -, -, words, frame⟩ :=
    scanAndBuildDescriptors_steps (tape := tape) (cursor := cursor) sk tk joined projected unique
      sourceIds matched sourceWords targetWords (fit source) (fit target) (by rw [tl]; exact count)
      input output one srcTriples srcTable dstTriples descriptorBase dstTable
      (by rw [sl]; exact srcCount)
      srcBase header (by rw [sl]; exact keyLayout) (by rw [tl]; exact srcLayout)
      (by rw [sl]; exact dstLayout) (by rw [tl]; exact tableLayout) outLayout
      (by rw [joinedLen]; exact capacity)
  have cost : signatureScanSteps tk + signatureScanSteps sk + 15 * (signatureRuns sk).length +
      23 * joined.length + 32 = sampledDescriptorSteps n c := by
    rw [scan_cost_eq sl, scan_cost_eq tl, sc, tc, joinedLen]
    unfold sampledDescriptorSteps
    by_cases zero : n = 0
    · have empty : sk = [] := List.eq_nil_of_length_eq_zero (sl.trans zero)
      have cz : c = 0 := by rw [← sc, empty]; rfl
      simp [zero, cz]
    · simp only [zero, ite_false]
      omega
  have dst := contiguous_rankedSignatureKeys sample rows identifier target exactKey dstRespects
  have classesOut : ∀ blk ∈ joined.map Prod.snd, ∃ x₀ : Fin n, ∀ x,
      x ∈ members blk ↔ SameSignature sample rows x x₀ := by
    intro blk hblk
    obtain ⟨⟨k, blk'⟩, hkb, rfl⟩ := List.mem_map.mp hblk
    have hr : (⟨k, blk'.destLo, blk'.destHi⟩ : SignatureRun) ∈ signatureRuns tk := by
      change signatureRuns tk = targetSignatureRecords joined at projected
      rw [projected]
      exact List.mem_map.mpr ⟨(k, blk'), hkb, rfl⟩
    have inClass (x : Fin n) : x ∈ members blk' ↔ identifier x = k :=
      (partition.targetBlock blk' hblk x).trans (rankedRun_interval_iff identifier target dst hr x)
    have bounds := (signatureRuns_chain tk).bounds.2 _ hr
    rw [tl] at bounds
    let x₀ : Fin n := target.symm ⟨blk'.destLo, bounds.2.1.trans_le bounds.2.2⟩
    have anchor : identifier x₀ = k := by
      refine (inClass x₀).mp ((partition.targetBlock blk' hblk x₀).mpr ?_)
      simp only [x₀, Equiv.apply_symm_apply]
      exact ⟨le_rfl, bounds.2.1⟩
    refine ⟨x₀, fun x ↦ ?_⟩
    rw [inClass, ← anchor]
    exact exactKey x x₀
  refine ⟨out, joined.map Prod.snd, members, cost ▸ exec, words,
    by simpa only [List.length_map] using joinedLen, partition, classesOut, ?_⟩
  intro addr notHeader srcFrame dstFrame tableFrame outFrame
  apply frame addr notHeader
  · simpa only [sc] using srcFrame
  · simpa only [joinedLen] using dstFrame
  · exact tableFrame
  · simpa only [joinedLen] using outFrame

#print axioms buildSampledDescriptors_classes

@[expose] public def piece74BuilderRegs (C : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 C) (.seq (loadRankArcControl 1 7 (C + 6))
    (.seq (loadRankArcControl 2 7 (C + 8)) (.prim (.wordConst 5 1))))

@[expose] public def piece74Build (C : ℕ) : Stmt :=
  .seq (piece74BuilderRegs C) scanAndBuildDescriptors

public theorem piece74Build_spec {s k w C a b i j table p classes : ℕ} {mem : Mem w}
    (sample : Fin s → Bool) (rows : Fin s → Fin k → Bool)
    (identifier : Fin k → ℕ) (source target : Fin k ≃ Fin k)
    (exactKey : ∀ x y, identifier x = identifier y ↔ SameSignature sample rows x y)
    (srcRespects : Respects sample (fun i x ↦ rows i (source.symm x)))
    (dstRespects : Respects sample (fun i x ↦ rows i (target.symm x)))
    (range : ∀ x, identifier x < classes)
    (ctrl : C + 8 < 2 ^ w)
    (countCell : mem (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (bCell : mem (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w b)))
    (jCell : mem (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)))
    (sourceWords : PositionWords a (rankedSignatureKeys identifier source) mem)
    (targetWords : PositionWords b (rankedSignatureKeys identifier target) mem)
    (h8 : mem (BitVec.ofNat w 8) = some (.word (BitVec.ofNat w i)))
    (h9 : mem (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w table)))
    (h10 : mem (BitVec.ofNat w 10) = some (.word (BitVec.ofNat w j)))
    (h12 : mem (BitVec.ofNat w 12) = some (.word (BitVec.ofNat w p)))
    (h13 : mem (BitVec.ofNat w 13) = some (.word (BitVec.ofNat w table)))
    (h14 : mem (BitVec.ofNat w 14) = some (.word (BitVec.ofNat w k)))
    (h15 : mem (BitVec.ofNat w 15) = some (.word (BitVec.ofNat w a)))
    (header : 16 ≤ a) (keyLayout : a + k ≤ b)
    (srcLayout : b + k ≤ i) (dstLayout : i + 3 * k ≤ j)
    (tableLayout : j + 3 * k ≤ table) (outLayout : table + 2 * classes ≤ p)
    (capacity : p + 4 * k < 2 ^ w) :
    MemSpec (piece74Build C) mem fun cost m' ↦
      ∃ (blocks : List RowBlock) (members : RowBlock → Finset (Fin k)),
        RowDescriptorWords m' p blocks ∧
        blocks.length = (Finset.univ.image (sampleSignature sample rows)).card ∧
        RowBlockPartition source target blocks members ∧
        (∀ blk ∈ blocks, ∃ x₀ : Fin k, ∀ x, x ∈ members blk ↔ SameSignature sample rows x x₀) ∧
        Same 0 11 mem m' ∧ Same 12 i mem m' ∧ Same (table + 2 * classes) p mem m' ∧
        Keeps 16 i (p + 4 * k) mem m' ∧
        cost = 7 + sampledDescriptorSteps k (Finset.univ.image (sampleSignature sample rows)).card := by
  intro tape cursor σ hσ
  subst hσ
  have cLe : (Finset.univ.image (sampleSignature sample rows)).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨s1, e1, r1, m1, o1⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) (slot := C) 0 7 (by omega) countCell
  obtain ⟨s2, e2, r2, m2, o2⟩ := loadRankArcControl_exec (σ := s1) (tape := tape)
    (cursor := cursor) (slot := C + 6) 1 7 (by omega) (by rw [m1]; exact bCell)
  obtain ⟨s3, e3, r3, m3, o3⟩ := loadRankArcControl_exec (σ := s2) (tape := tape)
    (cursor := cursor) (slot := C + 8) 2 7 (by omega) (by rw [m2, m1]; exact jCell)
  let s4 := s3.writeWord 5 (BitVec.ofNat w 1)
  have e4 : Exec tape (.prim (.wordConst 5 1)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordConst 5 (by omega)
  have mem4 : s4.memory = σ.memory := by
    simp only [s4, Store.writeWord_memory, m3, m2, m1]
  have reg0 : s4.reg 0 = some (.word (BitVec.ofNat w k)) := by
    simp only [s4, Store.writeWord_reg_other _ _ (show (0 : Register) ≠ 5 by decide)]
    rw [o3 0 (by decide) (by decide), o2 0 (by decide) (by decide)]
    exact r1
  have reg1 : s4.reg 1 = some (.word (BitVec.ofNat w b)) := by
    simp only [s4, Store.writeWord_reg_other _ _ (show (1 : Register) ≠ 5 by decide)]
    rw [o3 1 (by decide) (by decide)]
    exact r2
  have reg2 : s4.reg 2 = some (.word (BitVec.ofNat w j)) := by
    simp only [s4, Store.writeWord_reg_other _ _ (show (2 : Register) ≠ 5 by decide)]
    exact r3
  have reg5 : s4.reg 5 = some (.word 1) := Store.writeWord_reg_same _ _ _
  have regs : Exec tape (piece74BuilderRegs C) σ cursor 7 (.normal s4 cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4))
  obtain ⟨out, blocks, members, exec, words, len, partition, classesOut, frame⟩ :=
    buildSampledDescriptors_classes (σ := s4) (tape := tape) (cursor := cursor)
      sample rows identifier source target exactKey srcRespects dstRespects range
      (by rw [mem4]; exact sourceWords) (by rw [mem4]; exact targetWords) reg0 reg1 reg2 reg5
      (by rw [mem4]; exact h8) (by rw [mem4]; exact h9) (by rw [mem4]; exact h10)
      (by rw [mem4]; exact h12) (by rw [mem4]; exact h13) (by rw [mem4]; exact h14)
      (by rw [mem4]; exact h15) header keyLayout srcLayout dstLayout tableLayout outLayout
      (by omega)
  have keep : ∀ x, x < 2 ^ w → x ≠ 11 →
      (x < i ∨ p + 4 * k ≤ x ∨ (table + 2 * classes ≤ x ∧ x < p)) →
      out.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x) := by
    intro x fx ne hx
    have val : (BitVec.ofNat w x).toNat = x := by simp [Nat.mod_eq_of_lt fx]
    rw [frame _ (fun h ↦ ne (by
        have := congrArg BitVec.toNat h
        rw [val] at this
        simpa [Nat.mod_eq_of_lt (show 11 < 2 ^ w by omega)] using this))
      (by unfold OutsidePositions; rw [val]; omega) (by unfold OutsidePositions; rw [val]; omega)
      (by unfold OutsidePositions; rw [val]; omega) (by unfold OutsidePositions; rw [val]; omega),
      mem4]
  refine ⟨7 + sampledDescriptorSteps k (Finset.univ.image (sampleSignature sample rows)).card,
    out, Exec.seqNormal regs exec, blocks, members, words, len, partition, classesOut, ?_, ?_, ?_,
    ?_, rfl⟩
  · intro x fx lo hi
    exact keep x fx (by omega) (by omega)
  · intro x fx lo hi
    exact keep x fx (by omega) (by omega)
  · intro x fx lo hi
    exact keep x fx (by omega) (by omega)
  · intro x fx lo hi
    exact keep x fx (by omega) (by omega)

#print axioms piece74Build_spec

macro "pr_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

public theorem piece74Words_of_keeps {w c lo hi base : ℕ} {xs : List ℕ} {m m' : Mem w}
    (words : PositionWords base xs m) (k : Keeps c lo hi m m') (low : c ≤ base)
    (off : base + xs.length ≤ lo ∨ hi ≤ base) (fit : base + xs.length ≤ 2 ^ w) :
    PositionWords base xs m' :=
  fun j hj ↦ (k.read (by omega) (by omega) (by omega)).trans (words j hj)

public theorem piece74HoldsFin_of_keeps {w c lo hi base n : ℕ} {f : Fin n → ℕ} {m m' : Mem w}
    (words : ∀ t : Fin n, Holds m (base + t) (f t)) (k : Keeps c lo hi m m') (low : c ≤ base)
    (off : base + n ≤ lo ∨ hi ≤ base) (fit : base + n ≤ 2 ^ w) :
    ∀ t : Fin n, Holds m' (base + t) (f t) := by
  intro t
  have := t.isLt
  exact (k.read (by omega) (by omega) (by omega)).trans (words t)

#print axioms piece74Words_of_keeps
#print axioms piece74HoldsFin_of_keeps

@[expose] public def piece74RestrictGround : Stmt :=
  .seq (copyWordCell 160 128) (.seq (copyWordCell 161 129)
    (.seq (piece74Ground 128) (copyWordCell 137 172)))

@[expose] public def piece74RestrictRanks (ordSlot outSlot rankSlot : ℕ) : Stmt :=
  .seq (copyWordCell dir74N 128) (.seq (copyWordCell ordSlot 129)
    (.seq (copyWordCell outSlot 130) (.seq (copyWordCell 161 132)
    (.seq (copyWordCell rankSlot 133) (piece74Ranks 128)))))

@[expose] public def piece74RestrictKeys : Stmt :=
  .seq (copyWordCell 172 128) (.seq (copyWordCell 168 129) (.seq (copyWordCell 164 130)
    (.seq (copyWordCell 166 131) (.seq (copyWordCell 169 132)
    (.seq (copyWordCell 170 133) (piece74Keys 128))))))

@[expose] public def piece74Restrict : Stmt :=
  .seq piece74RestrictGround
  (.seq (piece74RestrictRanks 162 164 165)
  (.seq (piece74RestrictRanks 163 166 167)
  (.seq piece74RestrictKeys
  (.seq (copyWordCell 171 12) (piece74Build 128)))))

public theorem piece74RestrictGround_spec {w n memBase : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem w} (h : Static74 m ctx L) (p : Fin L.count)
    (fits : regionBase n .bfsWork ≤ 2 ^ w) (hlo : regionBase n .bfsWork ≤ memBase)
    (outFits : memBase + n < 2 ^ w) (hΔ : 2 * ctx.Δ + n < 2 ^ w)
    (pCell : Holds m 160 p) (memCell : Holds m 161 memBase) :
    MemSpec piece74RestrictGround m fun k m' ↦
      (∀ t : Fin n, Holds m' (memBase + t)
        (if t ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ
          then 1 else 0)) ∧
      Holds m' 172 (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ).card ∧
      Same 160 172 m m' ∧ Keeps 176 memBase (memBase + n) m m' ∧ Static74 m' ctx L ∧
      k ≤ 57 * n + 177 := by
  have bfs := (static74_bases n).2.2.2.1
  have low := low_le_seg n
  unfold piece74RestrictGround
  mstep copyWordCell_spec (dst := 128) pCell
  mstep copyWordCell_spec (dst := 129) (v := BitVec.ofNat w memBase) (by cell_read)
  have k₀ : Keeps 176 memBase (memBase + n) m
      (cellUpdate (cellUpdate m 128 (.word (BitVec.ofNat w p))) 129
        (.word (BitVec.ofNat w memBase))) := by pr_keeps
  have h₀ := h.of_keeps_above fits k₀ (by unfold low74Dir; omega) hlo
  refine MemSpec.bind (piece74Ground_spec (C := 128) h₀ p (by unfold low74Dir; omega) fits hlo
    outFits hΔ (by unfold Holds; cell_read) (by unfold Holds; cell_read)) ?_
  rintro k₁ m₁ ⟨outs, cnt, -, keeps, -, hk⟩
  mlast copyWordCell_spec (src := 137) (dst := 172) cnt
  have k₁' : Keeps 176 memBase (memBase + n) m m₁ := k₀.trans (keeps.mono (by omega) le_rfl le_rfl)
  have kAll : Keeps 176 memBase (memBase + n) m
      (cellUpdate m₁ 172 (.word (BitVec.ofNat w
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ).card))) := by
    pr_keeps
  refine ⟨fun t ↦ ?_, by unfold Holds; cell_read, ?_, kAll, h.of_keeps_above fits kAll
    (by unfold low74Dir; omega) hlo, by omega⟩
  · have := t.isLt
    have := outs t
    unfold Holds; cell_read
  · intro i fi lo hi
    rw [cellUpdate_other _ _ fi (by omega) (by omega)]
    rw [keeps.read fi (by omega) (Or.inl (by omega))]
    simp (disch := omega) only [cellUpdate_other]

#print axioms piece74RestrictGround_spec

public theorem piece74RestrictRanks_spec {w n ordSlot outSlot rankSlot ordBase outBase memBase
    rankBase : ℕ} {m : Mem w} (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (ordSlotIn : 160 ≤ ordSlot ∧ ordSlot < 176) (outSlotIn : 160 ≤ outSlot ∧ outSlot < 176)
    (rankSlotIn : 160 ≤ rankSlot ∧ rankSlot < 176)
    (ordAbove : 256 ≤ ordBase) (ordBelow : ordBase + n ≤ outBase)
    (memAbove : 176 ≤ memBase) (memBelow : memBase + n ≤ outBase)
    (outBelow : outBase + (n + 1) ≤ rankBase) (fits : rankBase + n < 2 ^ w)
    (nCell : Holds m dir74N n) (ordCell : Holds m ordSlot ordBase)
    (outCell : Holds m outSlot outBase) (memCell : Holds m 161 memBase)
    (rankCell : Holds m rankSlot rankBase)
    (ordWords : PositionWords ordBase (orderWords order) m)
    (memWords : ∀ x : Fin n, Holds m (memBase + x) (if x ∈ ground then 1 else 0)) :
    MemSpec (piece74RestrictRanks ordSlot outSlot rankSlot) m fun k m' ↦
      PositionWords outBase ((restrictOrder order ground).map Fin.val) m' ∧
      (∀ x : Fin n, Holds m' (rankBase + x) (localRank order ground x)) ∧
      Same 160 176 m m' ∧ Keeps 176 outBase (rankBase + n) m m' ∧ k ≤ 76 * n + 30 := by
  unfold piece74RestrictRanks
  rw [show dir74N = 193 from rfl] at nCell ⊢
  mstep copyWordCell_spec (dst := 128) nCell
  mstep copyWordCell_spec (dst := 129) (v := BitVec.ofNat w ordBase) (by cell_read)
  mstep copyWordCell_spec (dst := 130) (v := BitVec.ofNat w outBase) (by cell_read)
  mstep copyWordCell_spec (dst := 132) (v := BitVec.ofNat w memBase) (by cell_read)
  mstep copyWordCell_spec (dst := 133) (v := BitVec.ofNat w rankBase) (by cell_read)
  refine MemSpec.mono (piece74Ranks_spec (C := 128) order ground (by omega) ordBelow (by omega)
    memBelow outBelow fits (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) ?_ ?_) ?_
  · intro j hj
    have hj' : j < n := by simpa [orderWords] using hj
    have := ordWords j hj
    cell_read
  · intro x
    have := x.isLt
    have := memWords x
    cell_read
  rintro k m' ⟨out, ranks, -, keeps, -, cost⟩
  have kAll : Keeps 137 outBase (rankBase + n) m m' := by
    refine Keeps.trans ?_ keeps
    pr_keeps
  exact ⟨out, ranks, kAll.same (by omega) (Or.inl (by omega)), kAll.mono (by omega) le_rfl le_rfl,
    by omega⟩

#print axioms piece74RestrictRanks_spec

public theorem piece74RestrictKeys_spec {w n labBase ordA ordB a K : ℕ} {m : Mem w}
    (source target : Fin n ≃ Fin n) (R : Finset (Fin n)) (label : Fin n → ℕ)
    (labAbove : 176 ≤ labBase) (labBelow : labBase + n ≤ a)
    (ordAAbove : 176 ≤ ordA) (ordABelow : ordA + R.card ≤ a)
    (ordBAbove : 176 ≤ ordB) (ordBBelow : ordB + R.card ≤ a)
    (fits : a + 8 * R.card + 2 * K < 2 ^ w)
    (countCell : Holds m 172 R.card) (labCell : Holds m 168 labBase)
    (ordACell : Holds m 164 ordA) (ordBCell : Holds m 166 ordB)
    (keyCell : Holds m 169 a) (boundCell : Holds m 170 K)
    (labWords : PositionWords labBase ((List.finRange n).map label) m)
    (ordAWords : PositionWords ordA ((restrictOrder source R).map Fin.val) m)
    (ordBWords : PositionWords ordB ((restrictOrder target R).map Fin.val) m) :
    MemSpec piece74RestrictKeys m fun k m' ↦
      PositionWords a (rankedSignatureKeys (label ∘ restrictAt source R) (Equiv.refl _)) m' ∧
      PositionWords (a + R.card)
        (rankedSignatureKeys (label ∘ restrictAt source R) (transferOrder source target R)) m' ∧
      Holds m' 8 (a + 2 * R.card) ∧ Holds m' 9 (a + 8 * R.card) ∧
      Holds m' 10 (a + 5 * R.card) ∧ Holds m' 13 (a + 8 * R.card) ∧
      Holds m' 14 R.card ∧ Holds m' 15 a ∧
      Holds m' 128 R.card ∧ Holds m' (128 + 6) (a + R.card) ∧
      Holds m' (128 + 8) (a + 5 * R.card) ∧
      Same 160 176 m m' ∧ Keeps 176 a (a + 2 * R.card) m m' ∧ k ≤ 102 * R.card + 127 := by
  unfold piece74RestrictKeys
  mstep copyWordCell_spec (dst := 128) countCell
  mstep copyWordCell_spec (dst := 129) (v := BitVec.ofNat w labBase) (by cell_read)
  mstep copyWordCell_spec (dst := 130) (v := BitVec.ofNat w ordA) (by cell_read)
  mstep copyWordCell_spec (dst := 131) (v := BitVec.ofNat w ordB) (by cell_read)
  mstep copyWordCell_spec (dst := 132) (v := BitVec.ofNat w a) (by cell_read)
  mstep copyWordCell_spec (dst := 133) (v := BitVec.ofNat w K) (by cell_read)
  have lenA : (restrictOrder source R).length = R.card := restrictOrder_length source R
  have lenB : (restrictOrder target R).length = R.card := restrictOrder_length target R
  refine MemSpec.mono (piece74Keys_spec (C := 128) source target R label (by omega) (by omega)
    labBelow (by omega) ordABelow (by omega) ordBBelow fits (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) ?_ ?_ ?_) ?_
  · intro j hj
    have hj' : j < n := by simpa using hj
    have := labWords j hj
    cell_read
  · intro j hj
    have hj' : j < R.card := by simpa [lenA] using hj
    have := ordAWords j hj
    cell_read
  · intro j hj
    have hj' : j < R.card := by simpa [lenB] using hj
    have := ordBWords j hj
    cell_read
  rintro k m' ⟨kA, kB, h8, h9, h10, -, h13, h14, h15, c6, -, c8, -, -, -, -, -, sC, keeps, cost⟩
  have kAll : Keeps 144 a (a + 2 * R.card) m m' := by
    refine Keeps.trans ?_ keeps
    pr_keeps
  refine ⟨kA, kB, h8, h9, h10, h13, h14, h15, ?_, c6, c8,
    kAll.same (by omega) (Or.inl (by omega)), kAll.mono (by omega) le_rfl le_rfl, by omega⟩
  show m' (BitVec.ofNat w 128) = _
  rw [sC.read (by omega) le_rfl (by omega)]
  cell_read

#print axioms piece74RestrictKeys_spec

public theorem sampledDescriptorSteps_le {k c : ℕ} (hc : c ≤ k) :
    sampledDescriptorSteps k c ≤ 70 * k + 44 := by
  unfold sampledDescriptorSteps
  split_ifs <;> omega

#print axioms sampledDescriptorSteps_le

public theorem piece74Restrict_spec {w n s memBase srcOrd tgtOrd ordA rankA ordB rankB labBase
    a K d : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem w}
    (h : Static74 m ctx L) (p : Fin L.count) (R : Finset (Fin n))
    (hR : R = relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
    (sample : Fin s → Bool) (matrix : Fin s → Fin n → Bool) (label : Fin n → ℕ)
    (source target : Fin n ≃ Fin n)
    (exactKey : ∀ x y, label x = label y ↔ SameSignature sample matrix x y)
    (srcRespects : Respects sample (fun i r ↦ matrix i (source.symm r)))
    (dstRespects : Respects sample (fun i r ↦ matrix i (target.symm r)))
    (labRange : ∀ x, label x < K)
    (fits : regionBase n .bfsWork ≤ 2 ^ w) (hΔ : 2 * ctx.Δ + n < 2 ^ w)
    (srcAbove : 256 ≤ srcOrd) (srcBelow : srcOrd + n ≤ memBase)
    (tgtAbove : 256 ≤ tgtOrd) (tgtBelow : tgtOrd + n ≤ memBase)
    (labAbove : 256 ≤ labBase) (labBelow : labBase + n ≤ memBase)
    (memAbove : regionBase n .bfsWork ≤ memBase) (memBelow : memBase + n ≤ ordA)
    (ordABelow : ordA + (n + 1) ≤ rankA) (rankABelow : rankA + n ≤ ordB)
    (ordBBelow : ordB + (n + 1) ≤ rankB) (rankBBelow : rankB + n ≤ a)
    (keyBelow : a + 8 * n + 2 * K ≤ d) (descFits : d + 4 * n < 2 ^ w)
    (pCell : Holds m 160 p) (memCell : Holds m 161 memBase)
    (srcCell : Holds m 162 srcOrd) (tgtCell : Holds m 163 tgtOrd)
    (ordACell : Holds m 164 ordA) (rankACell : Holds m 165 rankA)
    (ordBCell : Holds m 166 ordB) (rankBCell : Holds m 167 rankB)
    (labCell : Holds m 168 labBase) (keyCell : Holds m 169 a)
    (boundCell : Holds m 170 K) (descCell : Holds m 171 d)
    (srcWords : PositionWords srcOrd (orderWords source) m)
    (tgtWords : PositionWords tgtOrd (orderWords target) m)
    (labWords : PositionWords labBase ((List.finRange n).map label) m) :
    MemSpec piece74Restrict m fun k m' ↦
      (∀ t : Fin n, Holds m' (memBase + t) (if t ∈ R then 1 else 0)) ∧
      Holds m' 172 R.card ∧
      PositionWords ordA ((restrictOrder source R).map Fin.val) m' ∧
      (∀ x : Fin n, Holds m' (rankA + x) (localRank source R x)) ∧
      PositionWords ordB ((restrictOrder target R).map Fin.val) m' ∧
      (∀ x : Fin n, Holds m' (rankB + x) (localRank target R x)) ∧
      PositionWords a (rankedSignatureKeys (label ∘ restrictAt source R) (Equiv.refl _)) m' ∧
      PositionWords (a + R.card)
        (rankedSignatureKeys (label ∘ restrictAt source R) (transferOrder source target R)) m' ∧
      (∃ (blocks : List RowBlock) (members : RowBlock → Finset (Fin R.card)),
        RowDescriptorWords m' d blocks ∧
        blocks.length = (Finset.univ.image
          (sampleSignature sample (fun i j ↦ matrix i (restrictAt source R j)))).card ∧
        RowBlockPartition (Equiv.refl _) (transferOrder source target R) blocks members ∧
        RestrictedDescriptors sample matrix R (restrictAt source R) blocks members) ∧
      Static74 m' ctx L ∧ Same 160 172 m m' ∧ Same 176 256 m m' ∧
      Keeps 176 memBase (d + 4 * R.card) m m' ∧ Same (a + 8 * R.card + 2 * K) d m m' ∧
      k ≤ 381 * n + 419 := by
  have bfs := (static74_bases n).2.2.2.1
  have low := low_le_seg n
  have cardLe : R.card ≤ n := by simpa using Finset.card_le_univ R
  have ordLen (o : Fin n ≃ Fin n) : (orderWords o).length = n := by simp [orderWords]
  have labLen : ((List.finRange n).map label).length = n := by simp
  have resLen (o : Fin n ≃ Fin n) : ((restrictOrder o R).map Fin.val).length = R.card := by
    simp [restrictOrder_length]
  unfold piece74Restrict

  refine MemSpec.bind (piece74RestrictGround_spec h p fits memAbove (by omega) hΔ pCell memCell) ?_
  rintro k₁ m₁ ⟨outs₁, card₁, same₁, keeps₁, st₁, cost₁⟩
  rw [← hR] at outs₁ card₁
  have dir₁ : Holds m₁ dir74N n := st₁.dirs.dir.1
  have c₁ : ∀ x v, 160 ≤ x → x < 172 → Holds m x v → Holds m₁ x v :=
    fun x v lo hi hv ↦ hv.of_same same₁ (by omega) lo hi

  refine MemSpec.bind (piece74RestrictRanks_spec (ordBase := srcOrd) (outBase := ordA)
    (memBase := memBase) (rankBase := rankA) source R ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ srcAbove (by omega) (by omega)
    memBelow ordABelow (by omega) dir₁ (c₁ _ _ (by norm_num) (by norm_num) srcCell)
    (c₁ _ _ (by norm_num) (by norm_num) ordACell) (c₁ _ _ (by norm_num) (by norm_num) memCell)
    (c₁ _ _ (by norm_num) (by norm_num) rankACell)
    (piece74Words_of_keeps srcWords keeps₁ (by omega) (Or.inl (by rw [ordLen]; omega))
      (by rw [ordLen]; omega))
    outs₁) ?_
  rintro k₂ m₂ ⟨outA₂, rankA₂, same₂, keeps₂, cost₂⟩
  have c₂ : ∀ x v, 160 ≤ x → x < 172 → Holds m x v → Holds m₂ x v :=
    fun x v lo hi hv ↦ (c₁ x v lo hi hv).of_same same₂ (by omega) lo (by omega)
  have dir₂ : Holds m₂ dir74N n := by
    unfold dir74N at dir₁ ⊢
    exact (keeps₂.read (by omega) (by omega) (Or.inl (by omega))).trans dir₁

  refine MemSpec.bind (piece74RestrictRanks_spec (ordBase := tgtOrd) (outBase := ordB)
    (memBase := memBase) (rankBase := rankB) target R ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ tgtAbove (by omega) (by omega)
    (by omega) ordBBelow (by omega) dir₂ (c₂ _ _ (by norm_num) (by norm_num) tgtCell)
    (c₂ _ _ (by norm_num) (by norm_num) ordBCell) (c₂ _ _ (by norm_num) (by norm_num) memCell)
    (c₂ _ _ (by norm_num) (by norm_num) rankBCell)
    (piece74Words_of_keeps (piece74Words_of_keeps tgtWords keeps₁ (by omega)
      (Or.inl (by rw [ordLen]; omega)) (by rw [ordLen]; omega)) keeps₂ (by omega)
      (Or.inl (by rw [ordLen]; omega)) (by rw [ordLen]; omega))
    (piece74HoldsFin_of_keeps outs₁ keeps₂ (by omega) (Or.inl memBelow) (by omega))) ?_
  rintro k₃ m₃ ⟨outB₃, rankB₃, same₃, keeps₃, cost₃⟩
  have c₃ : ∀ x v, 160 ≤ x → x < 172 → Holds m x v → Holds m₃ x v :=
    fun x v lo hi hv ↦ (c₂ x v lo hi hv).of_same same₃ (by omega) lo (by omega)
  have card₃ : Holds m₃ 172 R.card :=
    (card₁.of_same same₂ (by omega) (by norm_num) (by norm_num)).of_same same₃ (by omega)
      (by norm_num) (by norm_num)

  refine MemSpec.bind (piece74RestrictKeys_spec source target R label (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) card₃
    (c₃ _ _ (by norm_num) (by norm_num) labCell) (c₃ _ _ (by norm_num) (by norm_num) ordACell)
    (c₃ _ _ (by norm_num) (by norm_num) ordBCell) (c₃ _ _ (by norm_num) (by norm_num) keyCell)
    (c₃ _ _ (by norm_num) (by norm_num) boundCell)
    (piece74Words_of_keeps (piece74Words_of_keeps (piece74Words_of_keeps labWords keeps₁
      (by omega) (Or.inl (by rw [labLen]; omega)) (by rw [labLen]; omega)) keeps₂ (by omega)
      (Or.inl (by rw [labLen]; omega)) (by rw [labLen]; omega)) keeps₃ (by omega)
      (Or.inl (by rw [labLen]; omega)) (by rw [labLen]; omega))
    (piece74Words_of_keeps outA₂ keeps₃ (by omega) (Or.inl (by rw [resLen]; omega))
      (by rw [resLen]; omega))
    outB₃) ?_
  rintro k₄ m₄ ⟨kA₄, kB₄, h8, h9, h10, h13, h14, h15, c128, c134, c136, same₄, keeps₄, cost₄⟩
  have desc₄ : Holds m₄ 171 d :=
    (c₃ _ _ (by norm_num) (by norm_num) descCell).of_same same₄ (by omega) (by norm_num)
      (by norm_num)

  mstep copyWordCell_spec (src := 171) (dst := 12) desc₄
  have prem := piece74Keys_descriptorPremises sample matrix label source target R exactKey
    srcRespects dstRespects labRange
  refine MemSpec.mono (piece74Build_spec (C := 128) (k := R.card) (a := a) (b := a + R.card)
    (i := a + 2 * R.card) (j := a + 5 * R.card) (table := a + 8 * R.card) (p := d)
    (classes := K) sample (fun i j ↦ matrix i (restrictAt source R j))
    (label ∘ restrictAt source R) (Equiv.refl _) (transferOrder source target R)
    prem.1 prem.2.1 prem.2.2.1 prem.2.2.2 (by omega)
    (by unfold Holds at c128; cell_read) (by unfold Holds at c134; cell_read)
    (by unfold Holds at c136; cell_read) ?_ ?_
    (by unfold Holds at h8; cell_read) (by unfold Holds at h9; cell_read)
    (by unfold Holds at h10; cell_read) (by cell_read) (by unfold Holds at h13; cell_read)
    (by unfold Holds at h14; cell_read) (by unfold Holds at h15; cell_read)
    (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  · intro j hj
    have hj' : j < R.card := by simpa using hj
    have := kA₄ j hj
    cell_read
  · intro j hj
    have hj' : j < R.card := by simpa using hj
    have := kB₄ j hj
    cell_read
  rintro cost m' ⟨blocks, members, words, len, partition, classes, -, -, sGap, keepsB, costB⟩
  have cLe : (Finset.univ.image
      (sampleSignature sample (fun i j ↦ matrix i (restrictAt source R j)))).card ≤ R.card :=
    Finset.card_image_le.trans (by simp)
  have stepsLe := sampledDescriptorSteps_le cLe

  have K₄ : Keeps 176 (a + 2 * R.card) (d + 4 * R.card) m₄ m' :=
    (Keeps.cellUpdate m₄ _ (by omega) (Or.inl (by omega))).trans
      (keepsB.mono (by omega) le_rfl le_rfl)
  have K₃ : Keeps 176 a (d + 4 * R.card) m₃ m' :=
    (keeps₄.mono le_rfl le_rfl (by omega)).trans (K₄.mono le_rfl (by omega) le_rfl)
  have K₂ : Keeps 176 ordB (d + 4 * R.card) m₂ m' :=
    (keeps₃.mono le_rfl le_rfl (by omega)).trans (K₃.mono le_rfl (by omega) le_rfl)
  have K₁ : Keeps 176 ordA (d + 4 * R.card) m₁ m' :=
    (keeps₂.mono le_rfl le_rfl (by omega)).trans (K₂.mono le_rfl (by omega) le_rfl)
  have K₀ : Keeps 176 memBase (d + 4 * R.card) m m' :=
    (keeps₁.mono le_rfl le_rfl (by omega)).trans (K₁.mono le_rfl (by omega) le_rfl)
  have kAll₄ : Keeps 176 memBase (a + 8 * R.card + 2 * K) m m₄ :=
    (keeps₁.mono le_rfl le_rfl (by omega)).trans ((keeps₂.mono le_rfl (by omega) (by omega)).trans
      ((keeps₃.mono le_rfl (by omega) (by omega)).trans (keeps₄.mono le_rfl (by omega) (by omega))))
  have lowEnd : ∀ x, x < 2 ^ w → 160 ≤ x → x < 176 →
      m' (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := by
    intro x fx lo hi
    rw [keepsB.read fx (by omega) (Or.inl (by omega)), cellUpdate_other _ _ fx (by omega) (by omega),
      same₄.read fx lo hi, same₃.read fx lo hi, same₂.read fx lo hi]
  refine ⟨piece74HoldsFin_of_keeps outs₁ K₁ (by omega) (Or.inl memBelow) (by omega),
    (lowEnd 172 (by omega) (by norm_num) (by norm_num)).trans card₁,
    piece74Words_of_keeps outA₂ K₂ (by omega) (Or.inl (by rw [resLen]; omega)) (by rw [resLen]; omega),
    piece74HoldsFin_of_keeps rankA₂ K₂ (by omega) (Or.inl rankABelow) (by omega),
    piece74Words_of_keeps outB₃ K₃ (by omega) (Or.inl (by rw [resLen]; omega)) (by rw [resLen]; omega),
    piece74HoldsFin_of_keeps rankB₃ K₃ (by omega) (Or.inl rankBBelow) (by omega),
    piece74Words_of_keeps kA₄ K₄ (by omega) (Or.inl (by simp; omega)) (by simp; omega),
    piece74Words_of_keeps kB₄ K₄ (by omega) (Or.inl (by simp; omega)) (by simp; omega),
    ⟨blocks, members, words, len, partition,
      restrictedDescriptors_of_partition source R partition classes⟩,
    h.of_keeps_above fits K₀ (by unfold low74Dir; omega) memAbove, ?_,
    K₀.same le_rfl (Or.inl (by omega)), K₀, ?_, by omega⟩
  · intro x fx lo hi
    rw [lowEnd x fx lo (by omega), same₁.read fx lo hi]
  · intro x fx lo hi
    rw [sGap.read fx (by omega) hi, cellUpdate_other _ _ fx (by omega) (by omega)]
    exact kAll₄.read fx (by omega) (Or.inr (by omega))

#print axioms piece74Restrict_spec

public theorem piece74Restrict_regions {s n : ℕ} {sample : Fin s → Bool}
    {matrix : Fin s → Fin n → Bool} {source target : Fin n ≃ Fin n} {blocks : List RowBlock}
    {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ x₀ : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x x₀)
    (R : Finset (Fin n)) {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin R.card)}
    (lpartition : RowBlockPartition (Equiv.refl _) (transferOrder source target R) lblocks lmembers)
    (restricted : RestrictedDescriptors sample matrix R (restrictAt source R) lblocks lmembers) :
    localRegions (restrictAt source R) lblocks lmembers = restrictedRegions blocks members R :=
  restrictedBlocks_eq partition classes restricted lpartition
    (target_lt_of_transferOrder_lt source target R)

#print axioms piece74Restrict_regions

end BaselineAudit
