module

public import RankThresholdTreeAudit

namespace BaselineAudit

namespace RankThresholdTree

@[expose] public def block : {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → ℕ × ℕ
  | _, .leaf interval => interval
  | _, .branch interval _ _ => interval

@[expose] public def isRankLayout : {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Prop
  | _, .leaf interval => interval.2 = interval.1 + 1
  | _, .branch interval _ children =>
    (∀ i, (children i).isRankLayout) ∧
      (∀ k, k ∈ Set.Ico interval.1 interval.2 ↔
        ∃ i, k ∈ Set.Ico (children i).block.1 (children i).block.2)

end RankThresholdTree

@[expose] public def wholeBlockRecords {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (block : ℕ × ℕ) : Finset R :=
  records.filter fun r ↦ start r ≤ block.1 ∧ block.2 ≤ stop r

@[expose] public def childBlockRecords {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (parent child : ℕ × ℕ) : Finset R :=
  records.filter fun r ↦
    ¬(start r ≤ parent.1 ∧ parent.2 ≤ stop r) ∧ start r < child.2 ∧ child.1 < stop r

@[expose] public def coveringRankRecords {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (k : ℕ) : Finset R :=
  records.filter fun r ↦ start r ≤ k ∧ k < stop r

@[expose] public def attachRankThresholds {R : Type*} (start stop : R → ℕ) (height : R → ℝ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Finset R → RankThresholdTree (WithTop ℝ) depth
  | _, .leaf interval, records =>
    .leaf (attachedArcThreshold (wholeBlockRecords records start stop interval) height)
  | _, .branch interval last children, records =>
    .branch (attachedArcThreshold (wholeBlockRecords records start stop interval) height) last
      (fun i ↦ attachRankThresholds start stop height (children i)
        (childBlockRecords records start stop interval (children i).block))

private theorem childRecordSplit {R : Type*} [DecidableEq R] (records : Finset R)
    (start stop : R → ℕ) {parent child : ℕ × ℕ} {k : ℕ}
    (inParent : k ∈ Set.Ico parent.1 parent.2) (inChild : k ∈ Set.Ico child.1 child.2) :
    coveringRankRecords records start stop k =
      wholeBlockRecords records start stop parent ∪
      coveringRankRecords (childBlockRecords records start stop parent child) start stop k := by
  ext r
  simp only [coveringRankRecords, wholeBlockRecords, childBlockRecords, Finset.mem_union,
    Finset.mem_filter]
  obtain ⟨pLo, pHi⟩ := inParent
  obtain ⟨cLo, cHi⟩ := inChild
  by_cases whole : start r ≤ parent.1 ∧ parent.2 ≤ stop r
  · have inRank : start r ≤ k ∧ k < stop r :=
      ⟨whole.1.trans pLo, pHi.trans_le whole.2⟩
    simp [whole, inRank]
  · constructor
    · rintro ⟨mem, bounds⟩
      exact Or.inr ⟨⟨mem, whole, bounds.1.trans_lt cHi, cLo.trans_lt bounds.2⟩, bounds⟩
    · rintro (⟨_, impossible⟩ | ⟨⟨mem, _⟩, bounds⟩)
      · exact False.elim (whole impossible)
      · exact ⟨mem, bounds⟩

private theorem leafRecordEq {R : Type*} (records : Finset R) (start stop : R → ℕ)
    {interval : ℕ × ℕ} (unit : interval.2 = interval.1 + 1) {k : ℕ}
    (rank : k ∈ Set.Ico interval.1 interval.2) :
    wholeBlockRecords records start stop interval = coveringRankRecords records start stop k := by
  obtain ⟨lo, hi⟩ := rank
  have eq : k = interval.1 := by omega
  ext r
  simp only [wholeBlockRecords, coveringRankRecords, Finset.mem_filter, eq, unit]
  exact and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ by omega))

public theorem attachRankThresholds_paths {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) (predicate : WithTop ℝ → Prop)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (inherited : WithTop ℝ) :
    (attachRankThresholds start stop height tree records).leafPathsSatisfy predicate inherited ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2,
        predicate (min inherited (attachedArcThreshold (coveringRankRecords records start stop k) height)) := by
  classical
  induction tree generalizing records inherited with
  | leaf interval =>
    change interval.2 = interval.1 + 1 at layout
    simp only [attachRankThresholds, RankThresholdTree.leafPathsSatisfy, RankThresholdTree.block]
    constructor
    · intro h k hk
      rwa [← leafRecordEq records start stop layout hk]
    · intro h
      have present : interval.1 ∈ Set.Ico interval.1 interval.2 := ⟨le_rfl, by omega⟩
      rw [leafRecordEq records start stop layout present]
      exact h _ present
  | branch interval last children ih =>
    change (∀ i, (children i).isRankLayout) ∧
      (∀ k, k ∈ Set.Ico interval.1 interval.2 ↔
        ∃ i, k ∈ Set.Ico (children i).block.1 (children i).block.2) at layout
    simp only [attachRankThresholds, RankThresholdTree.leafPathsSatisfy, RankThresholdTree.block]
    let own := attachedArcThreshold (wholeBlockRecords records start stop interval) height
    have combine (i : Fin (last + 1)) (k : ℕ)
        (inParent : k ∈ Set.Ico interval.1 interval.2)
        (inChild : k ∈ Set.Ico (children i).block.1 (children i).block.2) :
        min (min inherited own) (attachedArcThreshold
          (coveringRankRecords (childBlockRecords records start stop interval (children i).block)
            start stop k) height) =
        min inherited (attachedArcThreshold (coveringRankRecords records start stop k) height) := by
      rw [childRecordSplit records start stop inParent inChild]
      simp only [own, attachedArcThreshold, Finset.inf_union]
      exact min_assoc _ _ _
    constructor
    · intro h k inParent
      obtain ⟨i, inChild⟩ := (layout.2 k).mp inParent
      have pass := (ih i _ (layout.1 i) _).mp (h i) k inChild
      change predicate (min (min inherited own) (attachedArcThreshold
        (coveringRankRecords (childBlockRecords records start stop interval (children i).block)
          start stop k) height)) at pass
      rwa [combine i k inParent inChild] at pass
    · intro h i
      apply (ih i _ (layout.1 i) _).mpr
      intro k inChild
      have inParent := (layout.2 k).mpr ⟨i, inChild⟩
      change predicate (min (min inherited own) (attachedArcThreshold
        (coveringRankRecords (childBlockRecords records start stop interval (children i).block)
          start stop k) height))
      rw [combine i k inParent inChild]
      exact h k inParent

public theorem packedRankTree_covers {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout) (query : ℝ) :
    (attachRankThresholds start stop height tree records).allThreshold ≤ (query : WithTop ℝ) ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2,
        ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query := by
  let packed := attachRankThresholds start stop height tree records
  have cover := (packed.cover_iff ⊤ (query : WithTop ℝ)).trans
    (attachRankThresholds_paths records start stop height (· ≤ (query : WithTop ℝ)) tree layout ⊤)
  simpa only [packed, min_eq_right le_top, attachedArcThreshold_hit, coveringRankRecords, Finset.mem_filter,
    exists_prop, and_assoc] using cover

public theorem packedRankTree_avoids {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout) (query : ℝ) :
    (query : WithTop ℝ) < (attachRankThresholds start stop height tree records).anyThreshold ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2,
        ¬∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query := by
  let packed := attachRankThresholds start stop height tree records
  have avoid := (packed.avoid_iff ⊤ (query : WithTop ℝ)).trans
    (attachRankThresholds_paths records start stop height ((query : WithTop ℝ) < ·) tree layout ⊤)
  simpa only [packed, min_eq_right le_top, ← not_le, attachedArcThreshold_hit, coveringRankRecords,
    Finset.mem_filter, exists_prop, and_assoc] using avoid

#print axioms packedRankTree_covers
#print axioms packedRankTree_avoids

#print axioms attachRankThresholds_paths

end BaselineAudit
