module

public import RankCompressionAudit
public import RankPlacementAudit

namespace BaselineAudit

@[expose] public def rankCutIndex (cuts : Finset ℕ) (cut : ℕ) : ℕ :=
  (cuts.sort (· ≤ ·)).idxOf cut

public theorem rankCutIndex_le_iff {cuts : Finset ℕ} {p q : ℕ} (hp : p ∈ cuts) (hq : q ∈ cuts) :
    rankCutIndex cuts p ≤ rankCutIndex cuts q ↔ p ≤ q := by
  let iso := cuts.orderIsoOfFin rfl
  have ep : (iso.symm ⟨p, hp⟩).val = rankCutIndex cuts p :=
    Finset.orderIsoOfFin_symm_apply cuts rfl ⟨p, hp⟩
  have eq : (iso.symm ⟨q, hq⟩).val = rankCutIndex cuts q :=
    Finset.orderIsoOfFin_symm_apply cuts rfl ⟨q, hq⟩
  rw [← ep, ← eq]
  exact iso.symm.le_iff_le

public theorem rankCutIndex_lt_iff {cuts : Finset ℕ} {p q : ℕ} (hp : p ∈ cuts) (hq : q ∈ cuts) :
    rankCutIndex cuts p < rankCutIndex cuts q ↔ p < q := by
  simpa only [not_le] using not_congr (rankCutIndex_le_iff hq hp)

@[expose] public def compressedRank (cuts : Finset ℕ) (zero : 0 ∈ cuts) (k : ℕ) : ℕ :=
  rankCutIndex cuts (rankAtomLeft cuts zero k)

public theorem compressedRank_range {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {domain j : ℕ} (terminal : domain ∈ cuts) :
    j < rankCutIndex cuts domain ↔ ∃ k < domain, compressedRank cuts zero k = j := by
  constructor
  · intro before
    let iso := cuts.orderIsoOfFin rfl
    have ending : (iso.symm ⟨domain, terminal⟩).val = rankCutIndex cuts domain :=
      Finset.orderIsoOfFin_symm_apply cuts rfl ⟨domain, terminal⟩
    have cap : rankCutIndex cuts domain < cuts.card := ending ▸ (iso.symm ⟨domain, terminal⟩).isLt
    let index : Fin cuts.card := ⟨j, before.trans cap⟩
    let cut := iso index
    have eq : rankCutIndex cuts cut.val = j := by
      rw [rankCutIndex, ← Finset.orderIsoOfFin_symm_apply cuts rfl cut]
      change (iso.symm (iso index)).val = j
      rw [iso.symm_apply_apply]
    have smaller : cut.val < domain :=
      (rankCutIndex_lt_iff cut.property terminal).mp (eq ▸ before)
    refine ⟨cut.val, smaller, ?_⟩
    rw [compressedRank, rankAtomLeft_eq_self zero cut.property, eq]
  · rintro ⟨k, before, rfl⟩
    obtain ⟨present, le⟩ := rankAtomLeft_mem_le cuts zero k
    exact (rankCutIndex_lt_iff present terminal).mpr (le.trans_lt before)

public theorem compressedRank_fragment_iff {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {s t k : ℕ} (hs : s ∈ cuts) (ht : t ∈ cuts) :
    rankCutIndex cuts s ≤ compressedRank cuts zero k ∧
      compressedRank cuts zero k < rankCutIndex cuts t ↔ s ≤ k ∧ k < t := by
  have present := (rankAtomLeft_mem_le cuts zero k).1
  rw [compressedRank, rankCutIndex_le_iff hs present, rankCutIndex_lt_iff present ht]
  exact and_congr (rankAtomLeft_cut_iff cuts zero k hs)
    (by simpa only [not_le] using not_congr (rankAtomLeft_cut_iff cuts zero k ht))

public theorem compressedRank_forall {cuts : Finset ℕ} (zero : 0 ∈ cuts) {domain : ℕ}
    (terminal : domain ∈ cuts) (P : ℕ → Prop) :
    (∀ j < rankCutIndex cuts domain, P j) ↔ ∀ k < domain, P (compressedRank cuts zero k) := by
  constructor
  · intro h k hk
    exact h _ ((compressedRank_range zero terminal).mpr ⟨k, hk, rfl⟩)
  · intro h j hj
    obtain ⟨k, hk, eq⟩ := (compressedRank_range zero terminal).mp hj
    exact eq ▸ h k hk

public theorem compressedRank_packedQueries {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {domain depth : ℕ} (terminal : domain ∈ cuts)
    (allCuts : ∀ r ∈ records, start r ∈ cuts ∧ stop r ∈ cuts)
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (root : tree.block = (0, rankCutIndex cuts domain)) (query : ℝ) :
    let packed := attachRankThresholds (rankCutIndex cuts ∘ start) (rankCutIndex cuts ∘ stop)
      height tree records
    (packed.allThreshold ≤ (query : WithTop ℝ) ↔
      ∀ k < domain, ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query) ∧
    ((query : WithTop ℝ) < packed.anyThreshold ↔
      ∀ k < domain, ¬∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query) := by
  let denseHit (j : ℕ) := ∃ r ∈ records,
    (rankCutIndex cuts (start r) ≤ j ∧ j < rankCutIndex cuts (stop r)) ∧ height r ≤ query
  have same (k : ℕ) : denseHit (compressedRank cuts zero k) ↔
      ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query := by
    apply exists_congr
    intro r
    apply and_congr_right
    intro mem
    obtain ⟨hs, ht⟩ := allCuts r mem
    exact and_congr_left' (compressedRank_fragment_iff zero hs ht)
  have covers := packedRankTree_covers records (rankCutIndex cuts ∘ start)
    (rankCutIndex cuts ∘ stop) height tree layout query
  have avoids := packedRankTree_avoids records (rankCutIndex cuts ∘ start)
    (rankCutIndex cuts ∘ stop) height tree layout query
  simp only [root, Set.mem_Ico, Nat.zero_le, true_and] at covers avoids
  refine ⟨covers.trans ((compressedRank_forall zero terminal denseHit).trans ?_),
    avoids.trans ((compressedRank_forall zero terminal (fun j ↦ ¬denseHit j)).trans ?_)⟩
  · exact forall_congr' (fun k ↦ forall_congr' (fun _ ↦ same k))
  · exact forall_congr' (fun k ↦ forall_congr' (fun _ ↦ not_congr (same k)))

#print axioms compressedRank_packedQueries

#print axioms rankCutIndex_le_iff
#print axioms compressedRank_range
#print axioms compressedRank_fragment_iff

end BaselineAudit
