module

public import PaddedLowerEnvelopeAudit

namespace BaselineAudit

open Set

public theorem LowerEnvelopeMergeTree.family_card_le_leaves (t : LowerEnvelopeMergeTree) :
    t.family.card ≤ t.leafCount := by
  induction t with
  | leaf p => simp [LowerEnvelopeMergeTree.family, LowerEnvelopeMergeTree.leafCount]
  | join l r ihL ihR =>
    simp only [LowerEnvelopeMergeTree.family, LowerEnvelopeMergeTree.leafCount]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihL ihR)

public theorem pairMergeTrees_iterate_envelopes (wantMin : Bool) (R lo hi : ℝ) :
    ∀ (r : ℕ) (ts : List LowerEnvelopeMergeTree),
      (pairMergeTrees^[r] ts).map (·.envelope wantMin R lo hi) =
        (pairMergeEnvelopes wantMin R lo)^[r] (ts.map (·.envelope wantMin R lo hi))
  | 0, _ => rfl
  | r + 1, ts => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      pairMergeTrees_iterate_envelopes wantMin R lo hi r, pairMergeTrees_envelopes]

public theorem pairMergeTrees_family_subset {S : Finset (ℝ × ℝ)} :
    ∀ ts : List LowerEnvelopeMergeTree, (∀ t ∈ ts, t.family ⊆ S) → ∀ t ∈ pairMergeTrees ts, t.family ⊆ S
  | [], h => fun t mem ↦ h t mem
  | [_], h => fun t mem ↦ h t mem
  | a :: b :: rest, h => by
    intro t mem
    simp only [pairMergeTrees, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact Finset.union_subset (h a (by simp)) (h b (by simp))
    · exact pairMergeTrees_family_subset rest (fun t ht ↦ h t (by simp [ht])) t mem

public theorem pairMergeTrees_iterate_family_subset {S : Finset (ℝ × ℝ)} :
    ∀ (r : ℕ) (ts : List LowerEnvelopeMergeTree), (∀ t ∈ ts, t.family ⊆ S) →
      ∀ t ∈ pairMergeTrees^[r] ts, t.family ⊆ S
  | 0, _, h => h
  | r + 1, ts, h => by
    rw [Function.iterate_succ_apply]
    exact pairMergeTrees_iterate_family_subset r _ (pairMergeTrees_family_subset ts h)

public theorem paddedRound_envelopes (wantMin : Bool) (R lo hi : ℝ) (centers : List (ℝ × ℝ))
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) (r : ℕ)
    (hr : r ≤ Nat.clog 2 centers.length) :
    ((pairMergeEnvelopes wantMin R lo)^[r] ((padCenters centers).map fun p ↦ [(hi, p)])).length =
        2 ^ (Nat.clog 2 centers.length - r) ∧
      ∀ x ∈ (pairMergeEnvelopes wantMin R lo)^[r] ((padCenters centers).map fun p ↦ [(hi, p)]),
        x.length ≤ 2 ^ r ∧ ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo hi x := by
  let ts : List LowerEnvelopeMergeTree := (padCenters centers).map .leaf
  have tsLen : ts.length = 2 ^ Nat.clog 2 centers.length := by simp [ts, padCenters_length]
  have ones : ∀ t ∈ ts, t.leafCount = 1 := by
    intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    rfl
  obtain ⟨len, leaves⟩ := pairMergeTrees_iterate_uniform _ r hr ts tsLen ones
  have fam : ∀ t ∈ pairMergeTrees^[r] ts, t.family ⊆ centers.toFinset := by
    apply pairMergeTrees_iterate_family_subset
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    rw [← padCenters_toFinset nonempty]
    simpa [LowerEnvelopeMergeTree.family] using hp
  have eq : (pairMergeEnvelopes wantMin R lo)^[r] ((padCenters centers).map fun p ↦ [(hi, p)]) =
      (pairMergeTrees^[r] ts).map (·.envelope wantMin R lo hi) := by
    rw [pairMergeTrees_iterate_envelopes]
    simp [ts, List.map_map, Function.comp_def, LowerEnvelopeMergeTree.envelope]
  rw [eq]
  refine ⟨by rw [List.length_map, len], fun x hx ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have tfull : ∀ p ∈ t.family, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2 :=
    fun p hp ↦ full p (List.mem_toFinset.mp (fam t ht hp))
  obtain ⟨valid, length⟩ := t.envelope_spec wantMin R lo hi positive tfull
  exact ⟨length.trans (t.family_card_le_leaves.trans (le_of_eq (leaves t ht))), _, valid.1⟩

#print axioms LowerEnvelopeMergeTree.family_card_le_leaves
#print axioms pairMergeTrees_iterate_envelopes
#print axioms pairMergeTrees_iterate_family_subset
#print axioms paddedRound_envelopes

end BaselineAudit
