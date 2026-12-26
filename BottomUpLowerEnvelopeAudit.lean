module

public import CommonLowerEnvelopeTreeAudit

namespace BaselineAudit

open Set

@[expose] public def pairMergeTrees : List LowerEnvelopeMergeTree → List LowerEnvelopeMergeTree
  | a :: b :: rest => .join a b :: pairMergeTrees rest
  | rest => rest

@[expose] public def bottomUpMergeRounds :
    ℕ → List LowerEnvelopeMergeTree → Option LowerEnvelopeMergeTree
  | _, [] => none
  | _, [t] => some t
  | 0, _ :: _ :: _ => none
  | fuel + 1, a :: b :: rest => bottomUpMergeRounds fuel (pairMergeTrees (a :: b :: rest))

@[expose] public def bottomUpLowerEnvelopeTree (centers : List (ℝ × ℝ)) :
    Option LowerEnvelopeMergeTree :=
  bottomUpMergeRounds (Nat.clog 2 centers.length) (centers.map .leaf)

@[expose] public def forestLeaves (ts : List LowerEnvelopeMergeTree) : ℕ :=
  (ts.map LowerEnvelopeMergeTree.leafCount).sum

@[expose] public noncomputable def forestFamily (ts : List LowerEnvelopeMergeTree) :
    Finset (ℝ × ℝ) :=
  (ts.map LowerEnvelopeMergeTree.family).foldr (· ∪ ·) ∅

public theorem pairMergeTrees_length :
    ∀ ts : List LowerEnvelopeMergeTree, (pairMergeTrees ts).length = (ts.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairMergeTrees]
  | a :: b :: rest => by
    have ih := pairMergeTrees_length rest
    simp only [pairMergeTrees, List.length_cons, ih]
    omega

public theorem pairMergeTrees_leaves :
    ∀ ts : List LowerEnvelopeMergeTree, forestLeaves (pairMergeTrees ts) = forestLeaves ts
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := pairMergeTrees_leaves rest
    simp only [forestLeaves, pairMergeTrees, List.map_cons, List.sum_cons,
      LowerEnvelopeMergeTree.leafCount] at ih ⊢
    rw [ih]
    ring

public theorem pairMergeTrees_family :
    ∀ ts : List LowerEnvelopeMergeTree, forestFamily (pairMergeTrees ts) = forestFamily ts
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := pairMergeTrees_family rest
    simp only [forestFamily, pairMergeTrees, List.map_cons, List.foldr_cons,
      LowerEnvelopeMergeTree.family] at ih ⊢
    rw [ih, Finset.union_assoc]

public theorem pairMergeTrees_height {h : ℕ} :
    ∀ ts : List LowerEnvelopeMergeTree, (∀ t ∈ ts, t.height ≤ h) →
      ∀ t ∈ pairMergeTrees ts, t.height ≤ h + 1
  | [], _ => by simp [pairMergeTrees]
  | [a], low => by
    intro t mem
    simp only [pairMergeTrees, List.mem_singleton] at mem
    subst mem
    exact (low _ (by simp)).trans (Nat.le_succ h)
  | a :: b :: rest, low => by
    intro t mem
    simp only [pairMergeTrees, List.mem_cons] at mem
    rcases mem with rfl | mem
    · simp only [LowerEnvelopeMergeTree.height]
      have ha := low a (by simp)
      have hb := low b (by simp)
      omega
    · exact pairMergeTrees_height rest (fun t ht ↦ low t (by simp [ht])) t mem

public theorem bottomUpMergeRounds_spec :
    ∀ (fuel : ℕ) (ts : List LowerEnvelopeMergeTree) (h : ℕ), ts ≠ [] → ts.length ≤ 2 ^ fuel →
      (∀ t ∈ ts, t.height ≤ h) →
      ∃ t, bottomUpMergeRounds fuel ts = some t ∧ t.height ≤ h + fuel ∧
        t.leafCount = forestLeaves ts ∧ t.family = forestFamily ts
  | _, [], _, ne, _, _ => absurd rfl ne
  | fuel, [t], h, _, _, low =>
    ⟨t, by cases fuel <;> rfl, (low t (by simp)).trans (Nat.le_add_right _ _),
      by simp [forestLeaves], by simp [forestFamily]⟩
  | 0, _ :: _ :: _, _, _, size, _ => by simp at size
  | fuel + 1, a :: b :: rest, h, _, size, low => by
    have shrink : (pairMergeTrees (a :: b :: rest)).length ≤ 2 ^ fuel := by
      rw [pairMergeTrees_length]
      simp only [List.length_cons, pow_succ] at size ⊢
      omega
    obtain ⟨t, built, height, leaves, family⟩ := bottomUpMergeRounds_spec fuel
      (pairMergeTrees (a :: b :: rest)) (h + 1) (by simp [pairMergeTrees]) shrink
      (pairMergeTrees_height _ low)
    refine ⟨t, built, by omega, ?_, ?_⟩
    · rw [leaves, pairMergeTrees_leaves]
    · rw [family, pairMergeTrees_family]

private theorem forestLeaves_leaves (centers : List (ℝ × ℝ)) :
    forestLeaves (centers.map .leaf) = centers.length := by
  induction centers with
  | nil => rfl
  | cons p rest ih =>
    simp only [forestLeaves, List.map_cons, List.sum_cons, LowerEnvelopeMergeTree.leafCount] at ih ⊢
    rw [ih]
    simp [Nat.add_comm]

private theorem forestFamily_leaves (centers : List (ℝ × ℝ)) :
    forestFamily (centers.map .leaf) = centers.toFinset := by
  induction centers with
  | nil => rfl
  | cons p rest ih =>
    simp only [forestFamily, List.map_cons, List.foldr_cons, LowerEnvelopeMergeTree.family] at ih ⊢
    rw [ih, List.toFinset_cons, Finset.insert_eq]

public theorem bottomUpLowerEnvelopeTree_spec (centers : List (ℝ × ℝ)) (nonempty : centers ≠ []) :
    ∃ t, bottomUpLowerEnvelopeTree centers = some t ∧
      t.height ≤ Nat.clog 2 centers.length ∧ t.leafCount = centers.length ∧
      t.family = centers.toFinset := by
  obtain ⟨t, built, height, leaves, family⟩ := bottomUpMergeRounds_spec (Nat.clog 2 centers.length)
    (centers.map .leaf) 0 (by simpa using nonempty) (by simpa using Nat.le_pow_clog (by decide) _)
    (fun t mem ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
      simp [LowerEnvelopeMergeTree.height])
  exact ⟨t, built, by omega, by rw [leaves, forestLeaves_leaves], by rw [family, forestFamily_leaves]⟩

public theorem bottomUpLowerEnvelopeTree_envelope (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    let digits := Nat.clog 2 centers.length
    ∃ t, bottomUpLowerEnvelopeTree centers = some t ∧
      isCommonLowerEnvelope wantMin R lo hi centers.toFinset (t.value wantMin R)
        (t.envelope wantMin R lo hi) ∧
      (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
      t.mergeInputVolume wantMin R lo hi ≤ digits * centers.length := by
  obtain ⟨t, built, height, count, family⟩ := bottomUpLowerEnvelopeTree_spec centers nonempty
  have h : ∀ p ∈ t.family, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2 := by
    intro p mem
    rw [family, List.mem_toFinset] at mem
    exact full p mem
  obtain ⟨valid, length⟩ := t.envelope_spec wantMin R lo hi positive h
  rw [family] at valid length
  have volume := t.mergeInputVolume_le wantMin R lo hi positive h
  rw [count] at volume
  exact ⟨t, built, valid, length, volume.trans (Nat.mul_le_mul_right _ height)⟩

@[expose] public noncomputable def pairMergeEnvelopes (wantMin : Bool) (R lo : ℝ) :
    List (List (ℝ × (ℝ × ℝ))) → List (List (ℝ × (ℝ × ℝ)))
  | a :: b :: rest => coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo a b) ::
      pairMergeEnvelopes wantMin R lo rest
  | rest => rest

public theorem pairMergeTrees_envelopes (wantMin : Bool) (R lo hi : ℝ) :
    ∀ ts : List LowerEnvelopeMergeTree,
      (pairMergeTrees ts).map (·.envelope wantMin R lo hi) =
        pairMergeEnvelopes wantMin R lo (ts.map (·.envelope wantMin R lo hi))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairMergeTrees, List.map_cons, pairMergeEnvelopes, LowerEnvelopeMergeTree.envelope,
      pairMergeTrees_envelopes wantMin R lo hi rest]

#print axioms pairMergeTrees_length
#print axioms bottomUpMergeRounds_spec
#print axioms bottomUpLowerEnvelopeTree_spec
#print axioms bottomUpLowerEnvelopeTree_envelope
#print axioms pairMergeTrees_envelopes

end BaselineAudit
