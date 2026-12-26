module

public import BottomUpLowerEnvelopeAudit

namespace BaselineAudit

open Set

@[expose] public def padCenters (centers : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  centers ++ List.replicate (2 ^ Nat.clog 2 centers.length - centers.length) (centers.headD (0, 0))

public theorem padCenters_length (centers : List (ℝ × ℝ)) :
    (padCenters centers).length = 2 ^ Nat.clog 2 centers.length := by
  have := Nat.le_pow_clog (by decide : 1 < 2) centers.length
  simp only [padCenters, List.length_append, List.length_replicate]
  omega

public theorem padCenters_toFinset {centers : List (ℝ × ℝ)} (nonempty : centers ≠ []) :
    (padCenters centers).toFinset = centers.toFinset := by
  obtain ⟨p, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  ext q
  simp only [padCenters, List.headD_cons, List.mem_toFinset, List.mem_append, List.mem_replicate]
  constructor
  · rintro (h | ⟨_, rfl⟩)
    · exact h
    · exact List.mem_cons_self
  · exact Or.inl

public theorem two_pow_clog_le {n : ℕ} (pos : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge 1 n with big | small
  · have := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) big
    rw [Nat.pred_eq_sub_one] at this
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) big
    calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * n := by omega
  · have : n = 1 := by omega
    subst this
    simp

public theorem pairMergeTrees_uniform {c : ℕ} :
    ∀ ts : List LowerEnvelopeMergeTree, (∀ t ∈ ts, t.leafCount = c) → Even ts.length →
      (∀ t ∈ pairMergeTrees ts, t.leafCount = 2 * c) ∧ (pairMergeTrees ts).length = ts.length / 2
  | [], _, _ => by simp [pairMergeTrees]
  | [_], _, even => by simp at even
  | a :: b :: rest, same, even => by
    have restEven : Even rest.length := by
      simpa [List.length_cons, Nat.even_add_one, parity_simps] using even
    obtain ⟨ih, ihLen⟩ := pairMergeTrees_uniform rest (fun t ht ↦ same t (by simp [ht])) restEven
    refine ⟨?_, ?_⟩
    · intro t mem
      simp only [pairMergeTrees, List.mem_cons] at mem
      rcases mem with rfl | mem
      · simp only [LowerEnvelopeMergeTree.leafCount, same a (by simp), same b (by simp)]
        ring
      · exact ih t mem
    · simp only [pairMergeTrees, List.length_cons, ihLen]
      omega

public theorem pairMergeTrees_iterate_uniform (D : ℕ) :
    ∀ r ≤ D, ∀ ts : List LowerEnvelopeMergeTree, ts.length = 2 ^ D → (∀ t ∈ ts, t.leafCount = 1) →
      (pairMergeTrees^[r] ts).length = 2 ^ (D - r) ∧
        ∀ t ∈ pairMergeTrees^[r] ts, t.leafCount = 2 ^ r
  | 0, _, ts, len, ones => by simpa using ⟨len, ones⟩
  | r + 1, le, ts, len, ones => by
    obtain ⟨ihLen, ihLeaves⟩ := pairMergeTrees_iterate_uniform D r (by omega) ts len ones
    have even : Even (pairMergeTrees^[r] ts).length := by
      rw [ihLen, show D - r = (D - (r + 1)) + 1 by omega, pow_succ]
      exact even_two.mul_left _
    obtain ⟨leaves, length⟩ := pairMergeTrees_uniform _ ihLeaves even
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun t mem ↦ by rw [leaves t mem, pow_succ, mul_comm]⟩
    rw [length, ihLen, show D - r = (D - (r + 1)) + 1 by omega, pow_succ]
    simp

public theorem bottomUpMergeRounds_pow (wantMin : Bool) (R lo hi : ℝ) :
    ∀ (D : ℕ) (ts : List LowerEnvelopeMergeTree), ts.length = 2 ^ D →
      (bottomUpMergeRounds D ts).map (·.envelope wantMin R lo hi) =
        ((pairMergeEnvelopes wantMin R lo)^[D] (ts.map (·.envelope wantMin R lo hi))).head? := by
  intro D
  induction D with
  | zero =>
    intro ts len
    match ts, len with
    | [_], _ => rfl
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  | succ D ih =>
    intro ts len
    match ts, len with
    | a :: b :: rest, len =>
      have half : (pairMergeTrees (a :: b :: rest)).length = 2 ^ D := by
        rw [pairMergeTrees_length, len, pow_succ]
        omega
      rw [bottomUpMergeRounds, ih _ half, pairMergeTrees_envelopes, Function.iterate_succ_apply]
    | [_], h => simp [pow_succ] at h; omega
    | [], h => exact absurd h.symm (by positivity)

@[expose] public def paddedLowerEnvelopeTree (centers : List (ℝ × ℝ)) : Option LowerEnvelopeMergeTree :=
  bottomUpLowerEnvelopeTree (padCenters centers)

public theorem paddedLowerEnvelopeTree_envelope (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    let D := Nat.clog 2 centers.length
    ∃ t, paddedLowerEnvelopeTree centers = some t ∧
      isCommonLowerEnvelope wantMin R lo hi centers.toFinset (t.value wantMin R)
        (t.envelope wantMin R lo hi) ∧
      (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
      t.mergeInputVolume wantMin R lo hi ≤ D * 2 ^ D ∧ 2 ^ D ≤ 2 * centers.length ∧
      some (t.envelope wantMin R lo hi) =
        ((pairMergeEnvelopes wantMin R lo)^[D]
          ((padCenters centers).map fun p ↦ [(hi, p)])).head? := by
  intro D
  have padNe : padCenters centers ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [padCenters_length] at this
    simp at this
  have lenPad := padCenters_length centers
  have clogPad : Nat.clog 2 (padCenters centers).length = D := by
    rw [lenPad, Nat.clog_pow 2 _ (by decide)]
  have finsetPad := padCenters_toFinset nonempty
  have fullPad : ∀ p ∈ padCenters centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2 := by
    intro p mem
    exact full p (by rw [← List.mem_toFinset, ← finsetPad, List.mem_toFinset]; exact mem)
  obtain ⟨t, built, valid, length, volume⟩ :=
    bottomUpLowerEnvelopeTree_envelope wantMin R lo hi (padCenters centers) positive padNe fullPad
  rw [finsetPad] at valid length
  rw [clogPad, lenPad] at volume
  refine ⟨t, built, valid, length, volume,
    two_pow_clog_le (List.length_pos_iff.mpr nonempty), ?_⟩
  have rounds := bottomUpMergeRounds_pow wantMin R lo hi D ((padCenters centers).map .leaf)
    (by rw [List.length_map, lenPad])
  simp only [bottomUpLowerEnvelopeTree, clogPad] at built
  rw [built, List.map_map] at rounds
  simpa [Function.comp_def, LowerEnvelopeMergeTree.envelope] using rounds

#print axioms padCenters_length
#print axioms padCenters_toFinset
#print axioms two_pow_clog_le
#print axioms pairMergeTrees_iterate_uniform
#print axioms bottomUpMergeRounds_pow
#print axioms paddedLowerEnvelopeTree_envelope

end BaselineAudit
