module

public import CanonicalRankLayoutAudit
public import IntervalAssemblyAudit

namespace BaselineAudit

@[expose] public def rankTransitions (bit : ℕ → Bool) (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico lo (hi - 1)).filter fun k ↦ bit k ≠ bit (k + 1)

private theorem mem_rankTransitions {bit : ℕ → Bool} {lo hi k : ℕ} :
    k ∈ rankTransitions bit lo hi ↔ lo ≤ k ∧ k + 1 < hi ∧ bit k ≠ bit (k + 1) := by
  simp only [rankTransitions, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨a, by omega, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨a, by omega⟩, c⟩

private theorem emptyTransitions_constant {bit : ℕ → Bool} {lo hi : ℕ}
    (empty : rankTransitions bit lo hi = ∅) :
    ∀ k, lo ≤ k → k < hi → bit k = bit lo := by
  intro k
  induction k with
  | zero => intro lower _; rw [show lo = 0 by omega]
  | succ k ih =>
    intro lower upper
    by_cases eq : k + 1 = lo
    · rw [eq]
    · have step : bit k = bit (k + 1) := by
        by_contra different
        have mem := (mem_rankTransitions (bit := bit) (lo := lo) (hi := hi) (k := k)).mpr
          ⟨by omega, upper, different⟩
        rw [empty] at mem
        exact Finset.notMem_empty _ mem
      exact step.symm.trans (ih (by omega) (by omega))

public theorem rankTransitions_split_le (bit : ℕ → Bool) {lo mid hi : ℕ}
    (lower : lo ≤ mid) (upper : mid ≤ hi) :
    (rankTransitions bit lo mid).card + (rankTransitions bit mid hi).card ≤
      (rankTransitions bit lo hi).card := by
  have apart : Disjoint (rankTransitions bit lo mid) (rankTransitions bit mid hi) := by
    apply Finset.disjoint_left.mpr
    intro k a b
    have left := (mem_rankTransitions.mp a).2.1
    have right := (mem_rankTransitions.mp b).1
    omega
  rw [← Finset.card_union_of_disjoint apart]
  apply Finset.card_le_card
  intro k found
  rcases Finset.mem_union.mp found with a | b
  · obtain ⟨low, high, edge⟩ := mem_rankTransitions.mp a
    exact mem_rankTransitions.mpr ⟨low, high.trans_le upper, edge⟩
  · obtain ⟨low, high, edge⟩ := mem_rankTransitions.mp b
    exact mem_rankTransitions.mpr ⟨lower.trans low, high, edge⟩

@[expose] public def CorrectRankClassifier (bit : ℕ → Bool) (classify : ℕ → ℕ → Option Bool) : Prop :=
  ∀ lo hi, lo < hi → ∀ v : Bool, classify lo hi = some v ↔ ∀ k, lo ≤ k → k < hi → bit k = v

@[expose] public def CorrectRankClassifierOn (bit : ℕ → Bool) (classify : ℕ → ℕ → Option Bool)
    (base stop : ℕ) : Prop :=
  ∀ lo hi, base ≤ lo → hi ≤ stop → lo < hi → ∀ v : Bool,
    classify lo hi = some v ↔ ∀ k, lo ≤ k → k < hi → bit k = v

@[expose] public def binaryRankReport (classify : ℕ → ℕ → Option Bool) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | height, lo, hi =>
    if hi ≤ lo then ([], 0)
    else match classify lo hi with
    | some false => ([], 1)
    | some true => ([(lo, hi)], 1)
    | none => match height with
      | 0 => ([], 1)
      | h + 1 =>
        let mid := lo + (hi - lo) / 2
        let left := binaryRankReport classify h lo mid
        let right := binaryRankReport classify h mid hi
        (left.1 ++ right.1, 1 + left.2 + right.2)

private theorem mixedRankPositive {bit : ℕ → Bool} {classify : ℕ → ℕ → Option Bool}
    {lo hi : ℕ} (correct : ∀ v : Bool, classify lo hi = some v ↔
      ∀ k, lo ≤ k → k < hi → bit k = v) (positive : lo < hi)
    (mixed : classify lo hi = none) :
    0 < (rankTransitions bit lo hi).card ∧ lo + 1 < hi := by
  have nonempty : (rankTransitions bit lo hi).Nonempty := by
    by_contra! empty
    have all := emptyTransitions_constant empty
    have value := (correct (bit lo)).mpr all
    rw [mixed] at value
    contradiction
  obtain ⟨k, mem⟩ := nonempty
  have ⟨low, high, _⟩ := mem_rankTransitions.mp mem
  exact ⟨Finset.card_pos.mpr ⟨k, mem⟩, by omega⟩

public theorem binaryRankReport_spec_on {bit : ℕ → Bool} {classify : ℕ → ℕ → Option Bool}
    {base stop : ℕ} (correct : CorrectRankClassifierOn bit classify base stop) (height lo hi : ℕ)
    (leftIn : base ≤ lo) (rightIn : hi ≤ stop) (positive : lo < hi) (capacity : hi - lo ≤ 2 ^ height) :
    let result := binaryRankReport classify height lo hi
    (∀ r ∈ result.1, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧
    result.1.Pairwise (fun a b ↦ a.2 ≤ b.1) ∧
    (∀ k, (∃ r ∈ result.1, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ bit k = true) ∧
    result.2 ≤ 1 + 2 * height * (rankTransitions bit lo hi).card := by
  induction height generalizing lo hi with
  | zero =>
    cases found : classify lo hi with
    | none =>
      have bad := (mixedRankPositive (correct lo hi leftIn rightIn positive) positive found).2
      simp at capacity
      omega
    | some v =>
      have all := (correct lo hi leftIn rightIn positive v).mp found
      cases v <;> simp only [binaryRankReport, ite_eq_right (not_le_of_gt positive), found]
      · refine ⟨by simp, by simp, ?_, by simp⟩
        intro k
        simp only [List.not_mem_nil, false_and, exists_false, false_iff]
        rintro ⟨a, b, c⟩
        simp [all k a b] at c
      · refine ⟨by simpa using positive, by simp, ?_, by simp⟩
        intro k
        simp only [List.mem_singleton]
        constructor
        · rintro ⟨_, rfl, a, b⟩
          exact ⟨a, b, all k a b⟩
        · rintro ⟨a, b, _⟩
          exact ⟨(lo, hi), rfl, a, b⟩
  | succ h ih =>
    cases found : classify lo hi with
    | some v =>
      have all := (correct lo hi leftIn rightIn positive v).mp found
      cases v <;> simp only [binaryRankReport, ite_eq_right (not_le_of_gt positive), found]
      · refine ⟨by simp, by simp, ?_, by omega⟩
        intro k
        simp only [List.not_mem_nil, false_and, exists_false, false_iff]
        rintro ⟨a, b, c⟩
        simp [all k a b] at c
      · refine ⟨by simpa using positive, by simp, ?_, by omega⟩
        intro k
        simp only [List.mem_singleton]
        constructor
        · rintro ⟨_, rfl, a, b⟩
          exact ⟨a, b, all k a b⟩
        · rintro ⟨a, b, _⟩
          exact ⟨(lo, hi), rfl, a, b⟩
    | none =>
      let mid := lo + (hi - lo) / 2
      obtain ⟨edge, two⟩ := mixedRankPositive (correct lo hi leftIn rightIn positive) positive found
      have leftPos : lo < mid := by dsimp [mid]; omega
      have rightPos : mid < hi := by dsimp [mid]; omega
      rw [Nat.pow_succ] at capacity
      have leftFit : mid - lo ≤ 2 ^ h := by dsimp [mid]; omega
      have rightFit : hi - mid ≤ 2 ^ h := by dsimp [mid]; omega
      obtain ⟨lb, lp, lc, lt⟩ := ih lo mid leftIn (rightPos.le.trans rightIn) leftPos leftFit
      obtain ⟨rb, rp, rc, rt⟩ := ih mid hi (leftIn.trans leftPos.le) rightIn rightPos rightFit
      simp only [binaryRankReport, ite_eq_right (not_le_of_gt positive), found]
      change (∀ r ∈ (binaryRankReport classify h lo mid).1 ++
          (binaryRankReport classify h mid hi).1, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧ _
      refine ⟨?_, List.pairwise_append.mpr ⟨lp, rp, ?_⟩, ?_, ?_⟩
      · intro r mem
        rcases List.mem_append.mp mem with a | b
        · obtain ⟨a, b, c⟩ := lb r a
          exact ⟨a, b, c.trans rightPos.le⟩
        · obtain ⟨a, b, c⟩ := rb r b
          exact ⟨leftPos.le.trans a, b, c⟩
      · intro a ha b hb
        exact (lb a ha).2.2.trans (rb b hb).1
      · intro k
        change (∃ r ∈ (binaryRankReport classify h lo mid).1 ++ (binaryRankReport classify h mid hi).1,
          r.1 ≤ k ∧ k < r.2) ↔ _
        simp only [List.mem_append, or_and_right, exists_or, lc, rc]
        constructor
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, b.trans rightPos, c⟩
          · exact ⟨leftPos.le.trans a, b, c⟩
        · rintro ⟨a, b, c⟩
          exact if hm : k < mid then Or.inl ⟨a, hm, c⟩ else Or.inr ⟨by omega, b, c⟩
      · let t := (rankTransitions bit lo hi).card
        have split := rankTransitions_split_le bit leftPos.le rightPos.le
        have mul := Nat.mul_le_mul_left (2 * h) split
        rw [Nat.mul_add] at mul
        have expand : 2 * (h + 1) * t = 2 * h * t + 2 * t := by ring
        change 1 + (binaryRankReport classify h lo mid).2 + (binaryRankReport classify h mid hi).2 ≤
          1 + 2 * (h + 1) * t
        dsimp only [t] at expand ⊢
        rw [expand]
        omega

public theorem rankTransitions_le_two_runs (bit : ℕ → Bool) (lo hi : ℕ)
    (runs : List (ℕ × ℕ))
    (denotes : ∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ bit k = true) :
    (rankTransitions bit lo hi).card ≤ 2 * runs.length := by
  let starts := runs.toFinset.image (fun r ↦ r.1 - 1)
  let stops := runs.toFinset.image (fun r ↦ r.2 - 1)
  have sub : rankTransitions bit lo hi ⊆ starts ∪ stops := by
    intro k hk
    obtain ⟨lower, upper, diff⟩ := mem_rankTransitions.mp hk
    cases left : bit k <;> cases right : bit (k + 1) <;> try simp [left, right] at diff
    · obtain ⟨r, inRuns, a, b⟩ := (denotes (k + 1)).mpr ⟨by omega, upper, right⟩
      have equal : r.1 = k + 1 := by
        by_contra unequal
        have h := (denotes k).mp ⟨r, inRuns, by omega, by omega⟩
        simp [left] at h
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨r, List.mem_toFinset.mpr inRuns, by omega⟩)
    · obtain ⟨r, inRuns, a, b⟩ := (denotes k).mpr ⟨lower, by omega, left⟩
      have equal : r.2 = k + 1 := by
        by_contra unequal
        have h := (denotes (k + 1)).mp ⟨r, inRuns, by omega, by omega⟩
        simp [right] at h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r, List.mem_toFinset.mpr inRuns, by omega⟩)
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le starts stops)
  have startCount : starts.card ≤ runs.length := Finset.card_image_le.trans runs.toFinset_card_le
  have stopCount : stops.card ≤ runs.length := Finset.card_image_le.trans runs.toFinset_card_le
  omega

public theorem binaryRankReport_coalesced_on {bit : ℕ → Bool} {classify : ℕ → ℕ → Option Bool}
    {base stop : ℕ} (correct : CorrectRankClassifierOn bit classify base stop) (height lo hi : ℕ)
    (leftIn : base ≤ lo) (rightIn : hi ≤ stop) (positive : lo < hi) (capacity : hi - lo ≤ 2 ^ height) :
    let result := binaryRankReport classify height lo hi
    let runs := coalesceRuns result.1
    (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ bit k = true) ∧
    result.2 ≤ 1 + 4 * height * runs.length := by
  let result := binaryRankReport classify height lo hi
  let runs := coalesceRuns result.1
  obtain ⟨bounds, order, denotes, visits⟩ := binaryRankReport_spec_on correct height lo hi leftIn rightIn positive capacity
  obtain ⟨valid, separated, cover⟩ :=
    coalesceRuns_correct (fun r mem ↦ (bounds r mem).2.1) order
  have exactCover (k : ℕ) :
      (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ bit k = true :=
    (cover k).trans (denotes k)
  refine ⟨valid, separated, exactCover, ?_⟩
  have bound := Nat.mul_le_mul_left (2 * height) (rankTransitions_le_two_runs bit lo hi runs exactCover)
  have times : (2 * height) * (2 * runs.length) = 4 * height * runs.length := by ring
  rw [times] at bound
  exact visits.trans (Nat.add_le_add_left bound _)

public theorem binaryRankReport_spec {bit : ℕ → Bool} {classify : ℕ → ℕ → Option Bool}
    (correct : CorrectRankClassifier bit classify) (height lo hi : ℕ)
    (positive : lo < hi) (capacity : hi - lo ≤ 2 ^ height) :
    let result := binaryRankReport classify height lo hi
    (∀ r ∈ result.1, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧
    result.1.Pairwise (fun a b ↦ a.2 ≤ b.1) ∧
    (∀ k, (∃ r ∈ result.1, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ bit k = true) ∧
    result.2 ≤ 1 + 2 * height * (rankTransitions bit lo hi).card :=
  binaryRankReport_spec_on (fun l h _ _ positive ↦ correct l h positive) height lo hi
    le_rfl le_rfl positive capacity

public theorem binaryRankReport_coalesced {bit : ℕ → Bool} {classify : ℕ → ℕ → Option Bool}
    (correct : CorrectRankClassifier bit classify) (height lo hi : ℕ)
    (positive : lo < hi) (capacity : hi - lo ≤ 2 ^ height) :
    let result := binaryRankReport classify height lo hi
    let runs := coalesceRuns result.1
    (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ bit k = true) ∧
    result.2 ≤ 1 + 4 * height * runs.length :=
  binaryRankReport_coalesced_on (fun l h _ _ positive ↦ correct l h positive) height lo hi
    le_rfl le_rfl positive capacity

#print axioms binaryRankReport_spec_on
#print axioms binaryRankReport_coalesced_on
#print axioms rankTransitions_le_two_runs
#print axioms binaryRankReport_coalesced

#print axioms rankTransitions_split_le
#print axioms binaryRankReport_spec

end BaselineAudit
