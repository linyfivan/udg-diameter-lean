module

public import DenseRankCompressionAudit

namespace BaselineAudit

@[expose] public def canonicalRankLayout (fanout : ℕ) :
    (depth : ℕ) → (base len : ℕ) → RankThresholdTree (ℕ × ℕ) depth
  | 0, base, len => .leaf (base, base + len)
  | depth + 1, base, len =>
    let width := fanout ^ depth
    .branch (base, base + len) ((len - 1) / width) fun i ↦
      canonicalRankLayout fanout depth (base + i.val * width) (min width (len - i.val * width))

public theorem canonicalRankLayout_block (fanout depth base len : ℕ) :
    (canonicalRankLayout fanout depth base len).block = (base, base + len) := by
  cases depth <;> rfl

public theorem rankChildBlock_iff {base len width i k : ℕ} (positive : 0 < width)
    (beforeEnd : i * width < len) :
    k ∈ Set.Ico (base + i * width) (base + i * width + min width (len - i * width)) ↔
      k ∈ Set.Ico base (base + len) ∧ i = (k - base) / width := by
  have endpoint :
      base + i * width + min width (len - i * width) = min (base + (i + 1) * width) (base + len) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [endpoint]
  change (base + i * width ≤ k ∧ k < min (base + (i + 1) * width) (base + len)) ↔ _
  rw [lt_min_iff]
  constructor
  · rintro ⟨lower, upper, inside⟩
    have le := (Nat.le_div_iff_mul_le positive).mpr (show i * width ≤ k - base by omega)
    have lt := (Nat.div_lt_iff_lt_mul positive).mpr (show k - base < (i + 1) * width by omega)
    exact ⟨⟨by omega, inside⟩, by omega⟩
  · rintro ⟨⟨floor, upper⟩, eq⟩
    have le := (Nat.le_div_iff_mul_le positive).mp (le_of_eq eq)
    have lt : (k - base) / width < i + 1 := by omega
    have before := (Nat.div_lt_iff_lt_mul positive).mp lt
    exact ⟨by omega, by omega, upper⟩

public theorem canonicalRankLayout_valid (fanout depth base len : ℕ)
    (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) :
    (canonicalRankLayout fanout depth base len).isRankLayout := by
  induction depth generalizing base len with
  | zero =>
    change base + len = base + 1
    rw [pow_zero] at capacity
    omega
  | succ depth ih =>
    let width := fanout ^ depth
    have positive : 0 < width := pow_pos fanoutPos _
    have firstBeforeEnd (i : Fin ((len - 1) / width + 1)) : i.val * width < len := by
      have fit := (Nat.le_div_iff_mul_le positive).mp (Nat.le_of_lt_succ i.isLt)
      omega
    change (∀ i : Fin ((len - 1) / width + 1),
      (canonicalRankLayout fanout depth (base + i.val * width)
        (min width (len - i.val * width))).isRankLayout) ∧ _
    constructor
    · intro i
      have before := firstBeforeEnd i
      exact ih _ _ (by omega) (min_le_left _ _)
    · intro k
      change k ∈ Set.Ico base (base + len) ↔
        ∃ i : Fin ((len - 1) / width + 1), k ∈ Set.Ico
          (canonicalRankLayout fanout depth (base + i.val * width) (min width (len - i.val * width))).block.1
          (canonicalRankLayout fanout depth (base + i.val * width) (min width (len - i.val * width))).block.2
      simp only [canonicalRankLayout_block]
      constructor
      · intro inside
        have le : k - base ≤ len - 1 := by
          obtain ⟨_, upper⟩ := inside
          omega
        let index : Fin ((len - 1) / width + 1) :=
          ⟨(k - base) / width, Nat.lt_succ_of_le (Nat.div_le_div_right le)⟩
        exact ⟨index, (rankChildBlock_iff positive (firstBeforeEnd index)).mpr ⟨inside, rfl⟩⟩
      · rintro ⟨i, inside⟩
        exact ((rankChildBlock_iff positive (firstBeforeEnd i)).mp inside).1

public theorem canonicalRankLayout_children_le {fanout depth len : ℕ} (fanoutPos : 0 < fanout)
    (nonempty : 0 < len) (capacity : len ≤ fanout ^ (depth + 1)) :
    (len - 1) / fanout ^ depth + 1 ≤ fanout := by
  have positive : 0 < fanout ^ depth := pow_pos fanoutPos _
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul positive).mpr
  rw [mul_comm fanout, ← pow_succ]
  omega

public theorem canonicalCompressedRank_queries {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {domain fanout : ℕ} (nonempty : 0 < domain) (terminal : domain ∈ cuts)
    (fanoutMin : 1 < fanout)
    (allCuts : ∀ r ∈ records, start r ∈ cuts ∧ stop r ∈ cuts) (query : ℝ) :
    let len := rankCutIndex cuts domain
    let tree := canonicalRankLayout fanout (Nat.clog fanout len) 0 len
    let packed := attachRankThresholds (rankCutIndex cuts ∘ start) (rankCutIndex cuts ∘ stop)
      height tree records
    (packed.allThreshold ≤ (query : WithTop ℝ) ↔
      ∀ k < domain, ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query) ∧
    ((query : WithTop ℝ) < packed.anyThreshold ↔
      ∀ k < domain, ¬∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query) := by
  let len := rankCutIndex cuts domain
  let depth := Nat.clog fanout len
  have positive : 0 < len :=
    (Nat.zero_le _).trans_lt ((rankCutIndex_lt_iff zero terminal).mpr nonempty)
  exact compressedRank_packedQueries records start stop height zero terminal allCuts
    (canonicalRankLayout fanout depth 0 len)
    (canonicalRankLayout_valid fanout depth 0 len (by omega) positive (Nat.le_pow_clog fanoutMin len))
    (by rw [canonicalRankLayout_block, Nat.zero_add]) query

#print axioms canonicalCompressedRank_queries

#print axioms rankChildBlock_iff
#print axioms canonicalRankLayout_valid
#print axioms canonicalRankLayout_children_le

end BaselineAudit
