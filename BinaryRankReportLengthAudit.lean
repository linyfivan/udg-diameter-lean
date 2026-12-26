module

public import RankBinaryReportAudit

namespace BaselineAudit

public theorem binaryRankReport_rawLength_bounds (classify : ℕ → ℕ → Option Bool)
    (height lo hi : ℕ) :
    let report := binaryRankReport classify height lo hi
    report.1.length ≤ report.2 ∧ report.1.length ≤ hi - lo := by
  induction height generalizing lo hi with
  | zero =>
    by_cases empty : hi ≤ lo
    · simp [binaryRankReport, empty]
    cases tag : classify lo hi with
    | none => simp [binaryRankReport, empty, tag]
    | some full =>
      cases full <;> simp [binaryRankReport, empty, tag]
      omega
  | succ height ih =>
    by_cases empty : hi ≤ lo
    · simp [binaryRankReport, empty]
    cases tag : classify lo hi with
    | some full =>
      cases full <;> simp [binaryRankReport, empty, tag]
      omega
    | none =>
      let mid := lo + (hi - lo) / 2
      obtain ⟨leftCalls, leftWidth⟩ := ih lo mid
      obtain ⟨rightCalls, rightWidth⟩ := ih mid hi
      have lower : lo ≤ mid := by dsimp [mid]; omega
      have upper : mid ≤ hi := by dsimp [mid]; omega
      dsimp only [mid] at leftCalls leftWidth rightCalls rightWidth lower upper
      simp only [binaryRankReport, ite_eq_right empty, tag, List.length_append]
      exact ⟨by omega, by omega⟩

#print axioms binaryRankReport_rawLength_bounds

end BaselineAudit
